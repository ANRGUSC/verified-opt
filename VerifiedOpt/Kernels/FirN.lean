import VerifiedOpt.Loop

/-! A FIR filter for every block length: `y[n] = (h[0]*x[n] + ...) >> k` for
`n < N`, where `N` is any positive multiple of four that memory can hold. The
bound on the instruction count is a function of `N`. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt.FirN

structure Params where
  h : List Nat
  k : Nat

/-- Bytes of input: `N` windows of `h.length` samples. -/
def Params.span (c : Params) (N : Nat) : Nat := 2 * (N + c.h.length - 1)

/-- Calling convention: a0 = x, a1 = y, a2 = N. No stack is needed. -/
structure Pre (c : Params) (rom : Image) (s : State) (ra x y N : Nat) : Prop where
  call : Called rom ra s
  a0 : Machine.RiscV.read s 10 = x
  a1 : Machine.RiscV.read s 11 = y
  a2 : Machine.RiscV.read s 12 = N
  positive : 0 < N
  blocks : N % 4 = 0
  input : Buffer s x (c.span N)
  output : Buffer s y (2 * N)
  apart : Apart x (c.span N) y (2 * N)
  samples : ∀ i, i < N + c.h.length - 1 → half s x i < 4096

def Implements (c : Params) (rom : Image) (cost : Nat → Nat) : Prop :=
  ∀ s ra x y N, Pre c rom s ra x y N →
    ∃ t n, n ≤ cost N ∧ ReturnsIn rom ra n s t ∧
      (∀ i, i < N → half t y i = Spec.fir c.h c.k (half s x) i) ∧
      Returned ra [(x, c.span N)] [(y, 2 * N)] s t

/-! ## The certificate -/

/-- Untrusted hints: outputs per iteration, the addresses of the loop head and
of its back edge, instruction budgets, and the registers that are live at the
head. Their symbolic values after the prologue are the loop invariant. -/
structure Plan where
  u : Nat
  head : Nat
  back : Nat
  pre : Nat
  body : Nat
  post : Nat
  live : List Reg

def Plan.cost (p : Plan) (N : Nat) : Nat := p.pre + p.post + (p.body + 1) * (N / p.u)

def align (u : Nat) : Nat := if Nat.beq u 1 then 2 else 4

/-- One iteration: a window of inputs, `u` outputs and the counter. -/
def shape (c : Params) (p : Plan) : Shape :=
  [{ size := 2 * (p.u + c.h.length - 1), cap := cap12, align := align p.u },
   { size := 2 * p.u, writable := true, align := align p.u },
   { size := 0, cap := fun _ => 1073741824 / p.u - 1 }]

def entryArgs (p : Plan) (r : Nat) : Option E :=
  if Nat.beq r 10 then some (ptrE 0) else if Nat.beq r 11 then some (ptrE 1)
  else if Nat.beq r 12 then some (.cons p.u (.byte 2 0) (.cons p.u .one .nil)) else none

def invariant (live : List Reg) (σ : Sym) (r : Nat) : Option E :=
  match live.find? (fun d => Nat.beq d.val r) with
  | some d => if Nat.beq d.val 0 then none else some (σ.get d).p
  | none => none

def keeps (σ σ₀ : Sym) : Bool :=
  E.eqb (σ.get 1).p (σ₀.get 1).p && saved.all (fun r => E.eqb (σ.get r).p (σ₀.get r).p)

def strides (c : Params) (p : Plan) : Strides := ⟨2 * p.u, 2 * (p.u + c.h.length - 1)⟩

def Params.small (c : Params) : Bool :=
  decide (c.h.sum * 4095 < 4294967296) && (c.h.all (fun x => decide (x < 4294967296)) &&
    Nat.ble 1 c.h.length)

def certBody (c : Params) (p : Plan) (ops : List Instr) (b : Nat) (σp σb : Sym) : Bool :=
  keeps σb (start (shape c p) p.head (invariant p.live σp)) &&
  (backedge (shape c p) ops b p.head 2 σb &&
  (p.live.all (fun r => match (strides c p).advance (σp.get r).p with
    | some e => E.eqb (σb.get r).p e.reduce
    | none => false) &&
  (List.range p.u).all (fun n => match lookup (shape c p).cap 1 (2*n) 2 σb.log with
    | some v => E.eqb v.p (firV (shape c p).cap 0 c.h c.k n).p
    | none => false)))

def cert (c : Params) (p : Plan) (ops : List Instr) (b entry : Nat) : Bool :=
  (Nat.beq p.u 1 || (Nat.beq p.u 2 || Nat.beq p.u 4)) && (c.small &&
  (accepts [] ops b (p.back + 4) p.post (fun _ => none) {} &&
  match upto (shape c p) ops b p.head p.pre (start (shape c p) entry (entryArgs p)) with
  | none => false
  | some σp =>
    keeps σp (start (shape c p) entry (entryArgs p)) && (List.isEmpty σp.log &&
    match upto (shape c p) ops b p.back p.body (start (shape c p) p.head (invariant p.live σp)) with
    | none => false
    | some σb => certBody c p ops b σp σb)))

/-! ## Soundness -/

theorem half_shift (s : State) (p a i : Nat) : half s (p + 2*a) i = half s p (a + i) := by
  unfold half
  rw [show p + 2*a + 2*i = p + 2*(a+i) by omega,
    show p + 2*a + (2*i+1) = p + (2*(a+i)+1) by omega]

theorem half_same {s t : State} {p i : Nat} (h0 : t.memory[p + 2*i]? = s.memory[p + 2*i]?)
    (h1 : t.memory[p + (2*i+1)]? = s.memory[p + (2*i+1)]?) : half t p i = half s p i := by
  unfold half byteAt; rw [h0, h1]

theorem dot_shift (h : List Nat) (f : Nat → Nat) (a i : Nat) :
    Spec.dot h (fun j => f (a + j)) i = Spec.dot h f (a + i) := by
  induction h generalizing i with
  | nil => rfl
  | cons c h ih => rw [Spec.dot, Spec.dot, ih, Nat.add_assoc]

theorem dot_congr {h : List Nat} {f g : Nat → Nat} {i : Nat}
    (e : ∀ j, j < h.length → f (i+j) = g (i+j)) : Spec.dot h f i = Spec.dot h g i := by
  induction h generalizing i with
  | nil => rfl
  | cons c h ih =>
    rw [Spec.dot, Spec.dot, ih, show f i = g i from e 0 (by simp)]
    intro j hj
    have := e (j+1) (by simp; omega)
    rwa [show i + 1 + j = i + (j+1) by omega]

theorem keeps_ok {C : Shape} {ρ : Env} {s₀ s t : State} {σ₀ σ : Sym}
    (h : keeps σ σ₀ = true) (r₀ : Rel C ρ s₀ σ₀ s) (r : Rel C ρ s₀ σ t) :
    Machine.RiscV.read t 1 = Machine.RiscV.read s 1 ∧ frame t = frame s := by
  simp only [keeps, Bool.and_eq_true] at h
  have one : ∀ d : Reg, E.eqb (σ.get d).p (σ₀.get d).p = true →
      Machine.RiscV.read t d = Machine.RiscV.read s d := by
    intro d e
    rw [(r.regs d).1, (r₀.regs d).1, E.eqb_sound _ _ e]
  exact ⟨one 1 h.1, List.map_congr_left fun d hd => one d (List.all_eq_true.mp h.2 d hd)⟩

def base (x y U : Nat) (j : Nat) : Nat :=
  match j with | 0 => x + 2*U | 1 => y + 2*U | _ => 0

/-- What holds between iterations, apart from the program counter. -/
structure Mid (c : Params) (s : State) (ra x y N U : Nat) (t : State) : Prop where
  live : (t.halted || t.trap.isSome) = false
  link : Machine.RiscV.read t 1 = ra
  saved : frame t = frame s
  size : t.memory.length = s.memory.length
  memory : ∀ a, (a < y ∨ y + 2*N ≤ a) → t.memory[a]? = s.memory[a]?
  done : ∀ n, n < U → half t y n = Spec.fir c.h c.k (half s x) n
  events : ∃ new, t.events = s.events ++ new ∧
    ∀ e ∈ new, Access [(x, c.span N)] [(y, 2*N)] e

section
variable {c : Params} {p : Plan} {rom : Image} {ops : List Instr} {s t : State}
  {ra x y N U : Nat}

theorem unit_cases (h : (Nat.beq p.u 1 || (Nat.beq p.u 2 || Nat.beq p.u 4)) = true) :
    p.u = 1 ∨ p.u = 2 ∨ p.u = 4 := by
  simpa only [Bool.or_eq_true, Nat.beq_eq] using h

theorem place (hu : p.u = 1 ∨ p.u = 2 ∨ p.u = 4) (hl : 1 ≤ c.h.length)
    (P : Pre c rom s ra x y N) (M : Mid c s ra x y N U t) (hU : U + p.u ≤ N) (dvd : U % p.u = 0) :
    Placed (shape c p) (envL (shape c p) t (base x y U) ((N - U) / p.u - 1)) t.memory := by
  have i1 := P.input.inside
  have i2 := P.input.nowrap
  have i3 := P.input.aligned
  have o1 := P.output.inside
  have o2 := P.output.nowrap
  have o3 := P.output.aligned
  have ap := P.apart
  have sz := M.size
  unfold Params.span at i1 i2
  unfold Apart Params.span at ap
  have pos : 1 ≤ p.u := by omega
  apply placedL _
  · change (N - U) / p.u - 1 ≤ 1073741824 / p.u - 1
    have : (N - U) / p.u ≤ 1073741824 / p.u := Nat.div_le_div_right (by omega)
    omega
  apply placed_of
  · intro j; match j with
    | 0 => change x + 2*U < _; omega
    | 1 => change y + 2*U < _; omega
    | j+2 => change 0 < _; decide
  · intro j; match j with
    | 0 => change x + 2*U + 2 * (p.u + c.h.length - 1) ≤ _; omega
    | 1 => change y + 2*U + 2 * p.u ≤ _; omega
    | 2 => exact Nat.zero_le _
    | j+3 => exact Nat.zero_le _
  · intro j; match j with
    | 0 => change x + 2*U + 2 * (p.u + c.h.length - 1) ≤ _; omega
    | 1 => change y + 2*U + 2 * p.u ≤ _; omega
    | 2 => exact Nat.zero_le _
    | j+3 => exact Nat.zero_le _
  · have al : (x + 2*U) % align p.u = 0 ∧ (y + 2*U) % align p.u = 0 := by
      rcases hu with h | h | h <;> rw [h] at dvd ⊢ <;>
        simp only [align, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte] <;> omega
    intro j; match j with
    | 0 => exact al.1
    | 1 => exact al.2
    | 2 => rfl
    | j+3 => rfl
  · intro i j ne w; match i, j with
    | 0, _ => cases w
    | 1, 0 =>
      change y + 2*U + 2 * p.u ≤ x + 2*U ∨ x + 2*U + 2 * (p.u + c.h.length - 1) ≤ y + 2*U
      omega
    | 1, 1 => exact absurd rfl ne
    | 1, 2 => exact .inr (Nat.zero_le _)
    | 1, j+3 => exact .inr (Nat.zero_le _)
    | 2, _ => cases w
    | i+3, _ => cases w
  · intro j o ho; match j with
    | 0 =>
      have ho : o < 2 * (p.u + c.h.length - 1) := ho
      refine cap12_ok (n := p.u + c.h.length - 1) (fun i hi => ?_) o ho
      change half t (x + 2*U) i < 4096
      rw [half_shift, half_same (s := s) (M.memory _ (by omega)) (M.memory _ (by omega))]
      exact P.samples _ (by omega)
    | 1 => exact Nat.le_of_lt_succ (byteAt_lt ..)
    | 2 => cases ho
    | j+3 => cases ho

/-- The invariant at the head of the loop, after `U` outputs. -/
structure Inv (c : Params) (p : Plan) (σp : Sym) (s : State) (ra x y N U : Nat) (t : State) : Prop
    extends Mid c s ra x y N U t where
  pc : t.pc = p.head
  regs : ∀ r ∈ p.live, Machine.RiscV.read t r =
    (σp.get r).p.val (envL (shape c p) t (base x y U) ((N - U) / p.u - 1)) % 4294967296

theorem invariant_some {live : List Reg} {σ : Sym} {r : Reg} {e : E}
    (h : invariant live σ r.val = some e) : r ≠ 0 ∧ r ∈ live ∧ e = (σ.get r).p := by
  unfold invariant at h
  split at h
  next d hd =>
    have q := List.find?_some hd
    rw [Nat.beq_eq] at q
    have q : d = r := Fin.ext q
    subst q
    split at h
    · contradiction
    next z =>
      cases h
      exact ⟨fun e => z (by rw [e]; rfl), List.mem_of_find?_eq_some hd, rfl⟩
  · contradiction

theorem access_of {e : Event} {ρb : Nat → Nat} (hb : ρb = base x y U)
    (hU : U + p.u ≤ N) (hl : 1 ≤ c.h.length)
    (h : Allowed (shape c p) ρb e) : Access [(x, c.span N)] [(y, 2*N)] e := by
  subst hb
  unfold Params.span
  cases e with
  | load a n =>
    obtain ⟨pos, al, j, q1, q2⟩ := h
    match j with
    | 0 =>
      change x + 2*U ≤ a at q1
      change a + n ≤ x + 2*U + 2 * (p.u + c.h.length - 1) at q2
      exact ⟨al, _, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩
    | 1 =>
      change y + 2*U ≤ a at q1
      change a + n ≤ y + 2*U + 2 * p.u at q2
      exact ⟨al, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), by dsimp only; omega,
        by dsimp only; omega⟩
    | 2 => change a + n ≤ 0 at q2; omega
    | j+3 => change a + n ≤ 0 at q2; omega
  | store a n v =>
    obtain ⟨pos, al, j, w, q1, q2⟩ := h
    match j with
    | 0 => cases w
    | 1 =>
      change y + 2*U ≤ a at q1
      change a + n ≤ y + 2*U + 2 * p.u at q2
      exact ⟨al, _, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩
    | 2 => cases w
    | j+3 => cases w
  | fence => exact h

/-- One iteration either re-establishes the invariant or leaves the loop. -/
theorem iterate (code : Code rom ops) (hu : p.u = 1 ∨ p.u = 2 ∨ p.u = 4) (small : c.small = true)
    {σp σb : Sym}
    (run : upto (shape c p) ops rom.base p.back p.body
      (start (shape c p) p.head (invariant p.live σp)) = some σb)
    (ok : certBody c p ops rom.base σp σb = true)
    (P : Pre c rom s ra x y N) (I : Inv c p σp s ra x y N U t)
    (hU : U + p.u ≤ N) (dvd : U % p.u = 0) :
    ∃ t' k, k ≤ p.body + 1 ∧ Leads rom k t t' ∧
      (U + p.u < N → Inv c p σp s ra x y N (U + p.u) t') ∧
      (U + p.u = N → Mid c s ra x y N N t' ∧ t'.pc = p.back + 4) := by
  simp only [Params.small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at small
  obtain ⟨sm1, sm2, hl⟩ := small
  simp only [certBody, Bool.and_eq_true] at ok
  obtain ⟨o1, o2, o3, o4⟩ := ok
  have pl := place hu hl P I.toMid hU dvd
  let ρ := envL (shape c p) t (base x y U) ((N - U) / p.u - 1)
  have r0 : Rel (shape c p) ρ t (start (shape c p) p.head (invariant p.live σp)) t :=
    start_ok pl.ok I.live I.pc (fun r => envOf_reg (shape c p) t (base x y U) r) (fun r e he => by
      obtain ⟨h1, h2, h3⟩ := invariant_some he
      exact ⟨h1, by rw [h3]; exact I.regs r h2⟩)
  obtain ⟨u, k, hk, ru, pcu, go⟩ := upto_ok code pl _ _ _ r0 run
  have bk := backedge_ok code pl.ok ru o2
  have cnt : ρ.byte 2 0 = (N - U) / p.u - 1 := envL_count rfl
  rw [cnt, pcu] at bk
  obtain ⟨k1, k2⟩ := keeps_ok o1 r0 ru
  have ap := P.apart
  have i2 := P.input.nowrap
  have o2' := P.output.nowrap
  have o1' := P.output.inside
  unfold Apart Params.span at ap
  unfold Params.span at i2
  have pos : 1 ≤ p.u := by omega
  have out : ∀ a, (a < y + 2*U ∨ y + 2*U + 2*p.u ≤ a) → u.memory[a]? = t.memory[a]? := by
    intro a ha
    rw [ru.memory]
    refine replay_frame pl σb.log ru.log a (fun j w => ?_)
    match j with
    | 0 => cases w
    | 1 => exact ha
    | 2 => cases w
    | j+3 => cases w
  have mid : ∀ pc, Mid c s ra x y N (U + p.u) {u with pc := pc} := by
    intro pc
    refine ⟨ru.live, k1.trans I.link, k2.trans I.saved, ?_, ?_, ?_, ?_⟩
    · change u.memory.length = _
      rw [ru.memory, replay_length]; exact I.size
    · intro a ha
      exact (out a (by omega)).trans (I.memory a ha)
    · intro n hn
      by_cases old : n < U
      · rw [← I.done n old]
        exact half_same (out _ (by omega)) (out _ (by omega))
      · obtain ⟨d, rfl⟩ : ∃ d, n = U + d := ⟨n - U, by omega⟩
        have hd : d < p.u := by omega
        have q := List.all_eq_true.mp o4 d (List.mem_range.mpr hd)
        split at q
        next v hv =>
          have fits : 2*d + 2 ≤ ((shape c p).at 1).size := by change 2*d + 2 ≤ 2 * p.u; omega
          have l := lookup_ok pl fits σb.log ru.log hv
          rw [← ru.memory] at l
          have f := firV_ok pl (j := 0) c.h c.k d 4095 sm2
            (by change 2*(d + c.h.length) ≤ 2*(p.u + c.h.length - 1); omega)
            (fun i hi => by
              have z := cap12_ok
              change half t (x + 2*U) (d + i) ≤ 4095
              rw [half_shift, half_same (s := s) (I.memory _ (by omega)) (I.memory _ (by omega))]
              exact Nat.le_of_lt_succ (P.samples _ (by omega))) sm1
          have e : half u (y + 2*U) d = Spec.fir c.h c.k (half t (x + 2*U)) d := by
            have a : Stride.fetch u.memory (y + 2*U + 2*d) 2 = half u (y + 2*U) d := by
              rw [fetch_bytes _ _ _ (by omega)]
              simp only [bytes, half, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add,
                Nat.pow_one, Nat.add_assoc]
            rw [← a]
            exact l.1.trans ((congrArg (fun e => e.val ρ % 4294967296) (E.eqb_sound _ _ q)).trans f.1.symm)
          change half u y (U + d) = _
          rw [← half_shift, e]
          unfold Spec.fir
          congr 1
          rw [← dot_shift]
          apply dot_congr
          intro j hj
          rw [half_shift]
          exact half_same (I.memory _ (by omega)) (I.memory _ (by omega))
        · contradiction
    · obtain ⟨n1, a1, a2⟩ := I.events
      obtain ⟨n2, b1, b2⟩ := ru.events
      refine ⟨n1 ++ n2, ?_, fun e he => ?_⟩
      · change u.events = _
        rw [b1, a1, List.append_assoc]
      · rcases List.mem_append.mp he with he | he
        · exact a2 e he
        · exact access_of rfl hU hl (b2 e he)
  refine ⟨_, 1 + k, by omega, go.trans bk, ?_, ?_⟩
  · intro more
    have ge : p.u ≤ N - U - p.u := by
      have q1 := P.blocks
      rcases hu with h | h | h <;> rw [h] at dvd more ⊢ <;> omega
    have step1 : (N - U) / p.u = (N - (U + p.u)) / p.u + 1 := by
      rw [show N - U = N - (U + p.u) + p.u by omega, Nat.add_div_right _ (by omega)]
    have ge1 : 1 ≤ (N - (U + p.u)) / p.u :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have nz : ¬ (N - U) / p.u - 1 = 0 := by omega
    simp only [nz, ↓reduceIte]
    refine ⟨mid _, rfl, fun r hr => ?_⟩
    have q := List.all_eq_true.mp o3 r hr
    split at q
    next e he =>
      have next : Next (strides c p) ρ (envL (shape c p) {u with pc := p.head}
          (base x y (U + p.u)) ((N - (U + p.u)) / p.u - 1)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          match j with
          | 0 => change x + 2*(U + p.u) = x + 2*U + 2*p.u; omega
          | 1 => change y + 2*(U + p.u) = y + 2*U + 2*p.u; omega
          | j+2 => omega
        · intro o ho
          have ho : o + 2*p.u < 2*(p.u + c.h.length - 1) := ho
          change (if o < 2*(p.u + c.h.length - 1) then byteAt u.memory (x + 2*(U + p.u) + o) else _) =
            (if o + 2*p.u < 2*(p.u + c.h.length - 1) then byteAt t.memory (x + 2*U + (o + 2*p.u)) else _)
          rw [ite_eq_left ho, ite_eq_left (by omega)]
          unfold byteAt
          rw [out _ (by omega), show x + 2*(U + p.u) + o = x + 2*U + (o + 2*p.u) by omega]
        · rw [cnt, envL_count rfl]; omega
      have w := (ru.regs r).1
      rw [E.eqb_sound _ _ q, E.val_reduce] at w
      exact w.trans (Strides.advance_ok next he)
    · contradiction
  · intro last
    have z : (N - U) / p.u - 1 = 0 := by
      rw [show N - U = p.u by omega, Nat.div_self (by omega)]
    simp only [z, ↓reduceIte]
    exact ⟨last ▸ mid _, rfl⟩

theorem loop_ok (code : Code rom ops) (hu : p.u = 1 ∨ p.u = 2 ∨ p.u = 4) (small : c.small = true)
    {σp σb : Sym}
    (run : upto (shape c p) ops rom.base p.back p.body
      (start (shape c p) p.head (invariant p.live σp)) = some σb)
    (ok : certBody c p ops rom.base σp σb = true) (P : Pre c rom s ra x y N) :
    ∀ (m U : Nat) (t : State), Inv c p σp s ra x y N U t → U % p.u = 0 → U + p.u * (m+1) = N →
    ∃ t' k, k ≤ (p.body + 1) * (m+1) ∧ Leads rom k t t' ∧ Mid c s ra x y N N t' ∧
      t'.pc = p.back + 4 := by
  intro m
  induction m with
  | zero =>
    intro U t I dvd e
    rw [Nat.zero_add, Nat.mul_one] at e
    obtain ⟨t', k, hk, go, _, fin⟩ := iterate code hu small run ok P I (by omega) dvd
    exact ⟨t', k, by omega, go, fin e⟩
  | succ m ih =>
    intro U t I dvd e
    have pos : 1 ≤ p.u := by omega
    rw [Nat.mul_succ] at e
    have big : p.u ≤ p.u * (m+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    obtain ⟨t', k, hk, go, more, _⟩ := iterate code hu small run ok P I (by omega) dvd
    obtain ⟨w, j, hj, go', fin⟩ := ih (U + p.u) t' (more (by omega))
      (by rw [Nat.add_mod_right]; exact dvd) (by omega)
    refine ⟨w, j + k, ?_, go.trans go', fin⟩
    rw [Nat.mul_succ (p.body + 1) (m+1)]
    omega
end

theorem ReturnsIn.entry {rom : Image} {e stop n : Nat} {s t : State}
    (h : ReturnsIn { rom with entry := e } stop n s t) : ReturnsIn rom stop n s t := by
  induction h with
  | here s l p => exact .here s l p
  | step l p m _ ih => exact .step l p m ih

theorem prove {c : Params} {p : Plan} {rom : Image} {ops : List Instr} (code : Code rom ops)
    (ok : cert c p ops rom.base rom.entry = true) : Implements c rom p.cost := by
  intro s ra x y N P
  simp only [cert, Bool.and_eq_true] at ok
  obtain ⟨hu, small, post, ok⟩ := ok
  have hu := unit_cases hu
  have pos : 1 ≤ p.u := by omega
  have small' := small
  simp only [Params.small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at small'
  have hl := small'.2.2
  split at ok
  · contradiction
  next σp runp =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨kp, lp, ok⟩ := ok
    split at ok
    · contradiction
    next σb runb =>
      have M0 : Mid c s ra x y N 0 s :=
        ⟨P.call.live, P.call.link, rfl, rfl, fun _ _ => rfl, fun n h => absurd h (Nat.not_lt_zero n),
          [], by simp, by simp⟩
      have hN : p.u ≤ N := by
        have := P.positive; have := P.blocks; omega
      have dN : N % p.u = 0 := by
        have q := P.blocks
        rcases hu with h | h | h <;> rw [h] <;> omega
      have pl := place hu hl P M0 (U := 0) (by omega) (Nat.zero_mod _)
      have xlt : x < 4294967296 := P.a0 ▸ read_small s 10
      have ylt : y < 4294967296 := P.a1 ▸ read_small s 11
      have nlt : N < 4294967296 := P.a2 ▸ read_small s 12
      have eN : p.u * ((N - 0) / p.u - 1) + p.u = N := by
        rw [Nat.sub_zero, ← Nat.mul_succ,
          show Nat.succ (N / p.u - 1) = N / p.u from
            Nat.succ_pred_eq_of_pos (Nat.div_pos hN (by omega))]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dN)
      have r0 := start_ok (entry := rom.entry) (args := entryArgs p) pl.ok P.call.live P.call.pc
        (fun r => envOf_reg (shape c p) s (base x y 0) r) (fun r e he => by
          unfold entryArgs at he
          split at he
          next h =>
            rw [Nat.beq_eq] at h
            have : r = 10 := Fin.ext h
            subst this; cases he
            refine ⟨by decide, ?_⟩
            rw [P.a0]
            change x = (1 * (x + 2*0) + 0) % 4294967296
            omega
          split at he
          next h =>
            rw [Nat.beq_eq] at h
            have : r = 11 := Fin.ext h
            subst this; cases he
            refine ⟨by decide, ?_⟩
            rw [P.a1]
            change y = (1 * (y + 2*0) + 0) % 4294967296
            omega
          split at he
          next h =>
            rw [Nat.beq_eq] at h
            have : r = 12 := Fin.ext h
            subst this; cases he
            refine ⟨by decide, ?_⟩
            rw [P.a2]
            change @Eq Nat N ((p.u * (envL (shape c p) s (base x y 0) ((N - 0) / p.u - 1)).byte 2 0
              + (p.u * 1 + 0)) % 4294967296)
            rw [envL_count rfl]
            omega
          · cases he)
      obtain ⟨t, k, hk, rt, pct, go⟩ := upto_ok code pl _ _ _ r0 runp
      obtain ⟨k1, k2⟩ := keeps_ok kp r0 rt
      have mem : t.memory = s.memory := by
        rw [rt.memory, List.isEmpty_iff.mp lp]; rfl
      have I : Inv c p σp s ra x y N 0 t := by
        refine ⟨⟨rt.live, k1.trans P.call.link, k2, by rw [mem], fun a _ => by rw [mem],
          fun n h => absurd h (Nat.not_lt_zero n), ?_⟩, rt.pc.trans pct, fun r hr => ?_⟩
        · obtain ⟨new, a1, a2⟩ := rt.events
          exact ⟨new, a1, fun e he => access_of rfl (by omega) hl (a2 e he)⟩
        · have o3 := ok
          simp only [certBody, Bool.and_eq_true] at o3
          have q := List.all_eq_true.mp o3.2.2.1 r hr
          split at q
          next e he =>
            rw [(rt.regs r).1]
            congr 1
            refine Strides.advance_free he rfl ?_
            simp only [envL, mem]
          · contradiction
      obtain ⟨t', k', hk', go', M, pct'⟩ := loop_ok code hu small runb ok P (N / p.u - 1) 0 t I
        (Nat.zero_mod _) (by rw [Nat.sub_zero] at eN; rw [Nat.mul_succ]; omega)
      have pl' : Placed [] (envOf [] t' (fun _ => 0)) t'.memory :=
        placed_of (fun _ => by decide) (fun _ => Nat.zero_le _) (fun _ => by decide)
          (fun _ => rfl) (fun _ _ _ w => by cases w) (fun _ _ h => by cases h)
      obtain ⟨w, n, le, ret, cl, _, _⟩ := accepts_ok (rom := { rom with entry := p.back + 4 })
        (g := {}) ⟨code.decoded⟩ post pl'
        ⟨pct', M.live, M.link, P.call.aligned, P.call.outside⟩ (fun r => envOf_reg [] t' _ r)
        (fun _ _ h => by cases h)
      have same : ∀ i, w.memory[i]? = t'.memory[i]? := fun i => cl.memory i (fun _ h => by cases h)
      have total := go ra P.call.outside _ _ (go' ra P.call.outside _ _ (ReturnsIn.entry ret))
      refine ⟨w, n + k' + k, ?_, total, fun i hi => ?_, ?_⟩
      · unfold Plan.cost
        rw [show N / p.u - 1 + 1 = N / p.u from
          Nat.succ_pred_eq_of_pos (Nat.div_pos hN (by omega))] at hk'
        omega
      · rw [half_same (s := t') (same _) (same _)]
        exact M.done i hi
      · refine ⟨cl.pc, cl.live, cl.saved.trans M.saved, cl.size.trans M.size, fun i hi => ?_, ?_⟩
        · rw [same]
          exact M.memory i (hi _ (List.mem_cons_self ..))
        · obtain ⟨n1, a1, a2⟩ := M.events
          obtain ⟨n2, b1, b2⟩ := cl.events
          refine ⟨n1 ++ n2, by rw [b1, a1, List.append_assoc], fun e he => ?_⟩
          rcases List.mem_append.mp he with he | he
          · exact a2 e he
          · have q := b2 e he
            cases e with
            | load a m => obtain ⟨_, _, j, q1, q2⟩ := q; change a + m ≤ 0 at q2; omega
            | store a m v => obtain ⟨_, _, j, z, _⟩ := q; cases z
            | fence => exact q

end VerifiedOpt.FirN
