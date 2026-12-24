import VerifiedOpt.Machine

/-! Run the symbolic machine over decoded bytes and check the final state. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt

section
variable {C : Shape} {ρ : Env} {s₀ s : State} {σ σ' : Sym}

theorem sra_small (x k : Nat) (h : x < 2147483648) :
    mask (unsigned (signed32 x / 2^k)) = x / 2^k := by
  have a : signed32 x = (x : Int) := Stride.positive_signed h
  have b : (x : Int) / (2:Int)^k = ((x / 2^k : Nat) : Int) := by
    rw [Int.natCast_ediv, Int.natCast_pow]; rfl
  have c : x / 2^k ≤ x := Nat.div_le_self ..
  rw [a, b]
  generalize x / 2^k = y at c ⊢
  unfold unsigned mask modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  omega

theorem step_ok (pl : Placed C ρ s₀.memory) (h : Rel C ρ s₀ σ s) (lt : σ.pc + 4 < 4294967296)
    {i : Instr} (e : step C i σ = some σ') : ∃ s', exec i s = some s' ∧ Rel C ρ s₀ σ' s' := by
  have R := h.regs
  have ok := pl.ok
  have small : ∀ {v : V} {x : Nat}, v.Holds ρ x → v.Holds ρ (mask x) := by
    intro v x hv; rw [mask_small hv.lt]; exact hv
  have imm := fun d => const_ok (ρ := ρ) (unsigned_lt d)
  cases i <;> simp only [step] at e <;> try contradiction
  case lui rd x => exact ⟨_, rfl, h.write lt (const_ok (Nat.mod_lt _ (by decide))) e⟩
  case auipc rd x =>
    refine ⟨_, rfl, h.write lt ?_ e⟩
    rw [h.pc]; exact const_ok (Nat.mod_lt _ (by decide))
  case jal rd d =>
    split at e
    next z =>
      rw [Nat.beq_eq] at z
      have hz : rd = 0 := Fin.ext z
      subst hz
      obtain ⟨a, r⟩ := h.goto e
      refine ⟨_, rfl, ?_⟩
      change Rel C ρ s₀ σ' (if unsigned (Int.ofNat s.pc + d) % 4 = 0
        then {s with pc := unsigned (Int.ofNat s.pc + d)} else trapState s 6)
      rw [h.pc]
      simp only [a, ↓reduceIte]
      exact r
    · contradiction
  case beq a b d => exact ⟨_, rfl, h.branch lt (fun t q => eqV_ok ok q (R a) (R b)) e⟩
  case bne a b d => exact ⟨_, rfl, h.branch lt (flip_ok fun t q => eqV_ok ok q (R a) (R b)) e⟩
  case bltu a b d => exact ⟨_, rfl, h.branch lt (fun t q => ltuB_ok q (R a) (R b)) e⟩
  case bgeu a b d =>
    refine ⟨_, rfl, h.branch lt ?_ e⟩
    intro t q
    have := flip_ok (fun t q => ltuB_ok q (R a) (R b)) t q
    rw [← this]; exact Nat.not_lt.symm
  case blt a b d => exact ⟨_, rfl, h.branch lt (fun t q => ltsB_ok q (R a) (R b)) e⟩
  case bge a b d =>
    refine ⟨_, rfl, h.branch lt ?_ e⟩
    intro t q
    have := flip_ok (fun t q => ltsB_ok q (R a) (R b)) t q
    rw [← this]; exact Int.not_lt.symm
  case lb rd r d =>
    exact h.load pl lt (by simp) (fun x => unsigned (sext 8 x))
      (fun x _ hs => sext_small 8 x (hs rfl) (by decide) (by decide)) e
  case lh rd r d =>
    exact h.load pl lt (by simp) (fun x => unsigned (sext 16 x))
      (fun x _ hs => sext_small 16 x (hs rfl) (by decide) (by decide)) e
  case lw rd r d =>
    exact h.load pl lt (by simp) (fun x => x) (fun x hx _ => mask_small hx) e
  case lbu rd r d =>
    exact h.load pl lt (by simp) (fun x => x)
      (fun x hx _ => mask_small (Nat.lt_trans hx (by decide))) e
  case lhu rd r d =>
    exact h.load pl lt (by simp) (fun x => x)
      (fun x hx _ => mask_small (Nat.lt_trans hx (by decide))) e
  case sb r x d => exact h.store pl lt (by simp) e
  case sh r x d => exact h.store pl lt (by simp) e
  case sw r x d => exact h.store pl lt (by simp) e
  case addi rd r x =>
    refine ⟨_, rfl, h.write lt ?_ e⟩
    rw [imm_ok _ _ (R r).lt, mask_lit, Nat.mod_mod]
    exact addV_ok ok (R r) (imm x)
  case sltiu rd r x => exact ⟨_, rfl, h.write lt (small (ltuV_ok ok (R r) (imm x))) e⟩
  case xori rd r x => exact ⟨_, rfl, h.write lt (small (xorV_ok ok (R r) (imm x))) e⟩
  case ori rd r x => exact ⟨_, rfl, h.write lt (small (orV_ok ok (R r) (imm x))) e⟩
  case andi rd r x => exact ⟨_, rfl, h.write lt (small (andV_ok ok (R r) (imm x))) e⟩
  case slli rd r k => exact ⟨_, rfl, h.write lt (shlV_ok ok (R r) k) e⟩
  case srli rd r k => exact ⟨_, rfl, h.write lt (small (shrV_ok ok (R r) k)) e⟩
  case srai rd r k =>
    unfold Sym.sra at e
    split at e
    next q =>
      rw [Nat.blt_eq] at q
      refine ⟨_, rfl, h.write lt ?_ e⟩
      rw [sra_small _ _ (Nat.lt_of_le_of_lt (R r).2 q)]
      exact shrV_ok ok (R r) k
    · contradiction
  case add rd a b => exact ⟨_, rfl, h.write lt (addV_ok ok (R a) (R b)) e⟩
  case sub rd a b => exact ⟨_, rfl, h.write lt (subV_ok ok (R a) (R b)) e⟩
  case sltu rd a b => exact ⟨_, rfl, h.write lt (small (ltuV_ok ok (R a) (R b))) e⟩
  case xor rd a b => exact ⟨_, rfl, h.write lt (small (xorV_ok ok (R a) (R b))) e⟩
  case or rd a b => exact ⟨_, rfl, h.write lt (small (orV_ok ok (R a) (R b))) e⟩
  case and rd a b => exact ⟨_, rfl, h.write lt (small (andV_ok ok (R a) (R b))) e⟩
  case mul rd a b => exact ⟨_, rfl, h.write lt (mulV_ok ok (R a) (R b)) e⟩
end

/-! ## Decoded code -/

/-- `ops` is what the decoder makes of the bytes of `rom`. -/
structure Code (rom : Image) (ops : List Instr) : Prop where
  decoded : rom.text.map (fun c => decode (word c)) = ops.map some

def fetchI (ops : List Instr) (b pc : Nat) : Option Instr :=
  if Nat.ble b pc && (Nat.blt (pc + 4) 4294967296 && Nat.beq (pc % 4) 0) then ops[(pc - b) / 4]?
  else none

/-- An address that is not inside the instruction image. -/
def Outside (rom : Image) (a : Nat) : Prop :=
  a < rom.base ∨ rom.base + 4 * rom.text.length ≤ a

theorem fetchI_ok {rom : Image} {ops : List Instr} (code : Code rom ops) {s : State} {i : Instr}
    (h : fetchI ops rom.base s.pc = some i) :
    machine rom s = exec i s ∧ s.pc + 4 < 4294967296 ∧ ∀ a, Outside rom a → s.pc ≠ a := by
  unfold fetchI at h
  split at h
  next g =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at g
    obtain ⟨g1, g2, g3⟩ := g
    have hi := congrArg (fun l => l[(s.pc - rom.base) / 4]?) code.decoded
    simp only [List.getElem?_map, h, Option.map_some] at hi
    have len : rom.text.length = ops.length := by
      simpa using congrArg List.length code.decoded
    obtain ⟨inb, _⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨?_, g2, ?_⟩
    · have ix : index rom.base s.pc = some ((s.pc - rom.base) / 4) := by
        unfold index
        exact ite_eq_left ⟨g1, show s.pc < 4294967296 by omega, g3⟩
      cases hc : rom.text[(s.pc - rom.base) / 4]? with
      | none => rw [hc] at hi; contradiction
      | some c =>
        rw [hc] at hi
        have hd : decode (word c) = some i := by simpa using hi
        unfold machine
        rw [ix]
        simp only [bind, Option.bind, hc, hd]
    · intro a ha e
      unfold Outside at ha
      rw [len] at ha
      omega
  · contradiction

def isRet : Instr → Bool
  | .jalr rd r d => Nat.beq rd.val 0 && (Nat.beq r.val 1 && decide (d = 0))
  | _ => false

theorem isRet_ok {i : Instr} (h : isRet i = true) : i = .jalr 0 1 0 := by
  unfold isRet at h
  split at h
  next rd r d =>
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
    rw [show rd = 0 from Fin.ext h.1, show r = 1 from Fin.ext h.2.1, h.2.2]
  · contradiction

/-- `Returns` from RV2Lean with the number of executed instructions. -/
inductive ReturnsIn (rom : Image) (stop : Nat) : Nat → State → State → Prop
  | here (s) : (s.halted || s.trap.isSome) = false → s.pc = stop → ReturnsIn rom stop 0 s s
  | step {n s t u} : (s.halted || s.trap.isSome) = false → s.pc ≠ stop →
      machine rom s = some t → ReturnsIn rom stop n t u → ReturnsIn rom stop (n+1) s u

theorem ReturnsIn.returns {rom : Image} {stop n : Nat} {s t : State}
    (h : ReturnsIn rom stop n s t) : Returns rom stop s t := by
  induction h with
  | here s l p => exact .here s l p
  | step l p m _ ih => exact .step l p m ih

/-- Run until a return instruction, for at most as many instructions as the budget. -/
def run (C : Shape) (ops : List Instr) (b : Nat) : Nat → Sym → Option Sym
  | 0, _ => none
  | n+1, σ =>
    match fetchI ops b σ.pc with
    | none => none
    | some i =>
      if isRet i then some σ else
      match step C i σ with
      | none => none
      | some σ' => run C ops b n σ'

theorem run_ok {C : Shape} {ρ : Env} {s₀ : State} {rom : Image} {ops : List Instr}
    (code : Code rom ops) (pl : Placed C ρ s₀.memory) {σ' : Sym} :
    ∀ n (σ : Sym) (s : State), Rel C ρ s₀ σ s → run C ops rom.base n σ = some σ' →
    ∃ s' k, k < n ∧ Rel C ρ s₀ σ' s' ∧ ∀ stop, Outside rom stop → ∀ m u,
      ReturnsIn rom stop m s' u → ReturnsIn rom stop (m + k) s u := by
  intro n
  induction n with
  | zero => intro σ s _ h; contradiction
  | succ n ih =>
    intro σ s r h
    unfold run at h
    split at h
    · contradiction
    next i hf =>
      split at h
      · cases h; exact ⟨s, 0, Nat.succ_pos n, r, fun _ _ _ _ h => h⟩
      split at h
      · contradiction
      next τ hs =>
        rw [← r.pc] at hf
        obtain ⟨m, lt, out⟩ := fetchI_ok code hf
        rw [r.pc] at lt
        obtain ⟨t, he, rt⟩ := step_ok pl r lt hs
        obtain ⟨s', k, hk, r', go⟩ := ih τ t rt h
        exact ⟨s', k + 1, Nat.succ_lt_succ hk, r', fun stop o j u q =>
          .step r.live (out stop o) (m.trans he) (go stop o j u q)⟩

/-! ## Whole functions -/

def saved : List Reg := [2,3,4,8,9,18,19,20,21,22,23,24,25,26,27]

/-- What to look for in the final state: `a0` and memory cells `(j, off, w, value)`. -/
structure Expect where
  result : Option E := none
  outs : List (Nat × Nat × Nat × E) := []

/-- Registers at entry. `args r` describes a register that the contract fixes. -/
def entryReg (cap : Caps) (args : Nat → Option E) (r : Nat) : V :=
  match args r with
  | some e => mk cap e 4294967295
  | none => ⟨.cons 1 (.reg r) .nil, 4294967295⟩

def start (C : Shape) (entry : Nat) (args : Nat → Option E) : Sym :=
  ⟨entry, (List.range 32).map (entryReg C.cap args), []⟩

def finish (C : Shape) (ops : List Instr) (b : Nat) (σ₀ : Sym) (g : Expect) (σ : Sym) : Bool :=
  (match fetchI ops b σ.pc with | some i => isRet i | none => false) &&
  (E.eqb (σ.get 1).p (σ₀.get 1).p &&
  (saved.all (fun r => E.eqb (σ.get r).p (σ₀.get r).p) &&
  ((match g.result with | some e => E.eqb (σ.get 10).p e | none => true) &&
  g.outs.all (fun o => match o with
    | (j, off, w, e) => Nat.ble (off + w) (C.at j).size &&
      (match lookup C.cap j off w σ.log with | some v => E.eqb v.p e | none => false)))))

def accepts (C : Shape) (ops : List Instr) (b entry fuel : Nat) (args : Nat → Option E)
    (g : Expect) : Bool :=
  match run C ops b fuel (start C entry args) with
  | some σ => finish C ops b (start C entry args) g σ
  | none => false

/-- State of the caller at the call. The return address is any aligned address
outside the function's own code, so a return to a fixed address cannot pass. -/
structure Called (rom : Image) (ra : Nat) (s : State) : Prop where
  pc : s.pc = rom.entry
  live : (s.halted || s.trap.isSome) = false
  link : Machine.RiscV.read s 1 = ra
  aligned : ra % 4 = 0
  outside : Outside rom ra

/-- What every accepted function guarantees, whatever it computes. -/
structure Clean (C : Shape) (base : Nat → Nat) (ra : Nat) (s t : State) : Prop where
  pc : t.pc = ra
  live : (t.halted || t.trap.isSome) = false
  /-- sp, gp, tp and s0 to s11 -/
  saved : frame t = frame s
  size : t.memory.length = s.memory.length
  /-- only the writable regions can change -/
  memory : ∀ i, (∀ j, (C.at j).writable = true → i < base j ∨ base j + (C.at j).size ≤ i) →
    t.memory[i]? = s.memory[i]?
  /-- every access is aligned and inside a declared region -/
  events : ∃ new, t.events = s.events ++ new ∧
    ∀ e ∈ new, match e with
      | .load a n => 0 < n ∧ a % n = 0 ∧ ∃ j, base j ≤ a ∧ a + n ≤ base j + (C.at j).size
      | .store a n _ => 0 < n ∧ a % n = 0 ∧ ∃ j, (C.at j).writable = true ∧
          base j ≤ a ∧ a + n ≤ base j + (C.at j).size
      | .fence .. => False

theorem and_link (x : Nat) (h : x % 2 = 0) (lt : x < 4294967296) : x &&& 0xfffffffe = x := by
  rw [and_split, h]
  have e : (0xfffffffe : Nat) / 2 = 2^31 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem ret_ok (s : State) (ra : Nat) (link : Machine.RiscV.read s 1 = ra) (al : ra % 4 = 0) :
    exec (.jalr 0 1 0) s = some {s with pc := ra} := by
  have lt := read_lt s 1
  rw [link] at lt
  have a : addr s 1 0 = ra := by
    unfold addr
    rw [link, imm_ok _ _ lt]
    exact Nat.mod_eq_of_lt lt
  have b : addr s 1 0 &&& 0xfffffffe = ra := by rw [a]; exact and_link ra (by omega) lt
  change some (if (addr s 1 0 &&& 0xfffffffe) % 4 = 0 then
    {s with pc := addr s 1 0 &&& 0xfffffffe} else trapState s 6) = _
  rw [b, ite_eq_left al]

theorem loadLE_ok (s : State) (p w : Nat) (h1 : p + w ≤ s.memory.length)
    (h2 : p + w ≤ 4294967296) : loadLE s p w = some (Stride.fetch s.memory p w) :=
  Stride.fetch_ok s _ _ _ rfl ⟨h1, h2⟩

theorem read_small (s : State) (r : Reg) :
    @LT.lt Nat _ (Machine.RiscV.read s r) 4294967296 := read_lt s r

theorem start_ok {C : Shape} {ρ : Env} {s : State} {entry : Nat} {args : Nat → Option E}
    (ok : ρ.Ok C.cap) (live : (s.halted || s.trap.isSome) = false) (pc : s.pc = entry)
    (regs : ∀ r : Reg, ρ.reg r.val = Machine.RiscV.read s r)
    (fixed : ∀ (r : Reg) e, args r.val = some e → r ≠ 0 ∧
      Machine.RiscV.read s r = e.val ρ % 4294967296) :
    Rel C ρ s (start C entry args) s := by
  refine ⟨live, pc, by simp [start], ?_, by simp [start], rfl, ⟨[], by simp, by simp⟩⟩
  intro r
  unfold Sym.get
  split
  next z =>
    rw [Nat.beq_eq] at z
    have : r = 0 := Fin.ext z
    subst this
    exact const_ok (by decide)
  · have lt := read_small s r
    simp only [start, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range r.isLt, Option.map_some, Option.getD_some, entryReg]
    split
    next e he => exact mk_ok ok (fixed r e he).2 (Nat.le_of_lt_succ lt)
    · refine ⟨?_, Nat.le_of_lt_succ lt⟩
      simp only [E.val, regs r, Nat.one_mul, Nat.add_zero]
      exact (Nat.mod_eq_of_lt lt).symm

/-- A successful check is a theorem about the bytes. -/
theorem accepts_ok {C : Shape} {ρ : Env} {s : State} {rom : Image} {ops : List Instr}
    {fuel ra : Nat} {args : Nat → Option E} {g : Expect} (code : Code rom ops)
    (acc : accepts C ops rom.base rom.entry fuel args g = true)
    (pl : Placed C ρ s.memory) (call : Called rom ra s)
    (regs : ∀ r : Reg, ρ.reg r.val = Machine.RiscV.read s r)
    (fixed : ∀ (r : Reg) e, args r.val = some e → r ≠ 0 ∧
      Machine.RiscV.read s r = e.val ρ % 4294967296) :
    ∃ t n, n ≤ fuel ∧ ReturnsIn rom ra n s t ∧ Clean C ρ.base ra s t ∧
      (∀ e, g.result = some e → Machine.RiscV.read t 10 = e.val ρ % 4294967296) ∧
      (∀ j off w e, (j, off, w, e) ∈ g.outs →
        loadLE t (ρ.base j + off) w = some (e.val ρ % 4294967296)) := by
  have r0 : Rel C ρ s (start C rom.entry args) s :=
    start_ok pl.ok call.live call.pc regs fixed
  unfold accepts at acc
  split at acc
  next σ hr =>
    obtain ⟨u, k, hk, ru, go⟩ := run_ok code pl fuel _ _ r0 hr
    simp only [finish, Bool.and_eq_true] at acc
    obtain ⟨a1, a2, a3, a4, a5⟩ := acc
    have same : ∀ r : Reg, E.eqb (σ.get r).p ((start C rom.entry args).get r).p = true →
        Machine.RiscV.read u r = Machine.RiscV.read s r := by
      intro r h
      rw [(ru.regs r).1, (r0.regs r).1, E.eqb_sound _ _ h]
    split at a1
    next i hf =>
      rw [isRet_ok a1, ← ru.pc] at hf
      obtain ⟨m, _, out⟩ := fetchI_ok code hf
      have link := (same 1 a2).trans call.link
      have ex := m.trans (ret_ok u ra link call.aligned)
      refine ⟨{u with pc := ra}, 1 + k, by omega, go ra call.outside 1 _
        (.step ru.live (out ra call.outside) ex (.here _ ru.live rfl)), ?_, ?_, ?_⟩
      · refine ⟨rfl, ru.live, ?_, ?_, ?_, ru.events.imp fun new h => ⟨h.1, fun e he => ?_⟩⟩
        · apply List.map_congr_left
          intro r hr
          exact same r (List.all_eq_true.mp a3 r hr)
        · change u.memory.length = _
          rw [ru.memory, replay_length]
        · intro i hi
          change u.memory[i]? = _
          rw [ru.memory]
          exact replay_frame pl σ.log ru.log i hi
        · have q := h.2 e he
          cases e <;> exact q
      · intro e he
        rw [he] at a4
        change Machine.RiscV.read u 10 = _
        rw [(ru.regs 10).1, E.eqb_sound _ _ a4]
      · intro j off w e he
        have q := List.all_eq_true.mp a5 _ he
        simp only [Bool.and_eq_true, Nat.ble_eq] at q
        obtain ⟨q1, q2⟩ := q
        split at q2
        next v hv =>
          have b1 := pl.inside j
          have b2 := pl.below j
          have l := lookup_ok pl q1 σ.log ru.log hv
          rw [← ru.memory] at l
          have len : u.memory.length = s.memory.length := by rw [ru.memory, replay_length]
          refine (loadLE_ok {u with pc := ra} (ρ.base j + off) w
            (show _ ≤ u.memory.length by omega) (by omega)).trans ?_
          change some (Stride.fetch u.memory (ρ.base j + off) w) = _
          rw [l.1, E.eqb_sound _ _ q2]
        · contradiction
    · contradiction
  · contradiction

end VerifiedOpt
