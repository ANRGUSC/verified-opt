# verified-opt

**Search for faster RV32IM machine code, and keep only programs whose exact bytes are proved correct in Lean 4.**

You write a specification. `verified-opt` builds the compilers' versions, proposes other programs, tests them in an emulator, and asks Lean to prove the survivors. Compiler output and candidates meet the same contract, so a proved program can replace the compiler's.

## Results

Executed instructions for each kernel. The compilers get the same facts as the proof: 12-bit samples, aligned buffers, no overlap. Every number belongs to a proved program, except the one marked †.

| Kernel | Best of `-O0` to `-Os`, plain C | Best build of rewritten C | Best other candidate |
|---|---:|---:|---:|
| `mean2`, mean of two 32-bit words | 6 | **5** | **5** |
| `mean16`, mean of 16 samples | 33 | **19** | **19** |
| `fir5`, 5-tap filter, 16 outputs | 150 | **96** | **96** |
| `firn`, the same filter for any N, at N = 64 | 896 † | **410** | **410** |

**All of this gain comes from rewriting the algorithm. Work below C adds nothing here.** The filters and `mean16` read two samples with one load and keep two sums in one register. Once we wrote that in C, GCC 13.2 reached the same counts as our generators and hand-written assembly, though only with the right flags. For `fir5`, `-Os` gives 96 instructions and `-O3` gives 128.

Below C we gained only in small loops, of at most 100 bytes of code:

| Kernel | Plain C | Rewritten C | Hand-written loop |
|---|---:|---:|---:|
| `fir5` | 260 | 136 | **129** |
| `firn` at N = 64 | 1029 | 552 | **490** |

The size limit matters. GCC `-Os` builds `firn` in 104 bytes with 522 instructions, so the gain there is 6% and not 11%.

Proofs matter for both routes. The packed programs are easy to get wrong: without one mask, `fir5` leaks bits between neighbouring outputs.

† GCC `-O3` unrolls this loop and our loop rule does not cover it, so 896 is tested and not proved. The best proved plain build takes 1029.

These are instruction counts. They are not cycles, time or energy. [results/](results) has every baseline and candidate with code bytes, loads and stores.

**Search log.** The search tried 975 candidates. 777 failed a test, 129 repeated earlier code, 66 were proved and 3 were left unproved. Our automatic one-instruction rewrites found nothing: of 861, 775 failed a test and 86 were duplicates. The median proof check took 2.9 seconds on a GitHub runner and the longest 12.3.

## What is proved

[`Binaries/fir5_funnel.lean`](Binaries/fir5_funnel.lean) contains the bytes of one linked ELF file and this theorem:

```lean
theorem correct : Fir5.Implements image 96
```

[`Implements`](VerifiedOpt/Kernels/Fir.lean) says that for every machine state that meets the preconditions, the code

- returns to its caller within 96 instructions, for **every** aligned return address outside the code
- leaves `(x[n] + 4x[n+1] + 6x[n+2] + 4x[n+3] + x[n+4]) / 16` in each output
- restores `sp`, `gp`, `tp` and `s0` to `s11`
- changes no memory except the outputs and 256 bytes below the stack pointer
- makes only aligned accesses inside its buffers and that stack area

`firn` has the same kind of theorem for every positive multiple of four outputs, with a bound such as `10 + 25 * (N / 4)`. It uses no stack.

Quantifying over the return address matters. With one fixed return address, a function that jumps to a wrong address can look correct ([rv2lean issue 20](https://github.com/ANRGUSC/rv2lean/issues/20)). [Controls.lean](tests/lean/Controls.lean) proves that our contract rejects both programs from that issue, and that the preconditions can be met.

**Second target.** [wasm/](wasm) proves three clang `-O2` builds for WebAssembly, two of plain C and one of packed C, against the same [Spec.lean](VerifiedOpt/Spec.lean). The packed `mean16` takes 27 instructions and 8 loads, against 51 and 16 for clang `-O2` on the plain C. Those theorems cover the result, termination and unchanged memory.

## How it works

1. [codegen.py](src/verified_opt/codegen.py) and [peephole.py](src/verified_opt/peephole.py) propose programs. [candidates/](candidates) adds AI-written C and assembly, including two that are wrong on purpose.
2. An emulator discards programs that fail a test.
3. [A symbolic checker](VerifiedOpt/Run.lean), written and proved sound in Lean, runs the decoded bytes. It keeps every register as a sum of input bytes with a bound, so `(x + 65536*y) >> 16` becomes `y` when `x` is small. Lean's kernel evaluates it.
4. Programs that no other program beats in instructions, bytes and memory accesses are kept.

The Python code is not trusted. It can miss a good program, but it cannot make Lean accept a wrong one.

## What you trust

- Lean's kernel, and RV2Lean's decoder and model of RV32IM. The model has separate, immutable code memory and no interrupts.
- The contracts and [Spec.lean](VerifiedOpt/Spec.lean).
- The link from each ELF file to the bytes in its module. CI checks the digests and regenerates the modules.

Theorems use only `propext`, `Classical.choice` and `Quot.sound`. The checker accepts only straight-line code and loops with a known count, plus one counted loop with a symbolic length. It refuses branches on data, calls and division.

## Reproduce

You need Linux, Python 3.11, [elan](https://github.com/leanprover/elan), and on Ubuntu 24.04 the packages `gcc-riscv64-unknown-elf` and `clang-18`.

```sh
pip install -e .
verified-opt report                 # the recorded results
lake build VerifiedOpt              # the checker and its soundness proof
verified-opt verify                 # prove every committed binary
verified-opt optimize fir5          # repeat a search, with proofs
```

`verified-opt reproduce` rebuilds every program and compares digests and counts. It needs no Lean. [Related work](docs/related-work.md) lists what we build on.

BSD 3-Clause. RV2Lean and wasm2lean keep their own licences.
