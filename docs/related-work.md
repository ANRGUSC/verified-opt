# Related work

Sources we opened for this page. It is a short list and makes no claim to be complete.

| Work | What it checks | How | Difference here |
|---|---|---|---|
| [STOKE](https://arxiv.org/pdf/1211.0557) | Rewrites of loop-free x86-64 code | Random search guided by tests, then an SMT-based validator | We use the same order of cheap tests first and a proof last. Our checker has a Lean soundness proof, and it covers loops with fixed or symbolic counts. Our search is far smaller |
| [Souper](https://arxiv.org/pdf/1711.04422) | Rewrites of loop-free integer fragments of LLVM IR | Synthesis, with an SMT solver for equivalence | Ours is about linked machine code and needs no solver. Souper covers far more code automatically |
| [WebAssembly superoptimization](https://arxiv.org/pdf/2002.10213) | Souper replacements in a C to WebAssembly pipeline | SMT for each replacement, then comparison of outputs | Our WebAssembly theorems are about the final bytes. There are only three |
| [arm-tv](https://www2.cs.utah.edu/~regehr/papers/arm-tv.pdf) | AArch64 output of LLVM against its IR | Lifts assembly to IR and asks Alive2 for bounded refinement | It validates a compiler on general code. We compare a few functions with a specification independent of any source language |
| [Doppio](https://github.com/leanprover/doppio) at 519cff1 | One hand-optimised x86-64 proof checker, by the digest of its binary | Contracts for each assembly function, proved in Lean, composed into one theorem | We follow its method: AI-written machine code, one theorem about exact bytes. Our programs are tiny, and one checker replaces most of the manual proof |
| [RV2Lean](https://github.com/ANRGUSC/rv2lean) at 674022b | RV32 binaries | Generates Lean transformers with proofs | We use its decoder, semantics and memory lemmas. We add normal forms with bounds, any return address, step bounds and the search |
| [wasm2lean](https://github.com/ANRGUSC/wasm2lean) at 0283c52 | WebAssembly modules | Generates Lean equations with proofs | We use its equations and add the link to the shared specification |

**What may be new.** We know of no other tool that combines these three: a search over RV32IM programs, a symbolic checker proved sound in Lean, and final theorems that bound the instruction count of a linked binary. We have not surveyed the literature well enough to claim priority. CompCert, egg and other verified compilers are relevant and are missing because we did not open their papers for this page.
