#include <stdint.h>
/* The compiler receives the same facts as the proof. */
#define ASSUME(c) do { if (!(c)) __builtin_unreachable(); } while (0)
#define ALIGNED(p) (p) = __builtin_assume_aligned((p), 4)
