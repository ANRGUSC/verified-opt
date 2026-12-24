#include "common.h"
/* Binomial weights 1 4 6 4 1, then a division by 16. */
void fir5(const uint16_t *restrict x, uint16_t *restrict y) {
    ALIGNED(x);
    ALIGNED(y);
    for (int n = 0; n < 16; n++) {
        for (int i = 0; i < 5; i++) ASSUME(x[n + i] < 4096);
        y[n] = (uint16_t)((x[n] + 4 * x[n+1] + 6 * x[n+2] + 4 * x[n+3] + x[n+4]) >> 4);
    }
}
