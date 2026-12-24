#include "common.h"
/* The filter of fir5.c for any positive multiple of four outputs. */
void firn(const uint16_t *restrict x, uint16_t *restrict y, uint32_t n) {
    ALIGNED(x);
    ALIGNED(y);
    ASSUME(n > 0 && n % 4 == 0 && n < 0x20000000);
    for (uint32_t i = 0; i < n; i++) {
        for (int j = 0; j < 5; j++) ASSUME(x[i + j] < 4096);
        y[i] = (uint16_t)((x[i] + 4 * x[i+1] + 6 * x[i+2] + 4 * x[i+3] + x[i+4]) >> 4);
    }
}
