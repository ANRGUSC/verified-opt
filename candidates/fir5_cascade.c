/* AI-written C: binomial weights as four stages of neighbour sums */
#include "common.h"
void fir5(const uint16_t *restrict x, uint16_t *restrict y) {
    uint32_t p0 = x[3], a = x[2] + p0, b = x[1] + x[2], c = x[0] + x[1];
    uint32_t p1 = a, p2 = b + a, p3 = c + b + p2;
    for (int n = 0; n < 16; n++) {
        uint32_t s0 = x[n + 4], s1 = s0 + p0, s2 = s1 + p1, s3 = s2 + p2;
        y[n] = (uint16_t)((s3 + p3) >> 4);
        p0 = s0; p1 = s1; p2 = s2; p3 = s3;
    }
}
