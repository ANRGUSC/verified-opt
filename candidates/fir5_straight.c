/* AI-written C: packed filter without a loop, the same operations as the funnel generator */
#include "common.h"
typedef uint32_t __attribute__((may_alias)) pair;
#define OUT(u0, w1, u1) ((u0 + ((w1 + (u0 >> 16)) << 2) + u1 * 0x40001) >> 4 & 0x0fff0fff)
void fir5(const uint16_t *restrict x, uint16_t *restrict y) {
    ALIGNED(x);
    ALIGNED(y);
    const pair *in = (const pair *)x;
    pair *out = (pair *)y;
    uint32_t w[10], u[9];
    w[0] = in[0]; w[1] = in[1]; u[0] = w[0] + w[1];
    w[2] = in[2]; u[1] = w[1] + w[2]; out[0] = OUT(u[0], w[1], u[1]);
    w[3] = in[3]; u[2] = w[2] + w[3]; out[1] = OUT(u[1], w[2], u[2]);
    w[4] = in[4]; u[3] = w[3] + w[4]; out[2] = OUT(u[2], w[3], u[3]);
    w[5] = in[5]; u[4] = w[4] + w[5]; out[3] = OUT(u[3], w[4], u[4]);
    w[6] = in[6]; u[5] = w[5] + w[6]; out[4] = OUT(u[4], w[5], u[5]);
    w[7] = in[7]; u[6] = w[6] + w[7]; out[5] = OUT(u[5], w[6], u[6]);
    w[8] = in[8]; u[7] = w[7] + w[8]; out[6] = OUT(u[6], w[7], u[7]);
    w[9] = in[9]; u[8] = w[8] + w[9]; out[7] = OUT(u[7], w[8], u[8]);
}
