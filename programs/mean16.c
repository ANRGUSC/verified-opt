#include "common.h"
uint32_t mean16(const uint16_t *restrict x) {
    uint32_t s = 0;
    ALIGNED(x);
    for (int i = 0; i < 16; i++) {
        ASSUME(x[i] < 4096);
        s += x[i];
    }
    return s >> 4;
}
