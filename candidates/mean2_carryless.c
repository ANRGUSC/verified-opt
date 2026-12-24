/* AI-written C: common bits plus half of the differing bits */
#include "common.h"
uint32_t mean2(uint32_t a, uint32_t b) { return (a & b) + ((a ^ b) >> 1); }
