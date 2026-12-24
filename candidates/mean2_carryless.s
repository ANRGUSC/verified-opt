# AI-written: common bits plus half of the differing bits, so no carry is lost
  .globl mean2
mean2:
  and  a2, a0, a1
  xor  a0, a0, a1
  srli a0, a0, 1
  add  a0, a0, a2
  ret
