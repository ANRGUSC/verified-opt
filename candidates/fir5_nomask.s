# AI-written and wrong: packed loop without the lane mask, so bits leak between outputs
  .globl fir5
fir5:
  lw   a2, 0(a0)
  lw   a3, 4(a0)
  li   a5, 0x40001
  add  a2, a2, a3
  addi a6, a1, 32
1:
  lw   a7, 8(a0)
  addi a0, a0, 4
  srli t0, a2, 16
  add  t0, t0, a3
  slli t0, t0, 2
  add  t0, t0, a2
  add  a2, a3, a7
  mv   a3, a7
  mul  t1, a2, a5
  add  t0, t0, t1
  srli t0, t0, 4
  sw   t0, 0(a1)
  addi a1, a1, 4
  bne  a1, a6, 1b
  ret
