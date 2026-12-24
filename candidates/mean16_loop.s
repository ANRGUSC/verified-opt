# AI-written: packed accumulation in a loop, then a fold of the two lanes
  .globl mean16
mean16:
  addi a1, a0, 32
  li   a2, 0
1:
  lw   a3, 0(a0)
  addi a0, a0, 4
  add  a2, a2, a3
  bne  a0, a1, 1b
  slli a0, a2, 16
  add  a0, a0, a2
  srli a0, a0, 20
  ret
