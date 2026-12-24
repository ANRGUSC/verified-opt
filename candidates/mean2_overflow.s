# AI-written and wrong: loses the carry of the 32-bit sum
  .globl mean2
mean2:
  add  a0, a0, a1
  srli a0, a0, 1
  ret
