"""Tests of the untrusted tools. Lean decides correctness, not these tests."""
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from verified_opt import build, codegen, elf, kernels, peephole, rv32  # noqa: E402

DRIVER = r"""
typedef unsigned u32;
extern unsigned char code[], args[], ram[], ram_end[];
static long sys(long n, long a, long b, long c) {
    register long a0 asm("a0") = a, a1 asm("a1") = b, a2 asm("a2") = c, a7 asm("a7") = n;
    asm volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
    return a0;
}
void _start(void) {
    u32 *a = (u32 *)args;
    u32 r = ((u32 (*)(u32, u32, u32))code)(a[0], a[1], a[2]);
    sys(64, 1, (long)&r, 4);
    sys(64, 1, (long)ram, ram_end - ram);
    sys(93, 0, 0, 0);
}
"""


def shipped():
    return sorted((ROOT / "artifacts").glob("*/*.elf"))


class Decoder(unittest.TestCase):
    def test_round_trip_through_the_assembler(self):
        for path in shipped():
            with self.subTest(path.name), tempfile.TemporaryDirectory() as d:
                image = elf.read(path)
                source = Path(d) / "x.s"
                source.write_text(peephole.assembly("f", peephole.lift(image)))
                build.assemble(source, "f", Path(d) / "x.elf")
                self.assertEqual(elf.read(Path(d) / "x.elf").code, image.code)

    def test_agrees_with_objdump(self):
        for path in shipped()[::7]:
            text = build.run("riscv64-unknown-elf-objdump", "-d", "-M", "no-aliases", path)
            names = [line.split("\t")[2].strip() for line in text.splitlines() if line.count("\t") >= 2]
            self.assertEqual(names, [rv32.decode(w)[0] for w in elf.read(path).words])

    def test_rejects_unknown_words(self):
        for w in (0, 0xFFFFFFFF, 0x00000073):
            with self.assertRaises(ValueError):
                rv32.decode(w)


@unittest.skipUnless(shutil.which("qemu-riscv32"), "needs qemu-riscv32")
class Qemu(unittest.TestCase):
    """The counting emulator and QEMU compute the same result and memory."""

    def test_shipped_programs(self):
        rng = random.Random(1)
        for path in shipped():
            with self.subTest(path.relative_to(ROOT)), tempfile.TemporaryDirectory() as d:
                d, image = Path(d), elf.read(path)
                kernel = kernels.KERNELS[path.parent.name]
                regs, memory = [0] * 32, bytearray(rng.randbytes(kernels.MEMORY))
                kernel.setup(rng, "edges", regs, memory)
                pointers = 0 if kernel.name == "mean2" else 0x20000000
                (d / "code.bin").write_bytes(image.code)
                (d / "ram.bin").write_bytes(memory)
                (d / "args.bin").write_bytes(struct.pack("<3I", *((regs[r] + pointers) & rv32.M for r in (10, 11)), regs[12]))
                (d / "blob.s").write_text(
                    f'.section .text\n.globl code\n.balign 4\ncode: .incbin "{d}/code.bin"\n'
                    f'.section .ram,"aw"\n.globl ram, ram_end\nram: .incbin "{d}/ram.bin"\nram_end:\n'
                    f'.section .data\n.balign 4\n.globl args\nargs: .incbin "{d}/args.bin"\n')
                (d / "driver.c").write_text(DRIVER)
                build.run(build.GCC, *build.TARGET, "-O1", "-nostdlib", "-static", "-ffreestanding",
                          "-Wl,--section-start=.ram=0x20000000", d / "driver.c", d / "blob.s", "-o", d / "test")
                out = subprocess.run(["qemu-riscv32", d / "test"], capture_output=True, check=True).stdout
                regs[2] = kernels.MEMORY
                scratch = bytearray(memory)
                after, _ = rv32.execute(image, regs, scratch)
                if kernel.name.startswith("mean"):
                    self.assertEqual(int.from_bytes(out[:4], "little"), after[10])
                stack = kernels.MEMORY - kernels.STACK
                self.assertEqual(out[4:4 + stack], bytes(scratch[:stack]))


class Oracle(unittest.TestCase):
    """The test harness notices wrong programs."""

    def build(self, name, text):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "x.s").write_text(text)
            build.assemble(Path(d) / "x.s", name, Path(d) / "x.elf")
            return elf.read(Path(d) / "x.elf")

    def test_wrong_programs_fail(self):
        for name, why in (("fir5_nomask", "wrong result"), ("mean2_overflow", "wrong result")):
            kernel = kernels.KERNELS[name.split("_")[0]]
            image = self.build(kernel.name, (ROOT / f"candidates/{name}.s").read_text())
            self.assertEqual(kernels.test(kernel, image), (None, why))

    def test_convention_violations_fail(self):
        for body, why in (("li s0, 1", "callee-saved"), ("sw a0, -400(sp)", "outside the outputs"),
                          ("sw a0, 1(sp)", "access of 4 bytes")):
            image = self.build("mean2", f".globl mean2\nmean2:\n{body}\nand a2,a0,a1\nxor a0,a0,a1\n"
                                        "srli a0,a0,1\nadd a0,a0,a2\nret\n")
            self.assertIn(why, kernels.test(kernels.KERNELS["mean2"], image)[1])


class Generators(unittest.TestCase):
    def test_lane_bound(self):
        self.assertTrue(codegen.lanes_fit((1, 4, 6, 4, 1)))
        self.assertFalse(codegen.lanes_fit((1, 4, 6, 5, 1)))
        self.assertIsNone(codegen.packed("f", (1, 4, 6, 5, 1), 4, 16))

    def test_binomial_order(self):
        self.assertEqual(codegen.binomial_order((1, 4, 6, 4, 1)), 4)
        self.assertIsNone(codegen.binomial_order((1, 4, 5, 4, 1)))


if __name__ == "__main__":
    unittest.main()
