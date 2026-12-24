"""Compile, assemble and link single functions with the installed cross compilers."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
GCC = "riscv64-unknown-elf-gcc"
LEVELS = ("O0", "O1", "O2", "O3", "Os")
TARGET = ["-march=rv32im", "-mabi=ilp32"]
C_FLAGS = ["-std=c11", "-ffreestanding", "-fno-asynchronous-unwind-tables", "-ffunction-sections"]
COMPILERS = {"gcc": [GCC], "clang": ["clang-18", "--target=riscv32-unknown-elf"]}


def run(*command):
    done = subprocess.run([str(c) for c in command], capture_output=True, text=True)
    if done.returncode:
        raise RuntimeError(f"{command[0]} failed\n{done.stderr.strip()}")
    return done.stdout


def versions():
    return {name: run(command[0], "--version").splitlines()[0] for name, command in COMPILERS.items()}


def link(obj, symbol, elf):
    run("riscv64-unknown-elf-ld", "-m", "elf32lriscv", "--build-id=none", "--gc-sections",
        "-T", ROOT / "programs/link.ld", "-e", symbol, obj, "-o", elf)


def compile_c(source, symbol, elf, compiler, flags):
    elf.parent.mkdir(parents=True, exist_ok=True)
    obj = elf.with_suffix(".o")
    run(*COMPILERS[compiler], *TARGET, *C_FLAGS, *flags, "-I", ROOT / "programs", "-c", source, "-o", obj)
    link(obj, symbol, elf)
    obj.unlink()


def assemble(source, symbol, elf):
    elf.parent.mkdir(parents=True, exist_ok=True)
    obj = elf.with_suffix(".o")
    run(GCC, *TARGET, "-c", source, "-o", obj)
    link(obj, symbol, elf)
    obj.unlink()
