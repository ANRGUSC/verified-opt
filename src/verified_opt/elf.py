"""Read the single executable segment of a linked RV32IM ELF file."""
from dataclasses import dataclass
import hashlib
from pathlib import Path
import struct


@dataclass(frozen=True)
class Image:
    base: int
    entry: int
    code: bytes
    offset: int
    sha256: str

    @property
    def words(self):
        return [w for (w,) in struct.iter_unpack("<I", self.code)]


def read(path):
    raw = Path(path).read_bytes()

    def need(ok, why):
        if not ok:
            raise ValueError(f"{path}: {why}")

    need(raw[:7] == b"\x7fELF\x01\x01\x01", "need a little-endian ELF32 file")
    kind, machine, _, entry, phoff, _, flags, _, phsize, phnum = struct.unpack_from("<HHIIIIIHHH", raw, 16)
    need(kind == 2 and machine == 243, "need a linked RISC-V executable")
    need(flags == 0, "need RV32IM without compressed instructions and soft-float ILP32")
    segments = [struct.unpack_from("<8I", raw, phoff + i * phsize) for i in range(phnum)]
    loads = [s for s in segments if s[0] == 1]
    need(len(loads) == 1, "need exactly one load segment")
    _, offset, base, _, size, memory, permissions, _ = loads[0]
    need(permissions == 5 and memory == size, "need a read-execute segment without zero fill")
    need(size and size % 4 == 0 and base % 4 == 0 and offset + size <= len(raw), "bad segment size")
    need(base <= entry < base + size and entry % 4 == 0, "bad entry point")
    return Image(base, entry, raw[offset:offset + size], offset, hashlib.sha256(raw).hexdigest())
