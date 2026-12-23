#!/usr/bin/env python3
# g6codec.py -- lossless packing for order-20 graph6 records (each record: 'S' + 32 chars).
# All commands read stdin and write stdout.
#   g6-to-bin          text lines (33 bytes + newline) -> 24-byte binary records (6 bits per char, no padding lost)
#   bin-to-g6          24-byte binary records -> text lines (33 bytes + newline)
#   fc-enc W           concatenated fixed-width records of W bytes -> front-coded stream
#                      (per record: one byte p = shared prefix length with previous record, then W-p bytes)
#   fc-dec W [--nl]    inverse of fc-enc; --nl appends a newline after each restored W-byte record
import sys

import numpy as np

CHUNK = 200000
SHIFTS = np.array([5, 4, 3, 2, 1, 0], dtype=np.uint8)
WEIGHTS = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
HEADER = 83  # 'S' = chr(20 + 63), order 20


def die(msg):
    sys.stderr.write("g6codec: " + msg + "\n")
    sys.exit(1)


def g6_to_bin(inp, out):
    while True:
        raw = inp.read(34 * CHUNK)
        if not raw:
            break
        if len(raw) % 34:
            die("input is not a whole number of 34-byte text records")
        a = np.frombuffer(raw, dtype=np.uint8).reshape(-1, 34)
        if not np.all(a[:, 0] == HEADER):
            die("record does not start with 'S' (order is not 20)")
        if not np.all(a[:, 33] == 10):
            die("record is not 33 characters followed by newline")
        ch = a[:, 1:33]
        if not np.all((ch >= 63) & (ch <= 126)):
            die("character outside the graph6 range")
        v = ch - np.uint8(63)
        bits = (v[:, :, None] >> SHIFTS) & np.uint8(1)
        packed = np.packbits(bits.reshape(a.shape[0], 192), axis=1)
        out.write(packed.tobytes())


def bin_to_g6(inp, out):
    while True:
        raw = inp.read(24 * CHUNK)
        if not raw:
            break
        if len(raw) % 24:
            die("binary input is not a whole number of 24-byte records")
        p = np.frombuffer(raw, dtype=np.uint8).reshape(-1, 24)
        bits = np.unpackbits(p, axis=1).reshape(-1, 32, 6)
        v = (bits * WEIGHTS).sum(axis=2, dtype=np.uint8)
        o = np.empty((p.shape[0], 34), dtype=np.uint8)
        o[:, 0] = HEADER
        o[:, 1:33] = v + np.uint8(63)
        o[:, 33] = 10
        out.write(o.tobytes())


def fc_enc(inp, out, W):
    prev = np.zeros((1, W), dtype=np.uint8)
    while True:
        raw = inp.read(W * CHUNK)
        if not raw:
            break
        if len(raw) % W:
            die("front-coding input is not a whole number of records")
        r = np.frombuffer(raw, dtype=np.uint8).reshape(-1, W)
        ref = np.vstack([prev, r[:-1]])
        ne = ref != r
        first = np.where(ne.any(axis=1), ne.argmax(axis=1), W)
        keep = np.empty((r.shape[0], W + 1), dtype=bool)
        keep[:, 0] = True
        keep[:, 1:] = np.arange(W)[None, :] >= first[:, None]
        o = np.empty((r.shape[0], W + 1), dtype=np.uint8)
        o[:, 0] = first.astype(np.uint8)
        o[:, 1:] = r
        out.write(o[keep].tobytes())
        prev = r[-1:].copy()


def fc_dec(inp, out, W, nl):
    data = inp.read()
    total = len(data)
    res = bytearray()
    pos = 0
    prev = bytes(W)
    while pos < total:
        p = data[pos]
        if p > W:
            die("prefix length larger than record width (corrupt stream)")
        end = pos + 1 + (W - p)
        if end > total:
            die("truncated front-coded stream")
        rec = prev[:p] + data[pos + 1:end]
        res += rec
        if nl:
            res.append(10)
        prev = rec
        pos = end
    out.write(res)


def main():
    if len(sys.argv) < 2:
        die("usage: g6codec.py {g6-to-bin|bin-to-g6|fc-enc W|fc-dec W [--nl]}")
    cmd = sys.argv[1]
    inp = sys.stdin.buffer
    out = sys.stdout.buffer
    if cmd == "g6-to-bin":
        g6_to_bin(inp, out)
    elif cmd == "bin-to-g6":
        bin_to_g6(inp, out)
    elif cmd == "fc-enc":
        fc_enc(inp, out, int(sys.argv[2]))
    elif cmd == "fc-dec":
        fc_dec(inp, out, int(sys.argv[2]), "--nl" in sys.argv[3:])
    else:
        die("unknown command " + cmd)
    out.flush()


if __name__ == "__main__":
    main()
