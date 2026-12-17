#!/usr/bin/env python3
"""
Recursive Block-Structured Walsh-Hadamard Transform Engine (`wht_engine.py`)
==========================================================================
Shared WHT backend used across the `ec-dlog-lhalf2-lean` prototype suite
(`part2_lhalf2compact.py`, `part5_a1_level2_wht_ladder.py`, `part6_v2_discoveries.py`).

Implements:
  1. Exact radix-2 butterfly FWHT (`fwht_butterfly`, `r * 2^r` ops) over C and F_p.
  2. Recursive Kronecker / axis-peeling block WHT (`wht_block_recursive`), mirroring
     the axis-splitting / head-peeling recursive decomposition architecture of
     Jacob Sussman's Lean-verified sub-(N log N) WHT/DFT repository:
       https://github.com/jacobalansussman/wht-power-saving-lean
       (package/leverAFc, exact Lean-proved saving 1 - z = 17887045 / 10^10,
        z = 0.9982112955, O(N (log N)^z) in the exact-arithmetic RAM model).
  3. Exact XOR-convolution doubling for Kiltz Appendix F Eq. (F.2) (`xor_conv_wht`)
     and RAM-model cost comparison (Naive 4^r vs Butterfly r*2^r vs Sussman 2^r * r^z).
"""

from __future__ import annotations
import math
from typing import List, Optional, Sequence, Tuple

# Exact Lean-verified exponent from jacobalansussman/wht-power-saving-lean (package/leverAFc)
SUSSMAN_WHT_SAVING = 17887045 / 10**10          # 1.7887045e-3
SUSSMAN_WHT_Z      = 1.0 - SUSSMAN_WHT_SAVING   # 0.9982112955


def _wht_base4(a0, a1, a2, a3, mod: Optional[int] = None):
    """Exact 2-axis (size-4) WHT base kernel (8 add/sub ops)."""
    b0 = a0 + a1
    b1 = a0 - a1
    b2 = a2 + a3
    b3 = a2 - a3
    c0, c1, c2, c3 = b0 + b2, b1 + b3, b0 - b2, b1 - b3
    if mod is not None:
        return [c0 % mod, c1 % mod, c2 % mod, c3 % mod]
    return [c0, c1, c2, c3]


def fwht_butterfly(vec: Sequence, mod: Optional[int] = None) -> List:
    """Standard iterative radix-2 butterfly FWHT (r * 2^r add/sub ops)."""
    n = len(vec)
    if n == 0 or (n & (n - 1)) != 0:
        raise ValueError(f"WHT length must be a power of 2, got {n}")
    res = [v % mod for v in vec] if mod is not None else list(vec)
    step = 1
    while step < n:
        for i in range(0, n, 2 * step):
            for j in range(step):
                u, v = res[i + j], res[i + j + step]
                if mod is not None:
                    res[i + j] = (u + v) % mod
                    res[i + j + step] = (u - v) % mod
                else:
                    res[i + j] = u + v
                    res[i + j + step] = u - v
        step <<= 1
    return res


def wht_block_recursive(vec: Sequence, mod: Optional[int] = None) -> List:
    """
    Recursive axis-splitting block WHT:
      WHT_{2^r} = (WHT_{2^a} (x) I_{2^b}) o (I_{2^a} (x) WHT_{2^b})
    with balanced axis split (a = r // 2, b = r - a) and size-4 base kernels.

    Structurally mirrors the recursive multi-axis block decomposition of
    `wht-power-saving-lean` (where large blocks split into smaller axis jobs with
    head-axis peeling achieving O(N (log N)^z), z = 1 - 17887045/10^10 in the RAM model).
    """
    n = len(vec)
    if n == 1:
        return [vec[0] % mod] if mod is not None else [vec[0]]
    if n == 2:
        u, v = vec[0], vec[1]
        return [(u + v) % mod, (u - v) % mod] if mod is not None else [u + v, u - v]
    if n == 4:
        return _wht_base4(vec[0], vec[1], vec[2], vec[3], mod=mod)
    if n == 0 or (n & (n - 1)) != 0:
        raise ValueError(f"WHT length must be a power of 2, got {n}")

    r = n.bit_length() - 1
    a = r // 2
    b = r - a
    na = 1 << a
    nb = 1 << b

    # Stage 1: Apply WHT_{2^b} along the inner (low-order) b axes
    mid = [None] * n
    for i in range(na):
        row = wht_block_recursive(vec[i * nb : (i + 1) * nb], mod=mod)
        mid[i * nb : (i + 1) * nb] = row

    # Stage 2: Apply WHT_{2^a} along the outer (high-order) a axes
    out = [None] * n
    for j in range(nb):
        col = [mid[i * nb + j] for i in range(na)]
        tcol = wht_block_recursive(col, mod=mod)
        for i in range(na):
            out[i * nb + j] = tcol[i]
    return out


def xor_conv_wht(u: Sequence, v: Sequence, mod: Optional[int] = None, use_block: bool = True) -> List:
    """
    Exact XOR-convolution (Kiltz Appendix F Eq. F.2 doubling):
        (u *_{XOR} v)[c] = sum_{a ^ b = c} u[a] * v[b]
                         = (1 / 2^r) * WHT(WHT(u) . WHT(v))[c].
    Uses `wht_block_recursive` by default (matching the recursive axis-splitting
    structure of `wht-power-saving-lean`).
    """
    n = len(u)
    assert len(v) == n
    wht_fn = wht_block_recursive if use_block else fwht_butterfly
    hu = wht_fn(u, mod=mod)
    hv = wht_fn(v, mod=mod)
    if mod is not None:
        prod = [(a * b) % mod for a, b in zip(hu, hv)]
        raw = wht_fn(prod, mod=mod)
        inv_n = pow(n, mod - 2, mod)
        return [(x * inv_n) % mod for x in raw]
    prod = [a * b for a, b in zip(hu, hv)]
    raw = wht_fn(prod, mod=None)
    return [x / n for x in raw]


def doubling_cost_comparison(r: int, C_sussman: float = 1.0) -> Tuple[float, float, float]:
    """
    Compare log2 operation counts for one Appendix F Eq. (F.2) doubling step at rank r (N = 2^r):
      - Kiltz naive:            4^r
      - Butterfly FWHT:         3 * r * 2^r + 2^r
      - Sussman sub-log WHT:    3 * C * 2^r * r^z + 2^r   (z = 1 - 17887045 / 10^10)
    Returns (log2_naive, log2_butterfly, log2_sussman).
    """
    log2_naive = 2.0 * r
    log2_bf = r + math.log2(3.0 * r + 1.0)
    log2_suss = r + math.log2(3.0 * C_sussman * (r ** SUSSMAN_WHT_Z) + 1.0)
    return log2_naive, log2_bf, log2_suss
