# -*- coding: utf-8 -*-
# Copyright (c) 2026 Matthew Schuster (research@MatthewSchuster.com)
# SPDX-License-Identifier: MIT
# solve_affine.py
from gmpy2 import mpz

def glide_c(z):
    """Return (G(z), j, k, c) for z in Z^+ under the unaccelerated Collatz map."""
    n = mpz(z)
    if n < 1: raise ValueError("z must be a positive integer (z >= 1)")
    if n == 1: return 0, 0, 0, mpz(0)
    start = n
    g = j = k = 0
    c = mpz(0)
    while n >= start:
        if n & 1:
            n = 3 * n + 1
            c = 3 * c + (mpz(1) << k)
            j += 1
        else:
            n >>= 1
            k += 1
        g += 1
    return g, j, k, c

def solve_j(j):
    """Enumerate W_j and exact parameters (w, b, c, d, f, r) for level j."""
    if j == 0: return [(mpz(2), mpz(0), mpz(0), mpz(0), mpz(1), mpz(0))]
    if j == 1: return [(mpz(1), mpz(-1), mpz(1), mpz(-1), mpz(4), mpz(0))]
    p3 = mpz(3) ** j
    k = p3.bit_length()
    m = mpz(1) << k
    L = j + k
    rows = []
    w = mpz(3)
    while w < m:
        g, jj, kk, c = glide_c(w)
        if g == L and jj == j and kk == k:
            b = m - w
            d, rem = divmod(p3 * b - c, m)
            assert rem == 0
            f = p3 - d
            r = b - d
            rows.append((w, b, c, d, f, r))
        w += 4
    return rows

if __name__ == "__main__":
    for j in range(6):
        print(f"=== j = {j} ===")
        for row in solve_j(j):
            print("  w=%s, b=%s, c=%s, d=%s, f=%s, r=%s" % row)
