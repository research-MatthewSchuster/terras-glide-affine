# -*- coding: utf-8 -*-
# Copyright (c) 2026 Matthew Schuster (research@MatthewSchuster.com)
# SPDX-License-Identifier: MIT
# attractor_fibers.py

def attractor(n, m):
    """Return A(n, m) = (4^m * (3n - 1) - 2) // 6 for n >= 1, m >= 1."""
    return ((4 ** m) * (3 * n - 1) - 2) // 6

def collatz_steps_to_one(z):
    """Return exact unaccelerated Collatz step count from z to 1."""
    steps = 0
    while z != 1:
        z = (z // 2) if (z % 2 == 0) else (3 * z + 1)
        steps += 1
    return steps
