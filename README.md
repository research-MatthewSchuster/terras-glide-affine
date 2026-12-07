# The Infinite Affine Equations of the Terras Theorem: Attractor Fibers and Escape Obstructions in the Collatz Map

**Author:** Matthew Schuster ([research@MatthewSchuster.com](mailto:research@MatthewSchuster.com))  
**Date:** December 6, 2026  
**MSC 2020:** 11B83, 11A07, 11Y55  

## Overview

This repository contains the manuscript\(, \LaTeX{}\) source, arbitrary-precision Python verification scripts, and zero-dependency **Lean 4** machine-checked proofs for *"The Infinite Affine Equations of the Terras Theorem: Attractor Fibers and Escape Obstructions in the Collatz Map."*

### Key Contributions
* **Affine Glide Partition:** Partitions \(\mathbb{Z}^+\) with finite stopping time (glide) into mutually disjoint arithmetic progressions \(\mathcal{P}_{j,w} = \{2^{k(j)}x - b : x \in \mathbb{Z}^+\}\) indexed by odd-step count j ≥ 0 and minimal roots \(w \in \mathcal{W}_j\) ([OEIS A177789](https://oeis.org)), reducing \(C^{L(j)}(z(x)) = 3^j x - d\) with exact glide \(G(z(x)) = L(j) \in \mathrm{A122437}\).
* **Modulo \(2^k\) Congruence Sieve & Boundary Invariants:** Eliminates 75% of \(\mathbb{Z}^+\) at \(j \in \{0, 1\}\), establishes the universal boundary parity pattern `1010...00` for j ≥ 2, and proves level-by-level exhaustion \(\sum_{j=0}^{\infty} M_j / 2^{k(j)} = 1\) (\(M_j = \mathrm{A100982}(j)\)).
* **Odd-Integer Attractor Fiber Partition:** Partitions \(\mathbb{Z}_{\mathrm{odd}}^+\) into mutually disjoint fibers \(\mathcal{F}_n = \{A(n, m) : m \in \mathbb{Z}^+\}\) (\(n \not\equiv 3 \pmod 4\)) governed by a +2 per-column step law.
* **Escape Obstructions:** Characterizes divergent trajectory requirements on the zero-density residual complement \(\mathcal{E}\) and proves the impossibility of strictly monotone divergence.
* **Machine-Checked Formalization:** Verifies the core affine glide reduction, strict stopping-time drop, and odd-integer attractor fiber identities without external dependencies in Lean 4.

## Repository Structure

```text
terras-glide-affine/
├── README.md
├── CITATION.cff
├── LICENSE
├── paper/
│   ├── terras-glide-affine.pdf    # Compiled manuscript
│   └── terras-glide-affine.tex    # LaTeX source
├── lean/
│   ├── lakefile.toml              # Lake build configuration and Mathlib dependency
│   ├── lake-manifest.json         # Pinned dependency revisions for reproducible builds
│   ├── lean-toolchain             # Pinned Lean 4 compiler version (v4.37.0-rc1)
│   ├── CollatzAffine.lean         # Lean 4 proofs for Theorem 3.1 (affine glide drop)
│   └── CollatzAttractors.lean     # Lean 4 proofs for Theorem 6.2 (attractor fibers)
└── scripts/
    ├── solve_affine.py            # Exact gmpy2 enumeration of W_j and (b, c, d, f, r)
    └── attractor_fibers.py        # Verification of A(n, m) attractor fibers
```

## License

This repository is dual-licensed:
* **Manuscript & Documentation (`paper/`, `README.md`):** Licensed under [CC-BY-4.0](https://creativecommons.org).
* **Code & Formal Proofs (`lean/`, `scripts/`):** Licensed under the [MIT License](https://opensource.org).

