# Manin's Conjecture 7.2 in Lean 4

This repository contains a Lean 4 proof of Conjecture 7.2 of

> F. Manin, *Rational homotopy type and computability*, Found. Comput. Math. 23 (2023), no. 5,
> 1817–1849, doi:10.1007/s10208-022-09582-8, arXiv:2007.10632.

**Theorem.** Let `B : ℤ^m × ℤ^n → ℤ^p` be a nonzero `ℤ`-bilinear map. Then the problem `Q-BLIN(B)`
is undecidable: no algorithm decides whether a finite system of equations

```
∑_{i,j} a_ij · B(u_i, v_j) = c_q        (a_ij ∈ ℤ, c_q ∈ ℤ^p)
```

has a solution in vectors `u_i ∈ ℤ^m`, `v_j ∈ ℤ^n`.

```lean
theorem ManinKP.Manin72Unconditional.manin72 :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B)
```

The theorem depends on the axioms `propext`, `Quot.sound` and `Classical.choice` only.

## Layout

| Path | Content |
| --- | --- |
| `Challenge.lean` | The statement, with the definitions it needs. Imports Mathlib only. The proof is `sorry`. |
| `Solution.lean` | The same statement, proved. |
| `comparator.json` | Comparator configuration relating the two. |
| `Mathproof/` | The proof (302 modules). |
| `PaperLib/` | Vendored third-party modules (27 modules), see below. |
| `formalization.yaml` | Metadata: sources, classification, how the proof was produced. |

Every Lean file uses the Lean module system and has at most 10,000 lines.

## Outline of the proof

1. **Reduction to Hilbert's tenth problem over a ring of integers** (`Mathproof/ManinBilinear*.lean`,
   `Mathproof/ManinKP*.lean`). A nonzero `B` is normalized by lattice and adjoint arguments, and
   `Q-BLIN(B)` is shown to interpret polynomial systems over the ring of integers `O_K` of a number
   field `K` attached to `B`.
2. **Undecidability over `ℤ`** (`Mathproof/ManinKPFreerPort/`). The
   Davis–Putnam–Robinson–Matiyasevich theorem, adapted from Cameron Freer's Hilbert10.
3. **`ℤ` is Diophantine in `O_K`** (`Mathproof/Manin72Full/TotallyReal*.lean`, `Poonen*.lean`,
   `Approx*.lean`, `Glue*.lean`). Totally real fields by the Pell-equation method of Denef and
   Denef–Lipshitz, using Siegel's four-squares theorem (proved from Hasse–Minkowski); the general
   case by Poonen's elliptic-curve criterion, which needs an elliptic curve whose positive rank does
   not grow in a quadratic extension. The Mordell–Weil theorem is in `GlueStoll*.lean`.
4. **Rank stability** (`Mathproof/Manin72Full/Zywina*.lean`, `KPTwist*.lean`, `Discharge*.lean`).
   Following Zywina, *Rank one elliptic curves and rank stability* (arXiv:2505.16960): 2-isogeny
   Selmer groups of quadratic twists, local duality, reciprocity, and a twisting parameter built
   from prime elements in three-term arithmetic progression.
5. **Prime elements in arithmetic progression** (`Mathproof/Manin72Full/Kai/`,
   `DischargePrimeAP3*.lean`). The case needed of Kai, *Linear patterns of prime elements in number
   fields* (arXiv:2306.16983), by the circle method. The major arcs use a prime number theorem for
   Hecke Grössencharacters with a Siegel–Walfisz error term, built on `PaperLib` and TauCeti.

## Building

```
lake exe cache get   # optional: Mathlib build cache
lake build
```

Toolchain: `leanprover/lean4:v4.36.0` (the toolchain of the pinned Mathlib). Dependencies, pinned in
`lake-manifest.json`:

- Mathlib, <https://github.com/leanprover-community/mathlib4>, commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- TauCeti, <https://github.com/TauCetiProject/TauCeti>, commit
  `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`;
- Mathlib's own dependencies at the commits of Mathlib's manifest.

To check the axioms: `#print axioms ManinKP.Manin72Unconditional.manin72` in a file importing
`Solution`.

## Licence and attribution

This repository is released under the Apache License 2.0; see `LICENSE`.

It contains source adapted from the following projects, all under the Apache License 2.0. The
original copyright notices are retained in the files.

- **PaperLib** (`PaperLib/`): 27 modules from <https://github.com/google-deepmind/formal-papers>,
  revision `73c76b4`, Copyright (c) 2026 The PaperLib contributors. The files were changed in
  proofs only, to build with Lean v4.36.0 and the pinned Mathlib and TauCeti.
- **Hilbert10** (`Mathproof/ManinKPFreerPort.lean`, `Mathproof/ManinKPFreerPort/Part1.lean` to
  `Part3.lean`, and the adapters `Mathproof/ManinKPDPRM.lean`, `ManinKPFreerGateAdapter.lean`):
  adapted from Cameron Freer, Hilbert10 v2.3.0, <https://github.com/cameronfreer/hilbert10>, revision
  `082fc231a330aa44958d7f6ecf384c8971263d84`, Copyright (c) 2026 Cameron Freer. The dependency
  closure of the DPRM theorem was combined into one source and then split into three modules.
- **Ripple** (`Mathproof/ManinBilinearIntComputable.lean`): integer encodings adapted from
  `Ripple.BoundedUniversality.BGP.IntComputable`, <https://github.com/zinan-huang/Ripple>, revision
  `e9ce148d3975f9e75bb9724e01ec763ad9b368a9`.
- `Mathproof/Manin72Full/GlueStollVariableChange.lean` carries the notice "Copyright (c) 2026 Kevin
  Buzzard. Authors: Michael Stoll, Claude".

The proof uses, through the Lake dependencies, Mathlib and TauCeti (both Apache-2.0).
