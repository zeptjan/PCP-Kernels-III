# Kernels by ordinary and dynamic H-paths

**Paper III · zeptjan · 23 December 2026 · Preprint**

[Read the paper](paper/Paper-III.pdf) · [Formal proof map](docs/PROOFS.md) · [Prior work and search limits](docs/LITERATURE.md) · [Theorem index](verification/theorems.tsv)

A 13-vertex oriented graph answers [Problem 17](https://doi.org/10.7151/dmgt.2459) negatively. Replacing three red arcs with blue and green pairs gives a negative answer to the [second dynamic-path question on page 51](https://doi.org/10.1016/j.dam.2019.04.020). Benítez-Bobadilla, Galeana-Sánchez and Hernández-Cruz established the link between these questions and the conditional classifications.

The key calculation is on page 2. A forced sink rules out nine vertices. Among the three remaining candidates, legal paths give exactly a directed triangle. Those paths still use the excluded vertices.

| Rule | Patterns guaranteeing a kernel in every finite loopless coloured multidigraph |
|---|---|
| Ordinary paths | Preorders with at most two classes of mutually related colours |
| Dynamic paths | Complete reflexive relations |

For the dynamic construction, deleting arbitrary coloured arcs leaves a graph whose **every further subgraph** has a kernel exactly when the surviving exits between fully intact blocks contain no directed odd cycle. Theorem 9 gives the associated minimum repair cost. This family-specific guarantee differs from existence in just the present host.

## Reproduce

Run from this directory with Python 3.10 or later and Lean 4.26.0 on PATH. The included toolchain file pins Lean for elan. Lean uses its bundled standard library. The Python scripts need no third-party packages. Keep Python assertions enabled.

    python3 verify.py

On Windows use the Python launcher with a suitable version, for example `py -3 verify.py`. All compilation happens in a fresh temporary directory. To save new logs and include the optional C++17 sweep over every arc subset, install g++ or set CXX to a compatible compiler and run

    python3 verify.py --sweep --out fresh-logs

The output directory must be new. Use `--finite-only` to skip Lean, or `--lean-only` to skip Python graph experiments. The default run checks 171 distinct named theorems and two anonymous examples. The axiom audit allows only propext, Classical.choice and Quot.sound. [Full declarations](verification/declarations.txt) and [build output](verification/build.txt) are included.

| Input | Vertices | Arcs | Legal vertex sequences | Ordered pairs | Kernels |
|---|---:|---:|---:|---:|---:|
| [A, ordinary F₁](data/A.csv) | 13 | 21 | 84 | 81 | 0 |
| [B, dynamic H₃](data/B.csv) | 13 | 24 | 84 | 81 | 0 |

For a hand check start with Figures 1 and 2. For the formal definitions see [Model.lean](lean/Model.lean) and [Dynamic.lean](lean/Dynamic.lean). For the theorem covering damaged graphs see [Core.lean](lean/Core.lean) and for the repair equivalence see [Repair.lean](lean/Repair.lean).

## Manuscript and provenance

The [LaTeX source](paper/Paper-III.tex) uses TikZ. Run `pdflatex Paper-III.tex` twice from the paper directory, keeping fork.tex alongside it. [SHA256SUMS](SHA256SUMS) covers all other release files.

zeptjan chose the research questions and proposed the two-direction strategy. ChatGPT developed constructions, mathematical arguments, formal proofs, programs and exposition. Separate AI review passes tested the results. The article records which conclusions use written arguments. This preprint awaits independent human review. The search record makes no priority claim.

Earlier work in this series includes [Paper I](https://github.com/zeptjan/PCP-Kernels) and [Paper II](https://github.com/zeptjan/PCP-Kernels-II-Transformations).

[Questions for independent reviewers](docs/REVIEW.md) focus on the translation of the two path rules, the new constructions and the scope of the deletion criterion.

## Licences

Copyright © 2026 zeptjan. The original manuscript, figures and LaTeX sources in [paper/](paper/) are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CC-BY-4.0). Credit zeptjan, link to the [licence](https://creativecommons.org/licenses/by/4.0/) and indicate any changes. The original Lean, Python and C++ code is covered by the [MIT licence](LICENSE-MIT). Third-party material retains its own terms.
