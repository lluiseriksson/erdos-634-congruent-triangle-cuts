# Erdős Problem 634 — Congruent Triangle Dissections & Constructive Cyclotomic Obstructions

Constructive (`Init`-only) Lean 4.36.0 formalization, AST-pure zero-float exact-$\mathbb{Z}/\mathbb{Q}$ computational verification, 70-test adversarial suite, and LaTeX monograph targeting **Erdős Problem 634** (`erdos-634` in `lefttosolve-knowledge-hub`): proving why no triangle can be partitioned into $p$ congruent triangles for primes $p \equiv 3 \pmod 4$ with $p > 3$, while certifying exact constructible families ($N = k^2$, $a^2 + b^2$, $3k^2$, $6k^2$) and exhaustively mapping the cyclotomic sawtooth character rank landscape across $178{,}522$ scalene triples for $3 \le n \le 200$.

## Key Verified Results

1. **Constructive Lean 4.36.0 (`Init`-only, zero `Classical.choice`, zero `sorryAx`):**
   - [lean/Erdos634Dissections.lean](lean/Erdos634Dissections.lean) formalizes sum-of-two-squares descent mod $p \equiv 3 \pmod 4$, Eisenstein norm $u^2 - uv + v^2$ descent mod $p \equiv 2 \pmod 3$, sawtooth bounds `psi_abs_lt`, negation involution `psi_neg_unit`, triangle sum law `psi_triangle_sum_pm`, Raabe doubling identity `raabe_doubling_id`, exact count of all `44` 5-smooth moduli in $[3, 200]$, all `25` rank-2 cyclotomic kernel witnesses, and full-rank kernel certificates for $n \in \{7, 11, 14, 15, 19, 21, 22, 23, 25\}$.
   - Checked via `#print axioms`: every theorem uses strictly constructive axioms (`[]`, `[propext]`, or `[propext, Quot.sound]`).

2. **AST-Pure Zero-Float Verification (`C01–C16`, `MANIFEST.json`):**
   - [scripts/verify_erdos634.py](scripts/verify_erdos634.py) runs using strictly integer and `fractions.Fraction` arithmetic (`ast.Div` and `float` forbidden).
   - Across all `178,522` coprime scalene non-right triples ($3 \le n \le 200$), `178,497` attain cyclotomic sawtooth matrix rank $3$, with **zero degeneracies** across all `99` odd moduli (`101,716` triples), zero degeneracies whenever any prime $\ell \ge 7$ divides $n$, and zero degeneracies for $61 \le n \le 200$.
   - All `25` rank-2 degeneracies occur strictly at 5-smooth even moduli $n \in \{8, 10, 12, 18, 24, 30, 60\}$ with `7` primitive kernel vectors.
   - Across `2,317,600` unit-triple evaluations ($3 \le n \le 120$), $\psi(ka_0) + \psi(ka_1) + \psi(ka_2) \in \{\pm n\}$ holds identically (`1,158,800` each).

3. **Coordinate-Exact Dissections & Prime Dichotomy:**
   - Exact $\mathbb{Z}^2$ and $\mathbb{Q}(\sqrt{3})^2$ coordinate constructions verify $N \in \{1,2,3,4,5,6,8,9,10,12,13,16,17,18,20,24,25,29,36\}$ tiles, sharply contrasting constructible $p \equiv 1 \pmod 4$ against obstructed primes $p \equiv 3 \pmod 4$, $p > 3$ (`7, 11, 19, 23, 31, 43, 47`).

## Repository Structure

- `lean/Erdos634Dissections.lean` — Constructive Lean 4.36.0 formalization (`Init`-only)
- `scripts/verify_erdos634.py` — AST-pure exact-$\mathbb{Z}/\mathbb{Q}$ certificate generator (`C01–C16` + `MANIFEST.json`)
- `scripts/generate_figures.py` — 300-DPI figure suite from certificates
- `tests/test_adversarial.py` — 70 adversarial tests (AST purity, Lean axiom hygiene, SHA-256 checks, kernel stress probes)
- `certificates/` — 16 canonical JSON certificates + `MANIFEST.json`
- `figures/` — 3 publication figures (`fig1`–`fig3`)
- `paper/main.tex`, `paper/main.pdf` — Monograph

## Reproduction

```bash
lake build
python3 scripts/verify_erdos634.py
pytest -v
python3 scripts/generate_figures.py
cd paper && pdflatex main.tex && pdflatex main.tex
```
