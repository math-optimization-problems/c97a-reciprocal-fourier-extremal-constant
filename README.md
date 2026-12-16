# Reciprocal Fourier Extremal Constant at $A = 4$ (`C_97a >= 10^10 / 11750175505`)

We prove the following dual integral inequality in Lean 4.36.0 (`Mathlib v4.36.0`) for the Carneiro–Milinovich–Soundararajan extremal Fourier problem at $A = 4$ ([`teorth/optimizationproblems` constant `97a`](https://teorth.github.io/optimizationproblems/constants/97a.html)):

$$G(0) - 4 \int_{|t| > 1} \max(\operatorname{Re} \widehat{G}(t), 0)\,dt \le \frac{11750175505}{10^{10}} \int_{\mathbb{R}} |G(x)|\,dx$$

for every even, continuous, integrable $G : \mathbb{R} \to \mathbb{R}$ with integrable positive Fourier tail on $\{|t| > 1\}$.

- **Informal corollary**: The reciprocal bound $\mathcal{C}^+(4) \le 11750175505 / 10^{10}$ and $C_{97a} = 1 / \mathcal{C}^+(4) \ge 10^{10} / 11750175505 > 0.851051117980$ follows informally by taking the supremum and then the reciprocal; Lean formally proves the integral inequality above.
- **Status on `constants/97a.md`**: This improves on the unstarred baseline `[BR2026]` (`> 0.8443806467`) and on `[Abd2026b]` (`≈ 0.8510511166336*`). It is not the sharpest lower bound listed: the subsequent unrefereed starred candidate `[NW2026-97a]` (D. Wright, 15 December 2026) gives `10^13 / 11750175504191 ≈ 0.85105111803932*` by refining this dual witness.
- **Verification**: `lower-bound-lean/Solution.lean` proves `ErdosC97a.cms_c97a_dual_bound` without importing `Challenge.lean`, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry` or `native_decide`. `Challenge.lean` contains an intentional `sorry` placeholder for Comparator checking. (`ErdosC97a` is a historical namespace identifier kept for compatibility; the problem is unrelated to Erdős.)

## Repository Layout

- `lower-bound-lean/` — Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `C97a/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).
- `SHA256SUMS.txt` — SHA-256 digests of all tracked files in the repository, excluding `SHA256SUMS.txt` itself.

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
