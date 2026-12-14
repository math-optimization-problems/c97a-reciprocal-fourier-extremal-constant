# Reciprocal Fourier Extremal Constant at $A = 4$ (`C_97a >= 10^10 / 11750175505`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving the following dual integral inequality for the Carneiro–Milinovich–Soundararajan extremal Fourier problem at $A = 4$ (`teorth/optimizationproblems` constant `97a`):

$$G(0) - 4 \int_{|t| > 1} \max(\operatorname{Re} \widehat{G}(t), 0)\,dt \le \frac{11750175505}{10^{10}} \int_{\mathbb{R}} |G(x)|\,dx$$

for every even, continuous, integrable $G : \mathbb{R} \to \mathbb{R}$ with integrable positive Fourier tail on $\{|t| > 1\}$.

- **Corollary**: the supremum and reciprocal steps yielding $\mathcal{C}^+(4) \le 11750175505 / 10^{10}$ and $C_{97a} = 1 / \mathcal{C}^+(4) \ge 10^{10} / 11750175505 > 0.851051117980$ are informal corollaries of the Lean theorem.
- **Verification**: `lower-bound-lean/Solution.lean` proves `ErdosC97a.cms_c97a_dual_bound` without importing `Challenge.lean`, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `native_decide`. `Challenge.lean` contains an intentional `sorry` placeholder for Comparator checking.

## Repository Layout

- `lower-bound-lean/` — Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `C97a/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).
- `SHA256SUMS.txt` — SHA-256 checksums of all tracked files except the manifest itself.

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
