# Reciprocal Fourier Extremal Constant at $A = 4$ (`C_97a >= 10^10 / 11750175505`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization establishing the unconditional Carneiro–Milinovich–Soundararajan dual Fourier uncertainty inequality

$$G(0) - 4 \int_{|t| > 1} \max(\operatorname{Re} \widehat{G}(t), 0)\,dt \le \frac{11750175505}{10^{10}} \int_{\mathbb{R}} |G(x)|\,dx$$

for every even, continuous, integrable $G : \mathbb{R} \to \mathbb{R}$ with integrable positive Fourier tail on $\{|t| > 1\}$. Passing to the supremum over admissible $G$ and taking the reciprocal implies

$$C_{97a} = \frac{1}{\mathcal{C}^+(4)} \ge \frac{10^{10}}{11750175505} > 0.851051117980$$

(`teorth/optimizationproblems` constant `97a`) using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Repository Layout

- `lower-bound-lean/` — Complete Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `C97a/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).
- `SHA256SUMS.txt` — Pure-LF SHA-256 manifest of every file in this repository.

## Building

```bash
cd lower-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
