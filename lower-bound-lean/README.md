# Reciprocal Fourier Extremal Constant at $A = 4$ (`C_97a`)

For every even, continuous, integrable function $G : \mathbb{R} \to \mathbb{R}$ whose positive Fourier tail is integrable on $\{t : |t| > 1\}$, we prove in Lean 4.36.0 (`Mathlib v4.36.0`):

$$
G(0) - 4 \int_{|t| > 1} \max(\operatorname{Re} \widehat{G}(t), 0)\,dt \le \frac{11750175505}{10^{10}} \int_{\mathbb{R}} |G(x)|\,dx.
$$

Taking the supremum over admissible $G$ and then the reciprocal yields the informal corollary $\mathcal{C}^+(4) \le 11750175505 / 10^{10} = 1.1750175505$ and

$$
C_{97a} = \frac{1}{\mathcal{C}^+(4)} \ge \frac{10^{10}}{11750175505} = 0.8510511179807\ldots > 0.851051117980.
$$

- **Comparison with prior bounds** on [`teorth/optimizationproblems` `constants/97a.md`](https://github.com/teorth/optimizationproblems/blob/main/constants/97a.md) (`*` indicates an unrefereed candidate entry):
  - `[BR2026]` (Blanquer Robles 2026, [doi:10.5281/zenodo.24429650](https://doi.org/10.5281/zenodo.24429650)): $C_{97a} \ge 1/1.18430 > 0.8443806467$.
  - `[Abd2026b]` (Abdulla 2026, [dual-tail](https://github.com/SlatPat/c97-dual-certificate/tree/d28b21cd4168ac0b93635d06c8d1ac813217e110/dual-tail)): candidate lower bound $25000000000 / 29375438809 \approx 0.8510511166336^*$.
  - `[NW2026-97a]` (D. Wright / NIGHTFALL, 15 December 2026, [refined dual witness](https://github.com/d3lefts/d3lefts/tree/40bbd7bd5af0a665dfadb5185a05844102b3481b/research/reciprocal-fourier/2026-12-15)): tighter subsequent candidate lower bound $10^{13} / 11750175504191 \approx 0.85105111803932^*$, obtained by refining the dual witness of this formalization (`[Du2026-97a]`).
  - `[Abd2026c]` (Abdulla 2026, [primal](https://github.com/SlatPat/c97-dual-certificate/tree/d28b21cd4168ac0b93635d06c8d1ac813217e110/primal)): candidate upper bound $< 0.85105111965443898551934756^*$.
  - Absolute gains: $\approx +0.00667$ over `[BR2026]` and $\approx +1.347 \times 10^{-9}$ over `[Abd2026b]`.
- **Certificate provenance**: the first 12 of the 14 sine-tail jump locations `y_k` in `C97a/CertData.lean` are reused numerical coordinates from Abdulla's dual-tail certificate `[Abd2026b]` (commit `d28b21cd`, rounded to 12 decimal places), extended here with 2 additional jump locations and newly re-optimized amplitudes, splice $|t| = 24$, and newly generated Lean-checkable spline and interval data. (No source code is copied from `SlatPat/c97-dual-certificate`; note that commit `d28b21cd` contains no root `LICENSE` file.)

## Main Result

The target theorem `ErdosC97a.cms_c97a_dual_bound` is specified in `Challenge.lean` (retaining an intentional `sorry` placeholder for Comparator checking) directly over Mathlib's `FourierTransform` and Lebesgue measure on $\mathbb{R}$. It is proved in `Solution.lean` without importing `Challenge.lean`, using only standard Lean 4 axioms (`propext`, `Quot.sound`, `Classical.choice`) and no `sorry` or `native_decide`.

Note: `ErdosC97a` is a historical namespace identifier preserved for compatibility with published commits (the constant is due to Carneiro, Milinovich, and Soundararajan, unrelated to Erdős). Comments in `Challenge.lean` abbreviate the informal reciprocal corollary; the formalized Lean theorem is strictly the integral inequality above (`B_bound = 11750175505 / 10^10`).

## Proof Architecture

1. **Definitions & Dual Reduction (`Defs.lean`, `DualLemma.lean`, `FourierForm.lean`)**: constructs a dual witness spliced at $|t| = 24$ via `psiTotal = psiEff + psiTail` (a 1,532-segment / 1,533-knot piecewise-linear hat spline on $|t| < 24$ plus 14 sine-tail terms), satisfying `psiTotal = 1` on $(-1, 1)$ and `-3 <= psiTotal <= 1` everywhere, reducing `cms_c97a_dual_bound` to an almost-everywhere bound `|hTotal(x)| <= 11750175505 / 10^10` on the inverse transform. The evenness hypothesis `_hEven` is unused by the proof, so the stated inequality also holds for general real-valued functions satisfying the remaining hypotheses.
2. **Sine-Integral & Pi Enclosures (`MachinPi.lean`, `SiTaylor.lean`, `SiMarch*.lean`, `NgSiTables.lean`)**: Machin $\pi$ bounds, Taylor series, and marching tables for $\operatorname{Si}(x)$ and cosine/sine tail kernels.
3. **Piecewise-Linear Dual & Analytic Tail (`PiecewiseDual.lean`, `TailBoundA.lean`, `CellCore.lean`)**: exact Fourier transforms of piecewise-linear hat splines and explicit decay bounds on the sine tail for $|x| \ge 64$.
4. **Dyadic FFT & Physical-Space Interval Certificates**:
   - *Fixed-point scales*: integer fixed-point arithmetic over arbitrary-precision `Int` with 48 fractional bits (`DyadicFFT`) and 108 fractional bits (`MachinPi`).
   - *Interval coverage*: on $[0, 10]$ (`CertLo`, 320 cells across 80 four-cell blocks), `|hTotal(x)| <= 11750175505 / 10^10` is certified pointwise **away from the 14 jump locations** `y_1, ..., y_14`; on $[10, 64]$ (`CertHi`, 1,728 cells across 216 eight-cell blocks) and $|x| \ge 64$ (`TailBoundA`), the bound holds everywhere. Together with even symmetry, excluding the finite set $\{\pm y_1, \dots, \pm y_{14}\}$ gives the required almost-everywhere bound on $\mathbb{R}$.
   - *Modules*: `DyadicFFT.lean`, `StripeFFT.lean`, `StripeFast.lean`, `StripeTables.lean`, `StripesLo*.lean`, `StripesHi*.lean`, `CertData.lean`, `CertLoTables.lean`, `CertLoCore.lean`, `CertLo*.lean`, `CertHi*.lean`.
5. **Interface & Audit (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`)**: decoupled Comparator interface, proof assembly, and `#print axioms` check.

## From the Inequality to the Reciprocal Bound

The problem definition on `constants/97a.md` restricts to nonzero even continuous integrable functions $G : \mathbb{R} \to \mathbb{R}$. For any such $G$, $\int_{\mathbb{R}} |G(x)|\,dx > 0$. The Lean theorem applies whenever the positive Fourier tail is integrable on $\{|t| > 1\}$; if that tail integral is infinite, the extended-real objective is $-\infty$ and cannot increase $\mathcal{C}^+(4)$. Moreover, under Mathlib's Fourier convention $\widehat{G}(t) = \int_{\mathbb{R}} G(y) e^{-2\pi i y t}\,dy$, the normalized squared sinc function $G_0(x) = (\sin(\pi x)/(\pi x))^2$ (with $G_0(0) = 1$) satisfies $\widehat{G_0}(t) = \max(1 - |t|, 0)$ (supported on $[-1, 1]$) and $\|G_0\|_1 = 1$, giving $\mathcal{C}^+(4) \ge 1 > 0$. Dividing by $\|G\|_1$, taking the supremum over admissible $G$, and taking the reciprocal gives $C_{97a} = 1 / \mathcal{C}^+(4) \ge 10^{10} / 11750175505 > 0.851051117980$. These supremum and reciprocal steps are informal corollaries rather than part of the Lean theorem statement.

## Scope & Limitations

- No matching primal upper bound is proved.
- This formalization is not independently peer-reviewed.

## Building and Checking

```bash
lake exe cache get
lake build
```

`lake build` builds `Challenge`, `Solution`, and `AxiomAudit`. Comparator checking is configured in `comparator.json`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
