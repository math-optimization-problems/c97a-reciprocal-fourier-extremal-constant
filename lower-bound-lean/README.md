# Reciprocal Fourier Extremal Constant at $A = 4$ (`C_97a`)

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving the following dual integral inequality for the Carneiro–Milinovich–Soundararajan extremal Fourier problem at $A = 4$:

$$
G(0) - 4 \int_{|t| > 1} \max(\operatorname{Re} \widehat{G}(t), 0)\,dt \le \frac{11750175505}{10^{10}} \int_{\mathbb{R}} |G(x)|\,dx
$$

for every even, continuous, integrable function $G : \mathbb{R} \to \mathbb{R}$ whose positive Fourier tail is integrable on $\{t : |t| > 1\}$.

Passing to the supremum over admissible $G$ and taking the reciprocal gives the informal corollary $\mathcal{C}^+(4) \le 11750175505 / 10^{10} = 1.1750175505$ and

$$
C_{97a} = \frac{1}{\mathcal{C}^+(4)} \ge \frac{10^{10}}{11750175505} = 0.8510511179807\ldots > 0.851051117980.
$$

- **Comparison with prior bounds** on [`teorth/optimizationproblems` `constants/97a.md`](https://github.com/teorth/optimizationproblems/blob/main/constants/97a.md) (an asterisk `*` indicates limited independent verification under the table's conventions; this formalization is likewise unreviewed):
  - `[BR2026]` (Blanquer Robles 2026, [doi:10.5281/zenodo.24429650](https://doi.org/10.5281/zenodo.24429650)): $C_{97a} \ge 1/1.18430 > 0.8443806467$.
  - `[Abd2026b]` (Abdulla 2026, [dual-tail](https://github.com/SlatPat/c97-dual-certificate/tree/d28b21cd4168ac0b93635d06c8d1ac813217e110/dual-tail)): candidate lower bound $25000000000 / 29375438809 \approx 0.8510511166336^*$.
  - `[NW2026-97a]` (Devin Wright / NIGHTFALL, 15 December 2026, [refined dual witness](https://github.com/d3lefts/d3lefts/tree/40bbd7bd5af0a665dfadb5185a05844102b3481b/research/reciprocal-fourier/2026-12-15)): tighter subsequent candidate lower bound $10^{13} / 11750175504191 \approx 0.85105111803932^*$, obtained by refining the dual witness of this formalization (`[Du2026-97a]`).
  - `[Abd2026c]` (Abdulla 2026, [primal](https://github.com/SlatPat/c97-dual-certificate/tree/d28b21cd4168ac0b93635d06c8d1ac813217e110/primal)): candidate upper bound $< 0.85105111965443898551934756^*$.
  - This lower bound improves on the unstarred baseline `[BR2026]` by $\approx 0.00667$ and on `[Abd2026b]` by $\approx 1.347 \times 10^{-9}$ (reducing the gap from `[Abd2026b]` to `[Abd2026c]` by $\approx 44.6\%$); it is slightly below the subsequent starred candidate `[NW2026-97a]` ($0.85105111803932^*$).
- **Certificate provenance**: the first 12 of the 14 sine-tail jump locations in `C97a/CertData.lean` match Abdulla's dual-tail certificate `[Abd2026b]` rounded to 12 decimal places, extended here with 2 additional jump locations, re-optimized amplitudes, splice $|t| = 24$, and newly generated Lean-checkable spline and interval data.

## Main Result

The target theorem `ErdosC97a.cms_c97a_dual_bound` is specified in `Challenge.lean` (which retains an intentional `sorry` placeholder for Comparator checking) directly over Mathlib's `FourierTransform` and Lebesgue measure on $\mathbb{R}$. It is proved in `Solution.lean` without importing `Challenge.lean`, using only standard Lean 4 axioms (`propext`, `Quot.sound`, `Classical.choice`) and no `native_decide`. The directory includes a Comparator configuration (`comparator.json`) and an axiom-reporting module (`AxiomAudit.lean`).

## Proof Architecture

Selected modules in `C97a/` and top-level files are listed below:

1. **Definitions & Dual Reduction (`Defs.lean`, `DualLemma.lean`, `FourierForm.lean`)**: constructs a dual witness spliced at $|t| = 24$ via `psiTotal = psiEff + psiTail` (combining a 1,532-segment / 1,533-knot piecewise-linear hat spline on $|t| < 24$ with 14 sine-tail terms), satisfying `psiTotal = 1` on $(-1, 1)$ and `-3 <= psiTotal <= 1` everywhere, reducing `cms_c97a_dual_bound` to an almost-everywhere bound `|hTotal(x)| <= 11750175505 / 10^10` on the inverse transform. Note that the evenness hypothesis `_hEven` is unused by the proof, so the inequality holds without evenness.
2. **Sine-Integral & Pi Enclosures (`MachinPi.lean`, `SiTaylor.lean`, `SiMarch*.lean`, `NgSiTables.lean`)**: Machin $\pi$ bounds, Taylor series, and marching tables for $\operatorname{Si}(x)$ and cosine/sine tail kernels.
3. **Piecewise-Linear Dual & Analytic Tail (`PiecewiseDual.lean`, `TailBoundA.lean`, `CellCore.lean`)**: exact Fourier transforms of piecewise-linear hat splines and explicit decay bounds on the sine tail for $|x| \ge 64$.
4. **Dyadic FFT & Physical-Space Interval Certificates (`DyadicFFT.lean`, `StripeFFT.lean`, `StripeFast.lean`, `StripeTables.lean`, `StripesLo*.lean`, `StripesHi*.lean`, `CertData.lean`, `CertLoTables.lean`, `CertLoCore.lean`, `CertLo*.lean`, `CertHi*.lean`)**: integer fixed-point scaling with 48 and 108 fractional bits (over arbitrary-precision `Int`) and dyadic FFT stripe evaluations certifying `|hTotal(x)| <= 11750175505 / 10^10` across physical-space $x$-intervals (`CertLo` on $x \in [0, 10]$, 320 cells; `CertHi` on $x \in [10, 64]$, 1,728 cells; `TailBoundA` on $|x| \ge 64$).
5. **Interface & Audit (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`)**: decoupled Comparator challenge interface, proof assembly, and `#print axioms` check.

## From the Inequality to the Reciprocal Bound

The problem definition on `constants/97a.md` restricts to nonzero even continuous integrable functions $G : \mathbb{R} \to \mathbb{R}$ (and as noted above, the Lean proof does not use `_hEven`). For nonzero continuous integrable $G$, $\int_{\mathbb{R}} |G(x)|\,dx > 0$. The Lean theorem applies whenever the positive Fourier tail is integrable on $\{|t| > 1\}$; if that tail integral is infinite, the extended-real objective is $-\infty$ and cannot increase $\mathcal{C}^+(4)$. Moreover $\mathcal{C}^+(4) > 0$ (witnessed by the squared normalized sinc function, whose Fourier transform is supported on $[-1, 1]$). Dividing by the $L^1$ norm, taking the supremum over admissible $G$, and taking the reciprocal gives $C_{97a} = 1 / \mathcal{C}^+(4) \ge 10^{10} / 11750175505 > 0.851051117980$. These supremum and reciprocal steps are informal corollaries of the Lean theorem rather than part of its formal statement.

## Scope & Limitations

- The Lean theorem proves the numerator integral inequality for $A = 4$ under integrability of the positive Fourier tail; passing to $\mathcal{C}^+(4)$ and its reciprocal $C_{97a}$ is an informal corollary.
- It certifies a lower bound on $C_{97a}$ rather than a matching primal upper bound or conditional Riemann-hypothesis prime-gap consequence.
- This formalization is not independently peer-reviewed.

## Building and Checking

```bash
lake exe cache get
lake build
```

`lake build` builds `Challenge`, `Solution`, and `AxiomAudit`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
