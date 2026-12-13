# Reciprocal Fourier Extremal Constant at $A = 4$ (`C_97a`)

This directory contains a Lean 4.36.0 formalization establishing the Carneiro-Milinovich-Soundararajan dual Fourier uncertainty inequality

$$
G(0) - 4 \int_{|t| > 1} \max(\operatorname{Re} \widehat{G}(t), 0)\,dt \le \frac{11750175505}{10^{10}} \int_{\mathbb{R}} |G(x)|\,dx
$$

for every even, continuous, integrable function $G : \mathbb{R} \to \mathbb{R}$ whose positive Fourier tail is integrable on $\{t : |t| > 1\}$. Passing to the supremum and taking the reciprocal implies $\mathcal{C}^+(4) \le 1.1750175505$ and

$$
C_{97a} = \frac{1}{\mathcal{C}^+(4)} \ge \frac{10^{10}}{11750175505} > 0.851051117980,
$$

strictly improving both the unstarred bound $[\mathrm{BR2026}]$ ($> 0.8443806467$) and the candidate lower bound $[\mathrm{Abd2026b}]$ ($25000000000/29375438809 \approx 0.8510511166^*$; an asterisk `*` denotes an unrefereed candidate entry on `teorth/optimizationproblems` `constants/97a.md`). Using the exact rational lower bounds $25000000000/29375438809$ and $10^{10}/11750175505$, this reduces the gap to the candidate upper bound $[\mathrm{Abd2026c}]$ ($< 0.85105111965443898551934756^*$) by approximately 44.6%.

## Main Result

The single target theorem `ErdosC97a.cms_c97a_dual_bound` is specified in `Challenge.lean` directly over Mathlib's `FourierTransform` and Lebesgue measure on $\mathbb{R}$, proved in `Solution.lean` without importing `Challenge.lean`, and audited via `comparator.json` and `AxiomAudit.lean` using only the standard Lean 4 axioms `[propext, Quot.sound, Classical.choice]`.

## Proof Architecture

1. **Definitions & Dual Reduction (`Defs.lean`, `DualLemma.lean`, `FourierForm.lean`)**: formulates the piecewise dual witness spliced at $|t| = 24$ via the decomposition `psiTotal = psiEff + psiTail`, where the compactly supported integrable component `psiEff` equals `psiCore - psiTail` for $|t| < 24$ and `0` for $|t| \ge 24$, satisfying `psiTotal = 1` on $(-1, 1)$ and `-3 <= psiTotal <= 1` everywhere, reducing `cms_c97a_dual_bound` to an almost-everywhere absolute-value bound `|hTotal(x)| <= B_bound` on the inverse transform.
2. **Sine-Integral & Pi Enclosures (`MachinPi.lean`, `SiTaylor.lean`, `SiMarch.lean`, `NgSiTables.lean`)**: rigorous Machin $\pi$ bounds, Taylor series, and marching tables for the sine integral $\operatorname{Si}(x)$ and cosine/sine tail kernels.
3. **Piecewise-Linear Dual & Analytic Tail (`PiecewiseDual.lean`, `TailBoundA.lean`, `CellCore.lean`)**: exact Fourier transforms of piecewise-linear hat splines and explicit analytic decay bounds on the sine tail.
4. **Dyadic FFT & Striped Interval Certificates (`DyadicFFT.lean`, `StripeFFT.lean`, `StripeFast.lean`, `StripeTables.lean`, `StripesLo*.lean`, `StripesHi*.lean`, `CertData.lean`, `CertLoTables.lean`, `CertLoCore.lean`, `CertLo*.lean`, `CertHi*.lean`)**: dyadic FFT stripe evaluations certifying the two-sided absolute-value bound `|hTotal(x)| <= 11750175505 / 10^10` (holding almost everywhere in the dual reduction) across all low-frequency and high-frequency cells.
5. **Interface & Audit (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`)**: decoupled Palomar challenge interface and axiom audit.

## From the inequality to the reciprocal bound

Replacing an arbitrary real-valued admissible function $G$ by its even symmetrization $G_{\mathrm{even}}(x) = \frac{1}{2}(G(x) + G(-x))$ preserves $G(0)$, leaves $\operatorname{Re} \widehat{G}$ unchanged, and does not increase $\int_{\mathbb{R}} |G(x)|\,dx$ by the triangle inequality, so restricting to even functions does not decrease the supremum $\mathcal{C}^+(4)$. For nonzero continuous integrable $G$, the $L^1$ norm $\int_{\mathbb{R}} |G(x)|\,dx$ is strictly positive. The Lean theorem applies whenever the positive Fourier tail is integrable on $\{|t| > 1\}$; if the positive Fourier tail has infinite integral, the extended-real objective is $-\infty$ and cannot raise the supremum. The supremum $\mathcal{C}^+(4)$ is positive (as witnessed by the squared normalized sinc function, whose Fourier transform is supported on $[-1, 1]$). Dividing by the $L^1$ norm, taking the supremum over admissible $G$, and taking the reciprocal yields $C_{97a} = 1 / \mathcal{C}^+(4) \ge 10^{10} / 11750175505 > 0.851051117980$. These passage-to-supremum and reciprocal steps are informal corollaries of the formalized inequality rather than part of the Lean theorem statement.

## Limitations

The bound applies specifically to the parameter $A = 4$ in the Carneiro-Milinovich-Soundararajan extremal problem (`C_97a = 1 / C^+(4)`); it certifies a lower bound on $C_{97a}$ rather than a matching primal upper bound or conditional RH prime-gap consequence.

## Building and Checking

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
