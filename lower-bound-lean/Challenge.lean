module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extremal Fourier Uncertainty Constant `C_{97a}` (`1 / C^+(4)`) — Challenge Specification

Specifies the Carneiro–Milinovich–Soundararajan extremal Fourier constant
`C^+(4)` (`teorth/optimizationproblems` `C_{97a} = 1 / C^+(4)`):
for every even continuous `G ∈ L^1(ℝ)` with real Fourier transform
`Ghat(t) = Re(𝓕 G t)` whose positive Fourier tail is integrable on `{t | 1 < |t|}`,
`G 0 - 4 * ∫ t in {t : ℝ | 1 < |t|}, max (Ghat t) 0 ≤ B_bound * ∫ x, |G x|`
with exact rational `B_bound = 11750175505 / 10000000000 = 1.1750175505`,
giving `C_{97a} = 1 / C^+(4) ≥ 10000000000 / 11750175505 > 0.851051117980`,
strictly improving `[Abd2026b]` (`0.851051116633*`).
-/

@[expose] public section

open MeasureTheory FourierTransform

namespace ErdosC97a

/-- Exact rational upper bound `B = 11750175505 / 10^10 = 1.1750175505` for `C^+(4)`,
    giving `C_{97a} = 1 / C^+(4) ≥ 10^10 / 11750175505 > 0.851051117980`. -/
noncomputable def B_bound : ℝ := (11750175505 : ℝ) / 10000000000

/-- Real part of the `L^1` Fourier transform `∫ x, G x * e^{-2π i x t} dx`. -/
noncomputable def realFourier (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  (𝓕 (fun x : ℝ => (G x : ℂ)) t).re

/-- Certified lower bound for `C_{97a} = 1 / C^+(4)`:
for every even, continuous, integrable `G : ℝ → ℝ` whose positive Fourier tail
`t ↦ max (realFourier G t) 0` is integrable on `{t | 1 < |t|}`,
`G 0 - 4 * ∫ t in {t : ℝ | 1 < |t|}, max (realFourier G t) 0 ≤ B_bound * ∫ x, |G x|`. -/
theorem cms_c97a_dual_bound (G : ℝ → ℝ)
    (hEven : ∀ x, G (-x) = G x)
    (hCont : Continuous G)
    (hInt : Integrable G volume)
    (hTail : IntegrableOn (fun t => max (realFourier G t) 0) {t : ℝ | 1 < |t|} volume) :
    G 0 - 4 * ∫ t in {t : ℝ | 1 < |t|}, max (realFourier G t) 0 ≤
      B_bound * ∫ x, |G x| := by
  sorry

end ErdosC97a
