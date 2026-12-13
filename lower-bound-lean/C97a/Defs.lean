module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic


@[expose] public section

open MeasureTheory FourierTransform

namespace ErdosC97a

noncomputable def B_bound : ℝ := (11750175505 : ℝ) / 10000000000

noncomputable def realFourier (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  (𝓕 (fun x : ℝ => (G x : ℂ)) t).re

end ErdosC97a
