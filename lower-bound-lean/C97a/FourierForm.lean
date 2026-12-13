module

public import C97a.DualLemma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts


@[expose] public section

open MeasureTheory Real Finset Topology

namespace ErdosC97a

noncomputable def cosTail (d : ℕ) (a h : ℝ) : ℝ :=
  Real.cos (a + h) - ∑ m ∈ Finset.range (d + 1), Real.cos (a + (m : ℝ) * (Real.pi / 2)) * h ^ m / (m.factorial : ℝ)

lemma cosTail_zero_eval (d : ℕ) (a : ℝ) : cosTail d a 0 = 0 := by
  unfold cosTail
  rw [add_zero, Finset.sum_range_succ']
  simp

lemma hasDerivAt_cosTail_succ (d : ℕ) (a h : ℝ) :
    HasDerivAt (cosTail (d + 1) a) (cosTail d (a + Real.pi / 2) h) h := by
  unfold cosTail
  have hd_cos : HasDerivAt (fun x => Real.cos (a + x)) (-Real.sin (a + h)) h := by
    have h1 := (hasDerivAt_id h).const_add a
    simpa using h1.cos
  have hd_sum : HasDerivAt
      (fun x => ∑ m ∈ Finset.range (d + 2), Real.cos (a + (m : ℝ) * (Real.pi / 2)) * x ^ m / (m.factorial : ℝ))
      (∑ m ∈ Finset.range (d + 1), Real.cos (a + Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) * h ^ m / (m.factorial : ℝ)) h := by
    have hsplit : (fun x => ∑ m ∈ Finset.range (d + 2), Real.cos (a + (m : ℝ) * (Real.pi / 2)) * x ^ m / (m.factorial : ℝ)) =
        fun x => Real.cos a + ∑ m ∈ Finset.range (d + 1),
          Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
      ext x; rw [Finset.sum_range_succ']; simp [add_comm]
    rw [hsplit]
    have h0 : HasDerivAt (fun _ : ℝ => Real.cos a) 0 h := hasDerivAt_const h _
    have h1 : HasDerivAt
        (fun x => ∑ m ∈ Finset.range (d + 1),
          Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ))
        (∑ m ∈ Finset.range (d + 1),
          Real.cos (a + Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) * h ^ m / (m.factorial : ℝ)) h := by
      have hs : HasDerivAt (∑ m ∈ Finset.range (d + 1), fun x : ℝ =>
          Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ))
          (∑ m ∈ Finset.range (d + 1),
            Real.cos (a + Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) * h ^ m / (m.factorial : ℝ)) h := by
        apply HasDerivAt.sum
        intro m _
        have hp : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * h ^ m) h := by
          simpa using hasDerivAt_pow (m + 1) h
        have hterm := (hp.const_mul (Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)))).div_const (((m + 1).factorial : ℕ) : ℝ)
        convert hterm using 1
        have harg : a + Real.pi / 2 + (m : ℝ) * (Real.pi / 2) = a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
          push_cast; ring
        have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [harg, hfac]
        field_simp
      have hfn : (∑ m ∈ Finset.range (d + 1), fun x : ℝ =>
          Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) =
          fun x => ∑ m ∈ Finset.range (d + 1),
            Real.cos (a + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * x ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
        ext x; simp
      rwa [hfn] at hs
    have hadd := h0.add h1
    rw [zero_add] at hadd
    exact hadd
  have hsub := hd_cos.sub hd_sum
  convert hsub using 1
  have hcos_shift : Real.cos (a + Real.pi / 2 + h) = -Real.sin (a + h) := by
    have : a + Real.pi / 2 + h = (a + h) + Real.pi / 2 := by ring
    rw [this, Real.cos_add_pi_div_two]
  rw [hcos_shift]

lemma abs_cosTail_le (d : ℕ) (a h : ℝ) :
    |cosTail d a h| ≤ |h| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  induction d generalizing a h with
  | zero =>
    unfold cosTail
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, pow_zero,
               mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    have hftc : Real.cos (a + h) - Real.cos a = ∫ v in (0 : ℝ)..h, -Real.sin (a + v) := by
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun x => Real.cos (a + x)) (-Real.sin (a + v)) v := by
        intro v _
        have h1 := ((hasDerivAt_id v).const_add a).cos
        simpa [mul_one] using h1
      have hint : IntervalIntegrable (fun v => -Real.sin (a + v)) volume 0 h :=
        (Real.continuous_sin.comp (continuous_const.add continuous_id)).neg.intervalIntegrable _ _
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [add_zero] at h0
      exact h0.symm
    rw [hftc]
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh]
      calc |∫ v in (0 : ℝ)..h, -Real.sin (a + v)|
          ≤ ∫ v in (0 : ℝ)..h, |-Real.sin (a + v)| := intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ _v in (0 : ℝ)..h, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact ((Real.continuous_sin.comp (continuous_const.add continuous_id)).neg.abs).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v _; rw [abs_neg]; exact Real.abs_sin_le_one _
        _ = h := by simp
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos hh]
      calc |∫ v in h..(0 : ℝ), -Real.sin (a + v)|
          ≤ ∫ v in h..(0 : ℝ), |-Real.sin (a + v)| := intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ _v in h..(0 : ℝ), (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact ((Real.continuous_sin.comp (continuous_const.add continuous_id)).neg.abs).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v _; rw [abs_neg]; exact Real.abs_sin_le_one _
        _ = -h := by simp
  | succ d ih =>
    have hcont_tail : Continuous (cosTail d (a + Real.pi / 2)) := by
      unfold cosTail
      fun_prop
    have hftc : cosTail (d + 1) a h = ∫ v in (0 : ℝ)..h, cosTail d (a + Real.pi / 2) v := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => hasDerivAt_cosTail_succ d a v) (hcont_tail.intervalIntegrable 0 h)
      rw [cosTail_zero_eval, sub_zero] at h1
      exact h1.symm
    rw [hftc]
    have hpow_int : ∀ x : ℝ, 0 ≤ x →
        ∫ v in (0 : ℝ)..x, v ^ (d + 1) / ((d + 1).factorial : ℝ) =
          x ^ (d + 2) / ((d + 2).factorial : ℝ) := by
      intro x _
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hfac : (((d + 2).factorial : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) * ((d + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hfac_ne : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]; field_simp; push_cast; ring
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh]
      calc |∫ v in (0 : ℝ)..h, cosTail d (a + Real.pi / 2) v|
          ≤ ∫ v in (0 : ℝ)..h, |cosTail d (a + Real.pi / 2) v| :=
            intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ v in (0 : ℝ)..h, v ^ (d + 1) / ((d + 1).factorial : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact hcont_tail.abs.intervalIntegrable _ _
            · exact ((continuous_pow (d + 1)).div_const _).intervalIntegrable _ _
            · intro v hv
              have := ih (a + Real.pi / 2) v
              rwa [abs_of_nonneg hv.1] at this
        _ = h ^ (d + 2) / ((d + 2).factorial : ℝ) := hpow_int h hh
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos hh]
      calc |∫ v in h..(0 : ℝ), cosTail d (a + Real.pi / 2) v|
          ≤ ∫ v in h..(0 : ℝ), |cosTail d (a + Real.pi / 2) v| :=
            intervalIntegral.abs_integral_le_integral_abs hh
        _ ≤ ∫ v in h..(0 : ℝ), (-v) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
            apply intervalIntegral.integral_mono_on hh
            · exact hcont_tail.abs.intervalIntegrable _ _
            · exact (((continuous_neg.pow (d + 1)).div_const _)).intervalIntegrable _ _
            · intro v hv
              have := ih (a + Real.pi / 2) v
              rwa [abs_of_nonpos hv.2] at this
        _ = (-h) ^ (d + 2) / ((d + 2).factorial : ℝ) := by
            have hneg := intervalIntegral.integral_comp_neg (a := h) (b := 0)
              (fun u => u ^ (d + 1) / ((d + 1).factorial : ℝ))
            rw [neg_zero] at hneg
            have heq : (fun v => (-v) ^ (d + 1) / ((d + 1).factorial : ℝ)) =
                fun v => (fun u => u ^ (d + 1) / ((d + 1).factorial : ℝ)) (-v) := rfl
            rw [heq, hneg, hpow_int (-h) (by linarith)]

noncomputable def Si (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, Real.sinc v

lemma hasDerivAt_Si (u : ℝ) : HasDerivAt Si (Real.sinc u) u :=
  intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable 0 u)
    (Real.continuous_sinc.stronglyMeasurableAtFilter volume (𝓝 u)) Real.continuous_sinc.continuousAt

lemma Si_neg (u : ℝ) : Si (-u) = -Si u := by
  unfold Si
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := u) Real.sinc
  rw [neg_zero] at h
  have heven : (fun x => Real.sinc (-x)) = Real.sinc := by ext x; exact Real.sinc_neg x
  rw [heven] at h
  rw [intervalIntegral.integral_symm (-u) 0, ← h]

lemma dirichletKer_eq_sinc (y t : ℝ) :
    dirichletKer y t = 2 * y * Real.sinc (2 * Real.pi * y * t) := by
  unfold dirichletKer
  by_cases hyt : 2 * Real.pi * y * t = 0
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · have ht0 : t = 0 := by
        have hne : 2 * Real.pi * y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy0
        exact (mul_eq_zero.mp hyt).resolve_left hne
      subst ht0; simp [Real.sinc_zero]; ring
  · have htne : t ≠ 0 := fun h => hyt (by simp [h])
    have hne_t : 2 * Real.pi * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) htne
    have hftc : ∫ x in (-y)..y, Real.cos (2 * Real.pi * x * t) =
        (Real.sin (2 * Real.pi * y * t) - Real.sin (2 * Real.pi * (-y) * t)) / (2 * Real.pi * t) := by
      have hd : ∀ x ∈ Set.uIcc (-y) y,
          HasDerivAt (fun u => Real.sin (2 * Real.pi * u * t) / (2 * Real.pi * t))
            (Real.cos (2 * Real.pi * x * t)) x := by
        intro x _
        have h1 : HasDerivAt (fun u => 2 * Real.pi * u * t) (2 * Real.pi * t) x := by
          have : (fun u => 2 * Real.pi * u * t) = fun u => (2 * Real.pi * t) * u := by ext u; ring
          rw [this]; simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * t)
        have h2 := (h1.sin).div_const (2 * Real.pi * t)
        convert h2 using 1
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      have hint : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * x * t)) volume (-y) y :=
        (by fun_prop : Continuous (fun x => Real.cos (2 * Real.pi * x * t))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_div]
    rw [hftc, Real.sinc_of_ne_zero hyt]
    have hneg : 2 * Real.pi * (-y) * t = -(2 * Real.pi * y * t) := by ring
    rw [hneg, Real.sin_neg]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hyne : y ≠ 0 := fun h => hyt (by simp [h])
    field_simp
    ring

lemma abs_dirichletKer_le_inv_pi_mul_abs (y : ℝ) {t : ℝ} (ht : t ≠ 0) :
    |dirichletKer y t| ≤ 1 / (Real.pi * |t|) := by
  rw [dirichletKer_eq_sinc]
  by_cases hy0 : y = 0
  · subst hy0; simp; positivity
  · have hne : 2 * Real.pi * y * t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy0) ht
    rw [Real.sinc_of_ne_zero hne]
    have hsimp : 2 * y * (Real.sin (2 * Real.pi * y * t) / (2 * Real.pi * y * t)) =
        Real.sin (2 * Real.pi * y * t) / (Real.pi * t) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hsimp, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

lemma integral_dirichletKer_cos_eq_Si (T y x : ℝ) :
    ∫ t in (-T)..T, dirichletKer y t * Real.cos (2 * Real.pi * x * t) =
      (1 / Real.pi) * (Si (2 * Real.pi * T * (y + x)) + Si (2 * Real.pi * T * (y - x))) := by
  have hint_even : ∫ t in (-T)..T, dirichletKer y t * Real.cos (2 * Real.pi * x * t) =
      2 * ∫ t in (0 : ℝ)..T, dirichletKer y t * Real.cos (2 * Real.pi * x * t) := by
    have hc : Continuous (fun t => dirichletKer y t * Real.cos (2 * Real.pi * x * t)) :=
      (continuous_dirichletKer y).mul (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) 0) (hc.intervalIntegrable 0 T)]
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := T)
      (fun t => dirichletKer y t * Real.cos (2 * Real.pi * x * t))
    rw [neg_zero] at hneg
    have hev : ∀ t : ℝ, dirichletKer y (-t) * Real.cos (2 * Real.pi * x * (-t)) =
        dirichletKer y t * Real.cos (2 * Real.pi * x * t) := by
      intro t
      rw [dirichletKer_eq_sinc, dirichletKer_eq_sinc]
      have h1 : 2 * Real.pi * y * (-t) = -(2 * Real.pi * y * t) := by ring
      have h2 : 2 * Real.pi * x * (-t) = -(2 * Real.pi * x * t) := by ring
      rw [h1, h2, Real.sinc_neg, Real.cos_neg]
    simp_rw [hev] at hneg
    rw [hneg]; ring
  rw [hint_even]
  have hpt : ∀ t : ℝ,
      2 * (dirichletKer y t * Real.cos (2 * Real.pi * x * t)) =
        (1 / Real.pi) * (2 * Real.pi * (y + x) * Real.sinc (2 * Real.pi * (y + x) * t) +
          2 * Real.pi * (y - x) * Real.sinc (2 * Real.pi * (y - x) * t)) := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [dirichletKer_eq_sinc, Real.sinc_zero]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
    · rw [dirichletKer_eq_sinc]
      have hA : ∀ z : ℝ, z * Real.sinc (z * t) = Real.sin (z * t) / t := by
        intro z
        by_cases hz : z = 0
        · subst hz; simp
        · rw [Real.sinc_of_ne_zero (mul_ne_zero hz ht)]; field_simp
      rw [hA (2 * Real.pi * (y + x)), hA (2 * Real.pi * (y - x))]
      have hDy : 2 * y * Real.sinc (2 * Real.pi * y * t) = Real.sin (2 * Real.pi * y * t) / (Real.pi * t) := by
        by_cases hy : y = 0
        · subst hy; simp
        · rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy) ht)]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
      rw [hDy]
      have hsum_sin : Real.sin (2 * Real.pi * t * (y + x)) + Real.sin (2 * Real.pi * t * (y - x)) =
          2 * Real.sin (2 * Real.pi * y * t) * Real.cos (2 * Real.pi * t * x) := by
        have h1 : 2 * Real.pi * t * (y + x) = 2 * Real.pi * y * t + 2 * Real.pi * t * x := by ring
        have h2 : 2 * Real.pi * t * (y - x) = 2 * Real.pi * y * t - 2 * Real.pi * t * x := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have ha1 : 2 * Real.pi * (y + x) * t = 2 * Real.pi * t * (y + x) := by ring
      have ha2 : 2 * Real.pi * (y - x) * t = 2 * Real.pi * t * (y - x) := by ring
      have ha3 : 2 * Real.pi * x * t = 2 * Real.pi * t * x := by ring
      rw [ha1, ha2, ha3]
      field_simp
      linarith [hsum_sin]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hI : ∀ c : ℝ, ∫ t in (0 : ℝ)..T, c * Real.sinc (c * t) = Si (c * T) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp [Si]
    · unfold Si
      have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := T) (f := Real.sinc) hc
      rw [mul_zero, smul_eq_mul] at h1
      rw [intervalIntegral.integral_const_mul, h1]
      field_simp
  have hint1 : IntervalIntegrable (fun t => 2 * Real.pi * (y + x) * Real.sinc (2 * Real.pi * (y + x) * t)) volume 0 T :=
    (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => 2 * Real.pi * (y - x) * Real.sinc (2 * Real.pi * (y - x) * t)) volume 0 T :=
    (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, hI, hI]
  have ha1 : 2 * Real.pi * (y + x) * T = 2 * Real.pi * T * (y + x) := by ring
  have ha2 : 2 * Real.pi * (y - x) * T = 2 * Real.pi * T * (y - x) := by ring
  rw [ha1, ha2]

lemma abs_Si_sub_le {u₁ u₂ : ℝ} (hu₂ : 0 < u₂) (hle : u₂ ≤ u₁) :
    |Si u₁ - Si u₂| ≤ 2 / u₂ := by
  have hdiff : Si u₁ - Si u₂ = ∫ v in u₂..u₁, Real.sin v / v := by
    unfold Si
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 u₂)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) u₂ u₁)
    have hsub : (∫ v in (0 : ℝ)..u₁, Real.sinc v) - (∫ v in (0 : ℝ)..u₂, Real.sinc v) =
        ∫ v in u₂..u₁, Real.sinc v := by linarith
    rw [hsub]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hle] at hv
    exact Real.sinc_of_ne_zero (by linarith [hv.1])
  have hderiv : ∀ v ∈ Set.uIcc u₂ u₁,
      HasDerivAt (fun x => -Real.cos x / x) (Real.sin v / v + Real.cos v / v ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le hle] at hv
    have hvne : v ≠ 0 := by linarith [hv.1]
    have h1 := (Real.hasDerivAt_cos v).neg.div (hasDerivAt_id v) hvne
    have hfn : (fun x : ℝ => -Real.cos x / x) = (fun x => -Real.cos x) / id := rfl
    rw [hfn]
    convert h1 using 1
    simp only [Pi.neg_apply, id_eq]; field_simp; ring
  have hcont1 : ContinuousOn (fun v => Real.sin v / v) (Set.Icc u₂ u₁) :=
    ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id (fun v hv => by linarith [hv.1])
  have hcont2 : ContinuousOn (fun v => Real.cos v / v ^ 2) (Set.Icc u₂ u₁) :=
    ContinuousOn.div Real.continuous_cos.continuousOn (continuous_pow 2).continuousOn
      (fun v hv => pow_ne_zero 2 (by linarith [hv.1]))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2).intervalIntegrable_of_Icc hle)
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hle)
      (hcont2.intervalIntegrable_of_Icc hle)] at hftc
  have hsin_eq : ∫ v in u₂..u₁, Real.sin v / v =
      (-Real.cos u₁ / u₁ - (-Real.cos u₂ / u₂)) - ∫ v in u₂..u₁, Real.cos v / v ^ 2 := by
    linarith
  have hint_inv2 : ∫ v in u₂..u₁, (1 : ℝ) / v ^ 2 = 1 / u₂ - 1 / u₁ := by
    have hd : ∀ v ∈ Set.uIcc u₂ u₁, HasDerivAt (fun x => -(1 : ℝ) / x) (1 / v ^ 2) v := by
      intro v hv
      rw [Set.uIcc_of_le hle] at hv
      have hvne : v ≠ 0 := by linarith [hv.1]
      have h1 := (hasDerivAt_const v (-1 : ℝ)).div (hasDerivAt_id v) hvne
      have hfn : (fun x : ℝ => -(1 : ℝ) / x) = (fun _ : ℝ => (-1 : ℝ)) / id := rfl
      rw [hfn]
      convert h1 using 1
      simp only [id_eq]; field_simp; ring
    have hc : ContinuousOn (fun v => (1 : ℝ) / v ^ 2) (Set.Icc u₂ u₁) :=
      continuousOn_const.div (continuous_pow 2).continuousOn (fun v hv => pow_ne_zero 2 (by linarith [hv.1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hle)]
    ring
  have hrem : |∫ v in u₂..u₁, Real.cos v / v ^ 2| ≤ 1 / u₂ - 1 / u₁ := by
    rw [← hint_inv2]
    calc |∫ v in u₂..u₁, Real.cos v / v ^ 2|
        ≤ ∫ v in u₂..u₁, |Real.cos v / v ^ 2| := intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ v in u₂..u₁, (1 : ℝ) / v ^ 2 := by
          apply intervalIntegral.integral_mono_on hle
          · exact hcont2.abs.intervalIntegrable_of_Icc hle
          · exact (continuousOn_const.div (continuous_pow 2).continuousOn
              (fun v hv => pow_ne_zero 2 (by linarith [hv.1]))).intervalIntegrable_of_Icc hle
          · intro v hv
            have hvpos : 0 < v := by linarith [hv.1]
            rw [abs_div, abs_of_pos (sq_pos_of_pos hvpos)]
            exact div_le_div_of_nonneg_right (Real.abs_cos_le_one v) (sq_nonneg v)
  have hu1pos : 0 < u₁ := by linarith
  have hb1 : |-Real.cos u₁ / u₁| ≤ 1 / u₁ := by
    rw [abs_div, abs_neg, abs_of_pos hu1pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hu1pos.le
  have hb2 : |-Real.cos u₂ / u₂| ≤ 1 / u₂ := by
    rw [abs_div, abs_neg, abs_of_pos hu₂]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hu₂.le
  rw [hdiff, hsin_eq]
  calc |(-Real.cos u₁ / u₁ - -Real.cos u₂ / u₂) - ∫ v in u₂..u₁, Real.cos v / v ^ 2|
      ≤ |-Real.cos u₁ / u₁ - -Real.cos u₂ / u₂| + |∫ v in u₂..u₁, Real.cos v / v ^ 2| := abs_sub _ _
    _ ≤ (|-Real.cos u₁ / u₁| + |-Real.cos u₂ / u₂|) + (1 / u₂ - 1 / u₁) :=
        add_le_add (abs_sub _ _) hrem
    _ ≤ (1 / u₁ + 1 / u₂) + (1 / u₂ - 1 / u₁) := by linarith
    _ = 2 / u₂ := by ring

lemma integral_linear_mul_cos {a b p₀ p₁ w : ℝ} (hab : a < b) (hw : w ≠ 0) :
    let s := (p₁ - p₀) / (b - a)
    ∫ t in a..b, (p₀ + s * (t - a)) * Real.cos (w * t) =
      (p₁ * Real.sin (w * b) - p₀ * Real.sin (w * a)) / w -
        (s / w) * ∫ t in a..b, Real.sin (w * t) := by
  intro s
  have hd_u : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => p₀ + s * (x - a)) s t := by
    intro t _
    have h1 : HasDerivAt (fun x => x - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa using (h1.const_mul s).const_add p₀
  have hd_v : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => Real.sin (w * x) / w) (Real.cos (w * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => w * x) w t := by simpa using (hasDerivAt_id t).const_mul w
    have h2 := h1.sin.div_const w
    convert h2 using 1; field_simp
  have hu_int : IntervalIntegrable (fun _ => s) volume a b := intervalIntegrable_const
  have hv_int : IntervalIntegrable (fun t => Real.cos (w * t)) volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_u hd_v hu_int hv_int
  have hpb : p₀ + s * (b - a) = p₁ := by
    dsimp only [s]; have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring
  have hpa : p₀ + s * (a - a) = p₀ := by ring
  rw [hpb, hpa] at hibp
  rw [hibp, sub_div]
  congr 1
  · ring
  · have heq : (fun t => s * (Real.sin (w * t) / w)) = fun t => (s / w) * Real.sin (w * t) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]

lemma integral_sin_mul (a b : ℝ) {w : ℝ} (hw : w ≠ 0) :
    ∫ t in a..b, Real.sin (w * t) = (Real.cos (w * a) - Real.cos (w * b)) / w := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -Real.cos (w * x) / w) (Real.sin (w * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => w * x) w t := by simpa using (hasDerivAt_id t).const_mul w
    have h2 := (h1.cos.neg).div_const w
    convert h2 using 1; field_simp
  have hint : IntervalIntegrable (fun t => Real.sin (w * t)) volume a b :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

lemma abs_slope_mul_integral_sin_le {a b p₀ p₁ w : ℝ} (hab : a < b) (hw : 0 < w) :
    let s := (p₁ - p₀) / (b - a)
    |s * ∫ t in a..b, Real.sin (w * t)| ≤ min |p₁ - p₀| (2 * |s| / w) := by
  intro s
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [abs_mul]
  apply le_min
  · have h1 : |∫ t in a..b, Real.sin (w * t)| ≤ b - a := by
      calc |∫ t in a..b, Real.sin (w * t)|
          ≤ ∫ t in a..b, |Real.sin (w * t)| := intervalIntegral.abs_integral_le_integral_abs hab.le
        _ ≤ ∫ _t in a..b, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on hab.le
            · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro t _; exact Real.abs_sin_le_one _
        _ = b - a := by simp
    calc |s| * |∫ t in a..b, Real.sin (w * t)|
        ≤ |s| * (b - a) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |p₁ - p₀| := by
          dsimp only [s]; rw [abs_div, abs_of_pos hba, div_mul_cancel₀ _ hba.ne']
  · rw [integral_sin_mul a b hw.ne']
    have hdiv : |(Real.cos (w * a) - Real.cos (w * b)) / w| = |Real.cos (w * a) - Real.cos (w * b)| / w := by
      rw [abs_div, abs_of_pos hw]
    rw [hdiv]
    have h2 : |Real.cos (w * a) - Real.cos (w * b)| ≤ 2 := by
      calc |Real.cos (w * a) - Real.cos (w * b)|
          ≤ |Real.cos (w * a)| + |Real.cos (w * b)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    calc |s| * (|Real.cos (w * a) - Real.cos (w * b)| / w)
        ≤ |s| * (2 / w) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hw.le) (abs_nonneg _)
      _ = 2 * |s| / w := by ring

end ErdosC97a
