module

public import C97a.PiecewiseDual


@[expose] public section

open MeasureTheory Real Finset

namespace ErdosC97a

lemma sinc_eq_integral_cos (v : ℝ) :
    Real.sinc v = ∫ s in (0 : ℝ)..1, Real.cos (v * s) := by
  by_cases hv : v = 0
  · subst hv; simp [Real.sinc_zero]
  · rw [Real.sinc_of_ne_zero hv]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => Real.sin (v * u) / v) (Real.cos (v * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u => v * u) v s := by simpa using (hasDerivAt_id s).const_mul v
      convert h1.sin.div_const v using 1; field_simp
    have hc : IntervalIntegrable (fun s => Real.cos (v * s)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
    simp [mul_one, mul_zero]

noncomputable def SiDerivTaylor (v₀ : ℝ) (j : ℕ) : ℝ :=
  (∫ s in (0 : ℝ)..1, Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * s ^ j) / (j.factorial : ℝ)

lemma abs_sinc_sub_taylor_le (d : ℕ) (v₀ t : ℝ) :
    |Real.sinc (v₀ + t) - ∑ j ∈ Finset.range d, SiDerivTaylor v₀ j * t ^ j| ≤
      |t| ^ d / ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
  cases d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
               Nat.zero_add, Nat.cast_one, mul_one, div_one]
    rw [sinc_eq_integral_cos]
    calc |∫ s in (0 : ℝ)..1, Real.cos ((v₀ + t) * s)|
        ≤ ∫ s in (0 : ℝ)..1, |Real.cos ((v₀ + t) * s)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _s in (0 : ℝ)..1, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs.intervalIntegrable 0 1
          · exact intervalIntegrable_const
          · intro s _; exact Real.abs_cos_le_one _
      _ = 1 := by simp
  | succ d =>
    rw [sinc_eq_integral_cos (v₀ + t)]
    have hint_j : ∀ j : ℕ, IntervalIntegrable
        (fun s : ℝ => Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ)) volume 0 1 :=
      fun j => (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hsum_int : ∑ j ∈ Finset.range (d + 1), SiDerivTaylor v₀ j * t ^ j =
        ∫ s in (0 : ℝ)..1, ∑ j ∈ Finset.range (d + 1),
          Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ) := by
      have haux : ∀ (S : Finset ℕ),
          ∫ s in (0 : ℝ)..1, ∑ j ∈ S, Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ) =
          ∑ j ∈ S, ∫ s in (0 : ℝ)..1, Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          have heq : (fun s => ∑ j ∈ insert a S, Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ)) =
              fun s => Real.cos (v₀ * s + (a : ℝ) * (Real.pi / 2)) * (t * s) ^ a / (a.factorial : ℝ) +
                ∑ j ∈ S, Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ) := by
            ext s; exact Finset.sum_insert ha
          have hcS : Continuous (fun s => ∑ j ∈ S, Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ)) := by
            fun_prop
          rw [heq, intervalIntegral.integral_add (hint_j a) (hcS.intervalIntegrable 0 1), Finset.sum_insert ha, ih]
      rw [haux]
      apply Finset.sum_congr rfl; intro j _
      unfold SiDerivTaylor
      have heq : (fun s : ℝ => Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ)) =
          fun s => (t ^ j / (j.factorial : ℝ)) * (Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * s ^ j) := by
        ext s; rw [mul_pow]; ring
      rw [heq, intervalIntegral.integral_const_mul]; ring
    rw [hsum_int]
    have hc1 : Continuous (fun s : ℝ => Real.cos ((v₀ + t) * s)) := by fun_prop
    have hc2 : Continuous (fun s : ℝ => ∑ j ∈ Finset.range (d + 1),
        Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ)) := by fun_prop
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    have hpt : ∀ s : ℝ, Real.cos ((v₀ + t) * s) -
        ∑ j ∈ Finset.range (d + 1), Real.cos (v₀ * s + (j : ℝ) * (Real.pi / 2)) * (t * s) ^ j / (j.factorial : ℝ) =
        cosTail d (v₀ * s) (t * s) := by
      intro s; unfold cosTail; congr 2; ring
    simp_rw [hpt]
    have hctail : Continuous (fun s : ℝ => cosTail d (v₀ * s) (t * s)) := by unfold cosTail; fun_prop
    have hint_pow : ∫ s in (0 : ℝ)..1, |t| ^ (d + 1) / ((d + 1).factorial : ℝ) * s ^ (d + 1) =
        |t| ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 2 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hfac : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      push_cast; field_simp; ring
    calc |∫ s in (0 : ℝ)..1, cosTail d (v₀ * s) (t * s)|
        ≤ ∫ s in (0 : ℝ)..1, |cosTail d (v₀ * s) (t * s)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ s in (0 : ℝ)..1, |t| ^ (d + 1) / ((d + 1).factorial : ℝ) * s ^ (d + 1) := by
          apply intervalIntegral.integral_mono_on (by norm_num) (hctail.abs.intervalIntegrable 0 1)
            ((continuous_const.mul (continuous_pow (d + 1))).intervalIntegrable 0 1)
          intro s hs
          have h1 := abs_cosTail_le d (v₀ * s) (t * s)
          rw [abs_mul, abs_of_nonneg hs.1, mul_pow] at h1
          refine h1.trans_eq ?_; simp only [Pi.mul_apply]; ring
      _ = |t| ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 2 : ℕ) : ℝ)) := hint_pow

lemma abs_Si_sub_taylor_le (d : ℕ) (v₀ h : ℝ) :
    |Si (v₀ + h) - Si v₀ - ∑ j ∈ Finset.range d, (SiDerivTaylor v₀ j / ((j + 1 : ℕ) : ℝ)) * h ^ (j + 1)| ≤
      |h| ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
  have hSi_diff : Si (v₀ + h) - Si v₀ = ∫ t in (0 : ℝ)..h, Real.sinc (v₀ + t) := by
    unfold Si
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 v₀)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) v₀ (v₀ + h))
    have h1 : (∫ v in (0 : ℝ)..(v₀ + h), Real.sinc v) - (∫ v in (0 : ℝ)..v₀, Real.sinc v) =
        ∫ v in v₀..(v₀ + h), Real.sinc v := by linarith
    rw [h1]
    have hshift := intervalIntegral.integral_comp_add_left (f := Real.sinc) v₀ (a := 0) (b := h)
    rw [add_zero] at hshift
    exact hshift.symm
  have hpoly_int : ∑ j ∈ Finset.range d, (SiDerivTaylor v₀ j / ((j + 1 : ℕ) : ℝ)) * h ^ (j + 1) =
      ∫ t in (0 : ℝ)..h, ∑ j ∈ Finset.range d, SiDerivTaylor v₀ j * t ^ j := by
    induction d with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (SiDerivTaylor v₀ n / ((n + 1 : ℕ) : ℝ)) * h ^ (n + 1) =
          ∫ t in (0 : ℝ)..h, SiDerivTaylor v₀ n * t ^ n := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        push_cast; ring
      rw [hterm]
      have hc1 : Continuous (fun t : ℝ => ∑ j ∈ Finset.range n, SiDerivTaylor v₀ j * t ^ j) := by fun_prop
      have hc2 : Continuous (fun t : ℝ => SiDerivTaylor v₀ n * t ^ n) := by fun_prop
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 h) (hc2.intervalIntegrable 0 h)]
      apply intervalIntegral.integral_congr; intro t _
      exact (Finset.sum_range_succ (fun j => SiDerivTaylor v₀ j * t ^ j) n).symm
  rw [hSi_diff, hpoly_int]
  have hc1 : Continuous (fun t : ℝ => Real.sinc (v₀ + t)) := Real.continuous_sinc.comp (continuous_const.add continuous_id)
  have hc2 : Continuous (fun t : ℝ => ∑ j ∈ Finset.range d, SiDerivTaylor v₀ j * t ^ j) := by fun_prop
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h) (hc2.intervalIntegrable 0 h)]
  have hpow_int : ∀ x : ℝ, 0 ≤ x →
      ∫ t in (0 : ℝ)..x, t ^ d / ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) =
        x ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
    intro x _
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hfac : (((d + 1).factorial : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hfn : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [hfac]; field_simp; push_cast; ring
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]
    calc |∫ t in (0 : ℝ)..h, (Real.sinc (v₀ + t) - ∑ j ∈ Finset.range d, SiDerivTaylor v₀ j * t ^ j)|
        ≤ ∫ t in (0 : ℝ)..h, |Real.sinc (v₀ + t) - ∑ j ∈ Finset.range d, SiDerivTaylor v₀ j * t ^ j| :=
          intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ t in (0 : ℝ)..h, t ^ d / ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
          apply intervalIntegral.integral_mono_on hh ((hc1.sub hc2).abs.intervalIntegrable 0 h)
            (((continuous_pow d).div_const _).intervalIntegrable 0 h)
          intro t ht
          have h1 := abs_sinc_sub_taylor_le d v₀ t
          rwa [abs_of_nonneg ht.1] at h1
      _ = h ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) := hpow_int h hh
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos hh]
    calc |∫ t in h..(0 : ℝ), (Real.sinc (v₀ + t) - ∑ j ∈ Finset.range d, SiDerivTaylor v₀ j * t ^ j)|
        ≤ ∫ t in h..(0 : ℝ), |Real.sinc (v₀ + t) - ∑ j ∈ Finset.range d, SiDerivTaylor v₀ j * t ^ j| :=
          intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ t in h..(0 : ℝ), (-t) ^ d / ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
          apply intervalIntegral.integral_mono_on hh ((hc1.sub hc2).abs.intervalIntegrable h 0)
            (((continuous_neg.pow d).div_const _).intervalIntegrable h 0)
          intro t ht
          have h1 := abs_sinc_sub_taylor_le d v₀ t
          rwa [abs_of_nonpos ht.2] at h1
      _ = (-h) ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
          have hneg := intervalIntegral.integral_comp_neg (a := h) (b := 0)
            (fun u => u ^ d / ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ)))
          rw [neg_zero] at hneg
          have heq : (fun t => (-t) ^ d / ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ))) =
              fun t => (fun u => u ^ d / ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ))) (-t) := rfl
          rw [heq, hneg, hpow_int (-h) (by linarith)]

lemma SiDerivTaylor_rec (v₀ : ℝ) (d : ℕ) :
    ∀ j ≤ d,
      v₀ * SiDerivTaylor v₀ j + (if j = 0 then 0 else SiDerivTaylor v₀ (j - 1)) =
        Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) / (j.factorial : ℝ) := by
  let D : ℕ → ℝ := fun j => SiDerivTaylor v₀ j
  let S : ℕ → ℝ := fun j => Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) / (j.factorial : ℝ)
  let c : ℕ → ℝ := fun j => v₀ * D j + (if j = 0 then 0 else D (j - 1)) - S j
  have hpoly : ∀ t : ℝ,
      (v₀ + t) * (∑ j ∈ Finset.range (d + 1), D j * t ^ j) -
        (∑ j ∈ Finset.range (d + 1), S j * t ^ j) =
        (∑ j ∈ Finset.range (d + 1), c j * t ^ j) + D d * t ^ (d + 1) := by
    intro t
    have hS1 : ∑ j ∈ Finset.range (d + 1), (if j = 0 then 0 else D (j - 1)) * t ^ j + D d * t ^ (d + 1) =
        t * ∑ j ∈ Finset.range (d + 1), D j * t ^ j := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, zero_mul, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro j _; rw [pow_succ]; ring
      · rw [pow_succ]; ring
    have hsplit : ∑ j ∈ Finset.range (d + 1), c j * t ^ j =
        v₀ * (∑ j ∈ Finset.range (d + 1), D j * t ^ j) +
        (∑ j ∈ Finset.range (d + 1), (if j = 0 then 0 else D (j - 1)) * t ^ j) -
        (∑ j ∈ Finset.range (d + 1), S j * t ^ j) := by
      simp only [c, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 2; apply Finset.sum_congr rfl; intro j _; ring
    linarith
  let Ktot : ℝ := (|v₀| + 1) / (((d + 1).factorial : ℝ) * ((d + 2 : ℕ) : ℝ)) +
    1 / ((d + 1).factorial : ℝ) + |D d|
  have hbigO : ∀ t : ℝ, 0 < t → t < 1 →
      |∑ j ∈ Finset.range (d + 1), c j * t ^ j| ≤ Ktot * t ^ (d + 1) := by
    intro t ht ht1
    have hid : (v₀ + t) * Real.sinc (v₀ + t) = Real.sin (v₀ + t) := by
      by_cases h0 : v₀ + t = 0
      · rw [h0, zero_mul, Real.sin_zero]
      · rw [Real.sinc_of_ne_zero h0]; field_simp
    have hsin_eq : Real.sin (v₀ + t) = Real.cos ((v₀ - Real.pi / 2) + t) := by
      rw [show (v₀ - Real.pi / 2) + t = (v₀ + t) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    have hrem_sinc := abs_sinc_sub_taylor_le (d + 1) v₀ t
    rw [abs_of_pos ht] at hrem_sinc
    have hrem_sin : |Real.sin (v₀ + t) - ∑ j ∈ Finset.range (d + 1), S j * t ^ j| ≤
        t ^ (d + 1) / ((d + 1).factorial : ℝ) := by
      rw [hsin_eq]
      have hct := abs_cosTail_le d (v₀ - Real.pi / 2) t
      rw [abs_of_pos ht] at hct
      refine hct.trans_eq' ?_
      unfold cosTail
      congr 2; apply Finset.sum_congr rfl; intro j _; dsimp only [S]; ring
    have hdiff : ∑ j ∈ Finset.range (d + 1), c j * t ^ j =
        (v₀ + t) * ((∑ j ∈ Finset.range (d + 1), D j * t ^ j) - Real.sinc (v₀ + t)) +
        (Real.sin (v₀ + t) - ∑ j ∈ Finset.range (d + 1), S j * t ^ j) -
        D d * t ^ (d + 1) := by
      linarith [hpoly t, hid]
    rw [hdiff]
    have hvt : |v₀ + t| ≤ |v₀| + 1 := (abs_add_le v₀ t).trans (by rw [abs_of_pos ht]; linarith)
    have h1 : |(v₀ + t) * ((∑ j ∈ Finset.range (d + 1), D j * t ^ j) - Real.sinc (v₀ + t))| ≤
        (|v₀| + 1) * (t ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 2 : ℕ) : ℝ))) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hvt hrem_sinc (abs_nonneg _) (by positivity)
    have h3 : |D d * t ^ (d + 1)| = |D d| * t ^ (d + 1) := by rw [abs_mul, abs_pow, abs_of_pos ht]
    have htri : ∀ x1 x2 x3 : ℝ, |x1 + x2 - x3| ≤ |x1| + |x2| + |x3| := fun x1 x2 x3 => by
      linarith [abs_sub (x1 + x2) x3, abs_add_le x1 x2]
    refine (htri _ _ _).trans ?_
    dsimp only [Ktot]
    have hrew1 : (|v₀| + 1) * (t ^ (d + 1) / (((d + 1).factorial : ℝ) * ((d + 2 : ℕ) : ℝ))) =
        (|v₀| + 1) / (((d + 1).factorial : ℝ) * ((d + 2 : ℕ) : ℝ)) * t ^ (d + 1) := by ring
    have hrew2 : t ^ (d + 1) / ((d + 1).factorial : ℝ) = 1 / ((d + 1).factorial : ℝ) * t ^ (d + 1) := by ring
    linarith [h1, hrem_sin, h3, hrew1, hrew2]
  intro j hj
  have h0 := DualCert.poly_coeff_eq_zero_of_bigO one_pos hbigO j hj
  dsimp only [c, D, S] at h0
  linarith

lemma SiDerivTaylor_zero (j : ℕ) :
    SiDerivTaylor 0 j =
      if j % 2 = 1 then 0 else (-1 : ℝ) ^ (j / 2) / (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)) := by
  unfold SiDerivTaylor
  simp only [zero_mul, zero_add]
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) % 2 ≠ 1 := by omega
    have h2 : (2 * k) / 2 = k := by omega
    simp only [h1, ite_false, h2]
    have harg : ((2 * k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by push_cast; ring
    rw [harg, Real.cos_nat_mul_pi]
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    push_cast; field_simp
  · have h1 : (2 * k + 1) % 2 = 1 := by omega
    simp only [h1, ite_true]
    have harg : ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, zero_mul, zero_div]

lemma abs_Si_sub_maclaurin_le (m : ℕ) (v : ℝ) :
    |Si v - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * v ^ (2 * k + 1) /
        (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ))| ≤
      |v| ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) := by
  have h := abs_Si_sub_taylor_le (2 * m) 0 v
  have hSi0 : Si 0 = 0 := by unfold Si; simp
  rw [zero_add, hSi0, sub_zero] at h
  refine h.trans_eq' ?_
  congr 2
  have hsum : ∑ j ∈ Finset.range (2 * m), (SiDerivTaylor 0 j / ((j + 1 : ℕ) : ℝ)) * v ^ (j + 1) =
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * v ^ (2 * k + 1) /
        (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
    clear h
    induction m with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [SiDerivTaylor_zero (2 * n + 1), SiDerivTaylor_zero (2 * n)]
      have hodd : (2 * n + 1) % 2 = 1 := by omega
      have hev : (2 * n) % 2 ≠ 1 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp only [hodd, ite_true, zero_div, zero_mul, add_zero, hev, ite_false, hdiv]
      congr 1
      have hfac : (((2 * n + 1).factorial : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf1 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hfac]; push_cast; field_simp
  rw [hsum]

end ErdosC97a
