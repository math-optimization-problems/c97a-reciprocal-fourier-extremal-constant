module

public import C97a.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


@[expose] public section

open MeasureTheory FourierTransform Real Filter Topology

namespace ErdosC97a

noncomputable def gEps (ε t : ℝ) : ℝ := Real.exp (-Real.pi * ε * t ^ 2)

noncomputable def wEps (ε x : ℝ) : ℝ := (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * x ^ 2 / ε)

noncomputable def dirichletKer (y t : ℝ) : ℝ :=
  ∫ x in (-y)..y, Real.cos (2 * Real.pi * x * t)

lemma gEps_pos (ε t : ℝ) : 0 < gEps ε t := Real.exp_pos _

lemma gEps_le_one {ε : ℝ} (hε : 0 < ε) (t : ℝ) : gEps ε t ≤ 1 := by
  unfold gEps
  apply Real.exp_le_one_iff.mpr
  have hpe : 0 ≤ Real.pi * ε := (mul_pos Real.pi_pos hε).le
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  have : 0 ≤ Real.pi * ε * t ^ 2 := mul_nonneg hpe hsq
  linarith

lemma wEps_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < wEps ε x := by
  unfold wEps
  positivity

lemma integrable_gEps {ε : ℝ} (hε : 0 < ε) : Integrable (gEps ε) volume := by
  have h : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  have h1 : Integrable (fun x : ℝ => Real.exp (-(Real.pi * ε) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq h
  have heq : (fun x : ℝ => gEps ε x) = fun x : ℝ => Real.exp (-(Real.pi * ε) * x ^ 2) := by
    ext x; unfold gEps; congr 1; ring
  change Integrable (fun x : ℝ => gEps ε x) volume
  rw [heq]; exact h1

lemma integrable_wEps {ε : ℝ} (hε : 0 < ε) : Integrable (wEps ε) volume := by
  have h : 0 < Real.pi / ε := div_pos Real.pi_pos hε
  have h1 : Integrable (fun x : ℝ => Real.exp (-(Real.pi / ε) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq h
  have heq : (fun x : ℝ => wEps ε x) =
      fun x : ℝ => (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / ε) * x ^ 2) := by
    ext x; unfold wEps; congr 2; ring
  change Integrable (fun x : ℝ => wEps ε x) volume
  rw [heq]
  exact h1.const_mul _

lemma integral_wEps {ε : ℝ} (hε : 0 < ε) : ∫ x : ℝ, wEps ε x = 1 := by
  have heq : (fun x : ℝ => wEps ε x) =
      fun x : ℝ => (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / ε) * x ^ 2) := by
    ext x; unfold wEps; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian (Real.pi / ε)]
  have h1 : Real.pi / (Real.pi / ε) = ε := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [h1]
  have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp

lemma real_re_fourier_of_real (f : ℝ → ℝ) (hf : Integrable f volume) (y : ℝ) :
    (𝓕 (fun t : ℝ => (f t : ℂ)) y).re = ∫ t : ℝ, f t * Real.cos (2 * Real.pi * t * y) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hcomp : Integrable (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (f t : ℂ)) volume := by
    refine Integrable.mono' (hf.norm) ?_ ?_
    · have hmeas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
      have hexp : Continuous (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I)) := by
        fun_prop
      exact hexp.aestronglyMeasurable.mul hmeas
    · filter_upwards with t
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hsmul : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) • (f t : ℂ)) =
      (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (f t : ℂ)) := rfl
  rw [hsmul, ← Complex.reCLM_apply, ContinuousLinearMap.integral_comp_comm Complex.reCLM hcomp |>.symm]
  apply integral_congr_ae
  filter_upwards with t
  change (Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (f t : ℂ)).re =
    f t * Real.cos (2 * Real.pi * t * y)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have harg : -2 * Real.pi * t * y = -(2 * Real.pi * t * y) := by ring
  rw [harg, Real.cos_neg, mul_comm]

lemma realFourier_eq_integral_cos (G : ℝ → ℝ) (hInt : Integrable G volume) (t : ℝ) :
    realFourier G t = ∫ x : ℝ, G x * Real.cos (2 * Real.pi * x * t) :=
  real_re_fourier_of_real G hInt t

lemma abs_realFourier_le (G : ℝ → ℝ) (hInt : Integrable G volume) (t : ℝ) :
    |realFourier G t| ≤ ∫ x : ℝ, |G x| := by
  rw [realFourier_eq_integral_cos G hInt t]
  calc |∫ x : ℝ, G x * Real.cos (2 * Real.pi * x * t)|
      ≤ ∫ x : ℝ, |G x * Real.cos (2 * Real.pi * x * t)| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, |G x| := by
        apply integral_mono
        · refine hInt.abs.mono' ?_ ?_
          · have hc : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * x * t)) := by fun_prop
            exact (hInt.aestronglyMeasurable.mul hc.aestronglyMeasurable).norm
          · filter_upwards with x
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        · exact hInt.abs
        · intro x; dsimp only; rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma continuous_realFourier (G : ℝ → ℝ) (hInt : Integrable G volume) :
    Continuous (realFourier G) := by
  have hIntC : Integrable (fun x : ℝ => (G x : ℂ)) volume := by
    refine hInt.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hInt.aestronglyMeasurable) ?_
    filter_upwards with x; simp
  have h1 : Continuous (𝓕 (fun x : ℝ => (G x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hIntC
  exact Complex.continuous_re.comp h1

lemma integral_gEps_mul_cos {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ∫ t : ℝ, gEps ε t * Real.cos (2 * Real.pi * t * y) = wEps ε y := by
  have h1 := real_re_fourier_of_real (gEps ε) (integrable_gEps hε) y
  rw [← h1]
  have hfn : (fun t : ℝ => (gEps ε t : ℂ)) = fun t : ℝ => Complex.exp (-↑Real.pi * (ε : ℂ) * (t : ℂ) ^ 2) := by
    ext t; unfold gEps
    have : ((-Real.pi * ε * t ^ 2 : ℝ) : ℂ) = -↑Real.pi * (ε : ℂ) * (t : ℂ) ^ 2 := by push_cast; ring
    rw [← this, Complex.ofReal_exp]
  rw [hfn]
  have hfg := congrFun (fourier_gaussian_pi (b := (ε : ℂ)) (by simpa using hε)) y
  rw [hfg]
  have hcpow : ((ε : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt ε : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hε.le]
    norm_num
  have hexp : Complex.exp (-↑Real.pi / (ε : ℂ) * (y : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * y ^ 2 / ε) : ℝ) : ℂ) := by
    have : ((-Real.pi * y ^ 2 / ε : ℝ) : ℂ) = -↑Real.pi / (ε : ℂ) * (y : ℂ) ^ 2 := by push_cast; ring
    rw [← this, Complex.ofReal_exp]
  rw [hcpow, hexp]
  unfold wEps
  rw [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma integral_wEps_mul_cos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ x : ℝ, wEps ε x * Real.cos (2 * Real.pi * x * t) = gEps ε t := by
  have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have h := integral_gEps_mul_cos hinv t
  have heq : (fun x : ℝ => wEps ε x * Real.cos (2 * Real.pi * x * t)) =
      fun x : ℝ => (Real.sqrt ε)⁻¹ * (gEps ε⁻¹ x * Real.cos (2 * Real.pi * x * t)) := by
    ext x; unfold wEps gEps; ring_nf
  rw [heq, integral_const_mul, h]
  unfold wEps gEps
  have hsq : (Real.sqrt ε)⁻¹ * (Real.sqrt ε⁻¹)⁻¹ = 1 := by
    rw [Real.sqrt_inv, inv_inv]
    have hpos : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    field_simp
  have harg : -Real.pi * t ^ 2 / ε⁻¹ = -Real.pi * ε * t ^ 2 := by
    rw [div_inv_eq_mul]; ring
  rw [harg, ← mul_assoc, hsq, one_mul]

lemma integral_wEps_mul_sin {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    ∫ x : ℝ, wEps ε x * Real.sin (2 * Real.pi * x * t) = 0 := by
  have hodd : ∀ x : ℝ, wEps ε (-x) * Real.sin (2 * Real.pi * (-x) * t) =
      -(wEps ε x * Real.sin (2 * Real.pi * x * t)) := by
    intro x
    have hw : wEps ε (-x) = wEps ε x := by unfold wEps; ring_nf
    have hs : Real.sin (2 * Real.pi * (-x) * t) = -Real.sin (2 * Real.pi * x * t) := by
      have : 2 * Real.pi * (-x) * t = -(2 * Real.pi * x * t) := by ring
      rw [this, Real.sin_neg]
    rw [hw, hs, mul_neg]
  have hneg : ∫ x : ℝ, wEps ε (-x) * Real.sin (2 * Real.pi * (-x) * t) =
      ∫ x : ℝ, wEps ε x * Real.sin (2 * Real.pi * x * t) := by
    simpa using integral_sub_left_eq_self (fun x => wEps ε x * Real.sin (2 * Real.pi * x * t)) volume 0
  have h2 : ∫ x : ℝ, wEps ε (-x) * Real.sin (2 * Real.pi * (-x) * t) =
      -(∫ x : ℝ, wEps ε x * Real.sin (2 * Real.pi * x * t)) := by
    simp_rw [hodd]; exact integral_neg _
  linarith

lemma integral_wEps_shift_mul_cos {ε : ℝ} (hε : 0 < ε) (y t : ℝ) :
    ∫ x : ℝ, wEps ε (y - x) * Real.cos (2 * Real.pi * x * t) =
      gEps ε t * Real.cos (2 * Real.pi * y * t) := by
  have hsub : ∫ x : ℝ, wEps ε (y - x) * Real.cos (2 * Real.pi * x * t) =
      ∫ u : ℝ, wEps ε u * Real.cos (2 * Real.pi * (y - u) * t) := by
    have h1 := integral_sub_left_eq_self (fun u => wEps ε u * Real.cos (2 * Real.pi * (y - u) * t)) volume y
    simpa [sub_sub_cancel] using h1
  rw [hsub]
  have htrig : ∀ u : ℝ, wEps ε u * Real.cos (2 * Real.pi * (y - u) * t) =
      Real.cos (2 * Real.pi * y * t) * (wEps ε u * Real.cos (2 * Real.pi * u * t)) +
      Real.sin (2 * Real.pi * y * t) * (wEps ε u * Real.sin (2 * Real.pi * u * t)) := by
    intro u
    have harg : 2 * Real.pi * (y - u) * t = 2 * Real.pi * y * t - 2 * Real.pi * u * t := by ring
    rw [harg, Real.cos_sub]
    ring
  simp_rw [htrig]
  have hint1 : Integrable (fun u : ℝ => wEps ε u * Real.cos (2 * Real.pi * u * t)) volume := by
    refine Integrable.mono' (integrable_wEps hε) ?_ ?_
    · exact ((integrable_wEps hε).aestronglyMeasurable).mul (by fun_prop)
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps_pos hε u)]
      exact mul_le_of_le_one_right (wEps_pos hε u).le (Real.abs_cos_le_one _)
  have hint2 : Integrable (fun u : ℝ => wEps ε u * Real.sin (2 * Real.pi * u * t)) volume := by
    refine Integrable.mono' (integrable_wEps hε) ?_ ?_
    · exact ((integrable_wEps hε).aestronglyMeasurable).mul (by fun_prop)
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps_pos hε u)]
      exact mul_le_of_le_one_right (wEps_pos hε u).le (Real.abs_sin_le_one _)
  rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_wEps_mul_cos hε t, integral_wEps_mul_sin hε t, mul_zero, add_zero, mul_comm]

lemma dirichletKer_eq_setIntegral {y : ℝ} (hy : 0 < y) (t : ℝ) :
    dirichletKer y t = ∫ x in Set.Ioo (-y) y, Real.cos (2 * Real.pi * x * t) := by
  unfold dirichletKer
  rw [intervalIntegral.integral_of_le (by linarith : -y ≤ y),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma continuous_dirichletKer (y : ℝ) : Continuous (dirichletKer y) := by
  unfold dirichletKer
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

lemma abs_dirichletKer_le {y : ℝ} (hy : 0 < y) (t : ℝ) :
    |dirichletKer y t| ≤ 2 * y := by
  unfold dirichletKer
  have hle : -y ≤ y := by linarith
  calc |∫ x in (-y)..y, Real.cos (2 * Real.pi * x * t)|
      ≤ ∫ x in (-y)..y, |Real.cos (2 * Real.pi * x * t)| :=
        intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ _x in (-y)..y, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on hle
        · exact (Continuous.abs (by fun_prop)).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · intro x _; exact Real.abs_cos_le_one _
    _ = 2 * y := by simp; linarith

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) volume :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) volume :=
      integrable_finset_sum_aux s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma integral_dirichletKer_mul_gEps_cos {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y) (z : ℝ) :
    ∫ t : ℝ, dirichletKer y t * gEps ε t * Real.cos (2 * Real.pi * t * z) =
      ∫ x : ℝ, wEps ε (z - x) * (if |x| < y then (1 : ℝ) else 0) := by
  have hstep1 : ∀ t : ℝ, dirichletKer y t * gEps ε t * Real.cos (2 * Real.pi * t * z) =
      ∫ x in Set.Ioo (-y) y, gEps ε t * Real.cos (2 * Real.pi * t * z) * Real.cos (2 * Real.pi * x * t) := by
    intro t
    rw [dirichletKer_eq_setIntegral hy t, ← integral_mul_const, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _; ring
  simp_rw [hstep1]
  have hprod : Integrable (Function.uncurry fun t x : ℝ =>
      gEps ε t * Real.cos (2 * Real.pi * t * z) * Real.cos (2 * Real.pi * x * t))
      (volume.prod (volume.restrict (Set.Ioo (-y) y))) := by
    have hconst1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo (-y) y)) := by
      rw [integrable_const_iff]
      right
      exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hdom : Integrable (fun p : ℝ × ℝ => gEps ε p.1 * (1 : ℝ))
        (volume.prod (volume.restrict (Set.Ioo (-y) y))) :=
      (integrable_gEps hε).mul_prod hconst1
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous (fun p : ℝ × ℝ =>
          gEps ε p.1 * Real.cos (2 * Real.pi * p.1 * z) * Real.cos (2 * Real.pi * p.2 * p.1)) := by
        unfold gEps; fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards with p
      rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gEps_pos ε p.1), mul_one]
      have h1 : gEps ε p.1 * |Real.cos (2 * Real.pi * p.1 * z)| ≤ gEps ε p.1 :=
        mul_le_of_le_one_right (gEps_pos ε p.1).le (Real.abs_cos_le_one _)
      have h2 : gEps ε p.1 * |Real.cos (2 * Real.pi * p.1 * z)| * |Real.cos (2 * Real.pi * p.2 * p.1)| ≤
          gEps ε p.1 * |Real.cos (2 * Real.pi * p.1 * z)| :=
        mul_le_of_le_one_right (mul_nonneg (gEps_pos ε p.1).le (abs_nonneg _)) (Real.abs_cos_le_one _)
      exact h2.trans h1
  rw [integral_integral_swap hprod]
  have hinner : ∀ x : ℝ,
      ∫ t : ℝ, gEps ε t * Real.cos (2 * Real.pi * t * z) * Real.cos (2 * Real.pi * x * t) =
        (wEps ε (z - x) + wEps ε (z + x)) / 2 := by
    intro x
    have htrig : ∀ t : ℝ,
        gEps ε t * Real.cos (2 * Real.pi * t * z) * Real.cos (2 * Real.pi * x * t) =
          (1 / 2 : ℝ) * (gEps ε t * Real.cos (2 * Real.pi * t * (z - x))) +
          (1 / 2 : ℝ) * (gEps ε t * Real.cos (2 * Real.pi * t * (z + x))) := by
      intro t
      have h1 : Real.cos (2 * Real.pi * t * (z - x)) + Real.cos (2 * Real.pi * t * (z + x)) =
          2 * Real.cos (2 * Real.pi * t * z) * Real.cos (2 * Real.pi * x * t) := by
        have ha : 2 * Real.pi * t * (z - x) = 2 * Real.pi * t * z - 2 * Real.pi * x * t := by ring
        have hb : 2 * Real.pi * t * (z + x) = 2 * Real.pi * t * z + 2 * Real.pi * x * t := by ring
        rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
      have h2 := congrArg (fun u => (1 / 2 : ℝ) * gEps ε t * u) h1
      linarith
    simp_rw [htrig]
    have hint : ∀ c : ℝ, Integrable (fun t : ℝ => gEps ε t * Real.cos (2 * Real.pi * t * c)) volume := by
      intro c
      refine (integrable_gEps hε).mono' (((integrable_gEps hε).aestronglyMeasurable).mul (by fun_prop)) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps_pos ε t)]
      exact mul_le_of_le_one_right (gEps_pos ε t).le (Real.abs_cos_le_one _)
    rw [integral_add ((hint _).const_mul _) ((hint _).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_gEps_mul_cos hε (z - x), integral_gEps_mul_cos hε (z + x)]
    ring
  simp_rw [hinner]
  have hsym : ∫ x in Set.Ioo (-y) y, wEps ε (z + x) = ∫ x in Set.Ioo (-y) y, wEps ε (z - x) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hneg := intervalIntegral.integral_comp_neg (a := -y) (b := y) (fun x => wEps ε (z + x))
    simpa [sub_eq_add_neg] using hneg.symm
  have hint_sub : IntegrableOn (fun x => wEps ε (z - x)) (Set.Ioo (-y) y) volume := by
    have hcont : Continuous (fun x => wEps ε (z - x)) := by unfold wEps; fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_add : IntegrableOn (fun x => wEps ε (z + x)) (Set.Ioo (-y) y) volume := by
    have hcont : Continuous (fun x => wEps ε (z + x)) := by unfold wEps; fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hhalf : ∫ x in Set.Ioo (-y) y, (wEps ε (z - x) + wEps ε (z + x)) / 2 =
      ∫ x in Set.Ioo (-y) y, wEps ε (z - x) := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add hint_sub hint_add, hsym]
    ring
  rw [hhalf]
  have hset : Set.Ioo (-y) y = {x : ℝ | |x| < y} := by
    ext x; simp [abs_lt]
  rw [hset, ← integral_indicator (measurableSet_lt continuous_abs.measurable measurable_const)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : |x| < y <;> simp [Set.indicator, hx]

lemma integral_psiEff_mul_gEps_cos {ε : ℝ} (hε : 0 < ε) (ψEff : ℝ → ℝ)
    (hψEff : Integrable ψEff volume) (z : ℝ) :
    ∫ t : ℝ, ψEff t * gEps ε t * Real.cos (2 * Real.pi * t * z) =
      ∫ x : ℝ, wEps ε (z - x) * (∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) := by
  have hstep : ∀ t : ℝ, ψEff t * gEps ε t * Real.cos (2 * Real.pi * t * z) =
      ∫ x : ℝ, ψEff t * (wEps ε (z - x) * Real.cos (2 * Real.pi * x * t)) := by
    intro t
    rw [integral_const_mul, integral_wEps_shift_mul_cos hε z t]
    ring
  simp_rw [hstep]
  have hwshift : Integrable (fun x : ℝ => wEps ε (z - x)) volume :=
    (integrable_wEps hε).comp_sub_left z
  have hprod : Integrable (Function.uncurry fun t x : ℝ =>
      ψEff t * (wEps ε (z - x) * Real.cos (2 * Real.pi * x * t))) (volume.prod volume) := by
    refine (hψEff.norm.mul_prod hwshift).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ψEff p.1) (volume.prod volume) :=
        hψEff.aestronglyMeasurable.comp_fst
      have hm2 : Continuous (fun p : ℝ × ℝ => wEps ε (z - p.2) * Real.cos (2 * Real.pi * p.2 * p.1)) := by
        unfold wEps; fun_prop
      exact hm1.mul hm2.aestronglyMeasurable
    · filter_upwards with p
      rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wEps_pos hε (z - p.2))]
      have h1 : wEps ε (z - p.2) * |Real.cos (2 * Real.pi * p.2 * p.1)| ≤ wEps ε (z - p.2) :=
        mul_le_of_le_one_right (wEps_pos hε (z - p.2)).le (Real.abs_cos_le_one _)
      calc |ψEff p.1| * (wEps ε (z - p.2) * |Real.cos (2 * Real.pi * p.2 * p.1)|)
          ≤ |ψEff p.1| * wEps ε (z - p.2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = ‖ψEff p.1‖ * wEps ε (z - p.2) := by rw [Real.norm_eq_abs]
  rw [integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

lemma approx_identity_wEps (G : ℝ → ℝ) (hCont : Continuous G) (hInt : Integrable G volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, |(∫ y : ℝ, G y * wEps ε y) - G 0| < η := by
  have hcont0 : ContinuousAt G 0 := hCont.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδpos, hδ⟩ := hcont0 (η / 3) (by linarith)
  have htail_int : ∀ ε : ℝ, 0 < ε →
      ∫ y in {y : ℝ | δ ≤ |y|}, wEps ε y ≤ 4 * ε / (Real.pi * δ ^ 2) := by
    intro ε hε
    have hbound : ∀ y : ℝ, δ ≤ |y| →
        wEps ε y ≤ Real.exp (-Real.pi * δ ^ 2 / (2 * ε)) *
          ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) := by
      intro y hy
      unfold wEps
      have hsq : δ ^ 2 ≤ y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      have h1 : -Real.pi * y ^ 2 / ε ≤ -Real.pi * δ ^ 2 / (2 * ε) + (-Real.pi * y ^ 2 / (2 * ε)) := by
        have hdiff : -Real.pi * y ^ 2 / ε - (-Real.pi * δ ^ 2 / (2 * ε) + (-Real.pi * y ^ 2 / (2 * ε))) =
            -(Real.pi * (y ^ 2 - δ ^ 2) / (2 * ε)) := by field_simp; ring
        have hdiv : 0 ≤ Real.pi * (y ^ 2 - δ ^ 2) / (2 * ε) := by
          apply div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
        linarith
      calc (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / ε)
          ≤ (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * δ ^ 2 / (2 * ε) + (-Real.pi * y ^ 2 / (2 * ε))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (inv_nonneg.mpr (Real.sqrt_nonneg ε))
        _ = Real.exp (-Real.pi * δ ^ 2 / (2 * ε)) *
              ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) := by
            rw [Real.exp_add]; ring
    have hg2 : Integrable (fun y : ℝ => (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) volume := by
      have hpos : 0 < Real.pi / (2 * ε) := div_pos Real.pi_pos (by linarith)
      have heq : (fun y : ℝ => (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) =
          fun y : ℝ => (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / (2 * ε)) * y ^ 2) := by
        ext y; congr 2; ring
      rw [heq]; exact (integrable_exp_neg_mul_sq hpos).const_mul _
    have hcalc : ∫ y : ℝ, (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε)) = Real.sqrt 2 := by
      have heq : (fun y : ℝ => (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) =
          fun y : ℝ => (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / (2 * ε)) * y ^ 2) := by
        ext y; congr 2; ring
      rw [heq, integral_const_mul, integral_gaussian (Real.pi / (2 * ε))]
      have h1 : Real.pi / (Real.pi / (2 * ε)) = 2 * ε := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      field_simp
    have hmono : ∫ y in {y : ℝ | δ ≤ |y|}, wEps ε y ≤
        ∫ y in {y : ℝ | δ ≤ |y|}, Real.exp (-Real.pi * δ ^ 2 / (2 * ε)) *
          ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) := by
      apply setIntegral_mono_on (integrable_wEps hε).integrableOn (hg2.const_mul _).integrableOn
        (measurableSet_le measurable_const continuous_abs.measurable)
      intro y hy; exact hbound y hy
    have hle_full : ∫ y in {y : ℝ | δ ≤ |y|}, Real.exp (-Real.pi * δ ^ 2 / (2 * ε)) *
          ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) ≤
        ∫ y : ℝ, Real.exp (-Real.pi * δ ^ 2 / (2 * ε)) *
          ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / (2 * ε))) := by
      apply setIntegral_le_integral (hg2.const_mul _)
      filter_upwards with y; positivity
    have hu_pos : 0 < Real.pi * δ ^ 2 / (2 * ε) := by positivity
    have hexp1 : Real.exp (-Real.pi * δ ^ 2 / (2 * ε)) ≤ 2 * ε / (Real.pi * δ ^ 2) := by
      have h1 : 1 + Real.pi * δ ^ 2 / (2 * ε) ≤ Real.exp (Real.pi * δ ^ 2 / (2 * ε)) := by
        linarith [Real.add_one_le_exp (Real.pi * δ ^ 2 / (2 * ε))]
      have h2 : Real.pi * δ ^ 2 / (2 * ε) ≤ Real.exp (Real.pi * δ ^ 2 / (2 * ε)) := by linarith
      have h3 : -Real.pi * δ ^ 2 / (2 * ε) = -(Real.pi * δ ^ 2 / (2 * ε)) := by ring
      rw [h3, Real.exp_neg]
      calc (Real.exp (Real.pi * δ ^ 2 / (2 * ε)))⁻¹
          ≤ (Real.pi * δ ^ 2 / (2 * ε))⁻¹ := inv_anti₀ hu_pos h2
        _ = 2 * ε / (Real.pi * δ ^ 2) := by field_simp
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    calc ∫ y in {y : ℝ | δ ≤ |y|}, wEps ε y
        ≤ Real.exp (-Real.pi * δ ^ 2 / (2 * ε)) * Real.sqrt 2 := by
          have := hmono.trans hle_full
          rwa [integral_const_mul, hcalc] at this
      _ ≤ (2 * ε / (Real.pi * δ ^ 2)) * 2 :=
          mul_le_mul hexp1 hsqrt2 (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * ε / (Real.pi * δ ^ 2) := by ring
  have htail_sup : ∀ ε : ℝ, 0 < ε → ∀ y : ℝ, δ ≤ |y| →
      wEps ε y ≤ Real.sqrt ε / (Real.pi * δ ^ 2) := by
    intro ε hε y hy
    unfold wEps
    have hsq : δ ^ 2 ≤ y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
    have hu_pos : 0 < Real.pi * δ ^ 2 / ε := by positivity
    have hexp : Real.exp (-Real.pi * y ^ 2 / ε) ≤ ε / (Real.pi * δ ^ 2) := by
      have hle1 : -Real.pi * y ^ 2 / ε ≤ -(Real.pi * δ ^ 2 / ε) := by
        have hdiff : -Real.pi * y ^ 2 / ε - -(Real.pi * δ ^ 2 / ε) =
            -(Real.pi * (y ^ 2 - δ ^ 2) / ε) := by field_simp; ring
        have hdiv : 0 ≤ Real.pi * (y ^ 2 - δ ^ 2) / ε :=
          div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hε.le
        linarith
      have h1 : Real.pi * δ ^ 2 / ε ≤ Real.exp (Real.pi * δ ^ 2 / ε) := by
        linarith [Real.add_one_le_exp (Real.pi * δ ^ 2 / ε)]
      calc Real.exp (-Real.pi * y ^ 2 / ε)
          ≤ Real.exp (-(Real.pi * δ ^ 2 / ε)) := Real.exp_le_exp.mpr hle1
        _ = (Real.exp (Real.pi * δ ^ 2 / ε))⁻¹ := Real.exp_neg _
        _ ≤ (Real.pi * δ ^ 2 / ε)⁻¹ := inv_anti₀ hu_pos h1
        _ = ε / (Real.pi * δ ^ 2) := by field_simp
    calc (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * y ^ 2 / ε)
        ≤ (Real.sqrt ε)⁻¹ * (ε / (Real.pi * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg ε))
      _ = Real.sqrt ε / (Real.pi * δ ^ 2) := by
          have hsqe : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
          have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          field_simp
          exact (Real.sq_sqrt hε.le).symm
  let M1 : ℝ := (∫ y : ℝ, |G y|) + 1
  let M2 : ℝ := |G 0| + 1
  have hM1 : 0 < M1 := by
    have : 0 ≤ ∫ y : ℝ, |G y| := integral_nonneg (fun _ => abs_nonneg _)
    linarith
  have hM2 : 0 < M2 := by linarith [abs_nonneg (G 0)]
  let r1 : ℝ := (η / 3) * (Real.pi * δ ^ 2) / M1
  let ε : ℝ := min (r1 ^ 2 / 4) ((η / 3) * (Real.pi * δ ^ 2) / (5 * M2))
  have hε : 0 < ε := by
    have hr1 : 0 < r1 := by positivity
    apply lt_min <;> positivity
  refine ⟨ε, hε, ?_⟩
  have hGw_int : Integrable (fun y : ℝ => G y * wEps ε y) volume := by
    refine (hInt.abs.const_mul (Real.sqrt ε)⁻¹).mono' ?_ ?_
    · exact hInt.aestronglyMeasurable.mul (integrable_wEps hε).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps_pos hε y)]
      have hle : wEps ε y ≤ (Real.sqrt ε)⁻¹ := by
        unfold wEps
        have hex : Real.exp (-Real.pi * y ^ 2 / ε) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hnn : 0 ≤ Real.pi * y ^ 2 / ε := by positivity
          have hneg : -Real.pi * y ^ 2 / ε = -(Real.pi * y ^ 2 / ε) := by ring
          linarith
        nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg ε)]
      have h1 : |G y| * wEps ε y ≤ |G y| * (Real.sqrt ε)⁻¹ :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      linarith
  have hsub_int : Integrable (fun y : ℝ => (G y - G 0) * wEps ε y) volume := by
    have heq : (fun y : ℝ => (G y - G 0) * wEps ε y) =
        fun y : ℝ => G y * wEps ε y - G 0 * wEps ε y := by ext y; ring
    rw [heq]; exact hGw_int.sub ((integrable_wEps hε).const_mul _)
  have hdiff : (∫ y : ℝ, G y * wEps ε y) - G 0 = ∫ y : ℝ, (G y - G 0) * wEps ε y := by
    have heq : (fun y : ℝ => (G y - G 0) * wEps ε y) =
        fun y : ℝ => G y * wEps ε y - G 0 * wEps ε y := by ext y; ring
    rw [heq, integral_sub hGw_int ((integrable_wEps hε).const_mul _),
        integral_const_mul, integral_wEps hε, mul_one]
  rw [hdiff]
  let S : Set ℝ := {y : ℝ | |y| < δ}
  have hSm : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
  have hSc : Sᶜ = {y : ℝ | δ ≤ |y|} := by ext y; simp [S]
  have hsplit := integral_add_compl hSm hsub_int
  rw [← hsplit]
  have h1 : |∫ y in S, (G y - G 0) * wEps ε y| ≤ η / 3 := by
    calc |∫ y in S, (G y - G 0) * wEps ε y|
        ≤ ∫ y in S, |(G y - G 0) * wEps ε y| := abs_integral_le_integral_abs
      _ ≤ ∫ y in S, (η / 3) * wEps ε y := by
          apply setIntegral_mono_on hsub_int.abs.integrableOn ((integrable_wEps hε).const_mul _).integrableOn hSm
          intro y hy
          rw [abs_mul, abs_of_pos (wEps_pos hε y)]
          have hy' : dist y 0 < δ := by simpa [Real.dist_eq, S] using hy
          have hGy : |G y - G 0| < η / 3 := by simpa [Real.dist_eq] using hδ hy'
          exact mul_le_mul_of_nonneg_right hGy.le (wEps_pos hε y).le
      _ ≤ ∫ y : ℝ, (η / 3) * wEps ε y := by
          apply setIntegral_le_integral ((integrable_wEps hε).const_mul _)
          filter_upwards with y; exact mul_nonneg (by linarith) (wEps_pos hε y).le
      _ = η / 3 := by rw [integral_const_mul, integral_wEps hε, mul_one]
  have h2 : |∫ y in Sᶜ, (G y - G 0) * wEps ε y| < 2 * η / 3 := by
    have htri : ∀ y ∈ Sᶜ, |(G y - G 0) * wEps ε y| ≤
        (Real.sqrt ε / (Real.pi * δ ^ 2)) * |G y| + |G 0| * wEps ε y := by
      intro y hy
      rw [hSc] at hy
      rw [abs_mul, abs_of_pos (wEps_pos hε y)]
      have hab : |G y - G 0| ≤ |G y| + |G 0| := abs_sub _ _
      have hw := htail_sup ε hε y hy
      have h1a : |G y| * wEps ε y ≤ (Real.sqrt ε / (Real.pi * δ ^ 2)) * |G y| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      nlinarith [wEps_pos hε y]
    have hdom_int : Integrable (fun y : ℝ =>
        (Real.sqrt ε / (Real.pi * δ ^ 2)) * |G y| + |G 0| * wEps ε y) volume :=
      (hInt.abs.const_mul _).add ((integrable_wEps hε).const_mul _)
    have hG_sc : ∫ y in Sᶜ, (Real.sqrt ε / (Real.pi * δ ^ 2)) * |G y| ≤
        (Real.sqrt ε / (Real.pi * δ ^ 2)) * (∫ y : ℝ, |G y|) := by
      rw [← integral_const_mul]
      apply setIntegral_le_integral (hInt.abs.const_mul _)
      filter_upwards with y; positivity
    have hW_sc : ∫ y in Sᶜ, |G 0| * wEps ε y ≤ |G 0| * (4 * ε / (Real.pi * δ ^ 2)) := by
      rw [integral_const_mul, hSc]
      exact mul_le_mul_of_nonneg_left (htail_int ε hε) (abs_nonneg _)
    have hle_sc : |∫ y in Sᶜ, (G y - G 0) * wEps ε y| ≤
        (Real.sqrt ε / (Real.pi * δ ^ 2)) * (∫ y : ℝ, |G y|) +
        |G 0| * (4 * ε / (Real.pi * δ ^ 2)) := by
      calc |∫ y in Sᶜ, (G y - G 0) * wEps ε y|
          ≤ ∫ y in Sᶜ, |(G y - G 0) * wEps ε y| := abs_integral_le_integral_abs
        _ ≤ ∫ y in Sᶜ, ((Real.sqrt ε / (Real.pi * δ ^ 2)) * |G y| + |G 0| * wEps ε y) := by
            apply setIntegral_mono_on hsub_int.abs.integrableOn hdom_int.integrableOn hSm.compl
            exact htri
        _ = (∫ y in Sᶜ, (Real.sqrt ε / (Real.pi * δ ^ 2)) * |G y|) +
            (∫ y in Sᶜ, |G 0| * wEps ε y) :=
            integral_add (hInt.abs.const_mul _).integrableOn ((integrable_wEps hε).const_mul _).integrableOn
        _ ≤ (Real.sqrt ε / (Real.pi * δ ^ 2)) * (∫ y : ℝ, |G y|) +
            |G 0| * (4 * ε / (Real.pi * δ ^ 2)) := add_le_add hG_sc hW_sc
    have hterm1 : (Real.sqrt ε / (Real.pi * δ ^ 2)) * (∫ y : ℝ, |G y|) < η / 3 := by
      have hε1 : ε ≤ r1 ^ 2 / 4 := min_le_left _ _
      have hr1_pos : 0 < r1 := by positivity
      have hsq : Real.sqrt ε ≤ r1 / 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, ?_⟩
        nlinarith
      have hGint_le : ∫ y : ℝ, |G y| ≤ M1 := by simp [M1]
      have hGint_nn : 0 ≤ ∫ y : ℝ, |G y| := integral_nonneg (fun _ => abs_nonneg _)
      have hpi_d : 0 < Real.pi * δ ^ 2 := by positivity
      have h1b : (Real.sqrt ε / (Real.pi * δ ^ 2)) * (∫ y : ℝ, |G y|) ≤
          ((r1 / 2) / (Real.pi * δ ^ 2)) * M1 :=
        mul_le_mul (div_le_div_of_nonneg_right hsq hpi_d.le) hGint_le hGint_nn (by positivity)
      have h1c : ((r1 / 2) / (Real.pi * δ ^ 2)) * M1 = η / 6 := by
        dsimp only [r1]; field_simp; ring
      linarith
    have hterm2 : |G 0| * (4 * ε / (Real.pi * δ ^ 2)) < η / 3 := by
      have hε2 : ε ≤ (η / 3) * (Real.pi * δ ^ 2) / (5 * M2) := min_le_right _ _
      have hpi_d : 0 < Real.pi * δ ^ 2 := by positivity
      have h2a : |G 0| * (4 * ε / (Real.pi * δ ^ 2)) ≤
          M2 * (4 * ((η / 3) * (Real.pi * δ ^ 2) / (5 * M2)) / (Real.pi * δ ^ 2)) := by
        have hG0le : |G 0| ≤ M2 := by simp [M2]
        have hfrac : 4 * ε / (Real.pi * δ ^ 2) ≤
            4 * ((η / 3) * (Real.pi * δ ^ 2) / (5 * M2)) / (Real.pi * δ ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) hpi_d.le
        exact mul_le_mul hG0le hfrac (by positivity) hM2.le
      have h2b : M2 * (4 * ((η / 3) * (Real.pi * δ ^ 2) / (5 * M2)) / (Real.pi * δ ^ 2)) =
          4 * η / 15 := by
        field_simp; ring
      linarith
    linarith
  have htri_tot : |(∫ x in S, (G x - G 0) * wEps ε x) + (∫ x in Sᶜ, (G x - G 0) * wEps ε x)| ≤
      |∫ x in S, (G x - G 0) * wEps ε x| + |∫ x in Sᶜ, (G x - G 0) * wEps ε x| :=
    abs_add_le _ _
  linarith

theorem dual_bound_of_sup_le
    {n : ℕ} {y a : Fin n → ℝ} {ψ ψEff : ℝ → ℝ} {B : ℝ}
    (_hB : 0 ≤ B)
    (hy : ∀ k, 0 < y k)
    (hψ_meas : AEStronglyMeasurable ψ volume)
    (hψ_one : ∀ t, |t| < 1 → ψ t = 1)
    (hψ_lo : ∀ t, -3 ≤ ψ t)
    (hψ_hi : ∀ t, ψ t ≤ 1)
    (hψEff_int : Integrable ψEff volume)
    (hψ_decomp : ∀ t, ψ t = ψEff t + ∑ k : Fin n, a k * dirichletKer (y k) t)
    (hh_sup : ∀ᵐ x ∂volume,
      |(∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) +
        ∑ k : Fin n, a k * (if |x| < y k then (1 : ℝ) else 0)| ≤ B)
    (G : ℝ → ℝ)
    (hCont : Continuous G)
    (hInt : Integrable G volume)
    (hTail : IntegrableOn (fun t => max (realFourier G t) 0) {t : ℝ | 1 < |t|} volume) :
    G 0 - 4 * ∫ t in {t : ℝ | 1 < |t|}, max (realFourier G t) 0 ≤ B * ∫ x, |G x| := by
  let h : ℝ → ℝ := fun x =>
    (∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) +
      ∑ k : Fin n, a k * (if |x| < y k then (1 : ℝ) else 0)
  have hψ_abs : ∀ t, |ψ t| ≤ 3 := by
    intro t; rw [abs_le]; constructor <;> linarith [hψ_lo t, hψ_hi t]
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨ε, hε, happrox⟩ := approx_identity_wEps G hCont hInt hη
  have hG0_le : G 0 ≤ (∫ z : ℝ, G z * wEps ε z) + η := by
    have := (abs_sub_le_iff.mp happrox.le).2; linarith
  have hLHS_fub : ∫ z : ℝ, G z * wEps ε z = ∫ t : ℝ, realFourier G t * gEps ε t := by
    have hstep : ∀ z : ℝ, G z * wEps ε z =
        ∫ t : ℝ, G z * gEps ε t * Real.cos (2 * Real.pi * t * z) := by
      intro z
      rw [← integral_gEps_mul_cos hε z, ← integral_const_mul]
      apply integral_congr_ae; filter_upwards with t; ring
    simp_rw [hstep]
    have hprod : Integrable (Function.uncurry fun z t : ℝ =>
        G z * gEps ε t * Real.cos (2 * Real.pi * t * z)) (volume.prod volume) := by
      refine (hInt.norm.mul_prod (integrable_gEps hε)).mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1) (volume.prod volume) :=
          hInt.aestronglyMeasurable.comp_fst
        have hm2 : Continuous (fun p : ℝ × ℝ => gEps ε p.2 * Real.cos (2 * Real.pi * p.2 * p.1)) := by
          unfold gEps; fun_prop
        have : (fun p : ℝ × ℝ => G p.1 * gEps ε p.2 * Real.cos (2 * Real.pi * p.2 * p.1)) =
            fun p : ℝ × ℝ => G p.1 * (gEps ε p.2 * Real.cos (2 * Real.pi * p.2 * p.1)) := by
          ext p; ring
        rw [Function.uncurry_def, this]
        exact hm1.mul hm2.aestronglyMeasurable
      · filter_upwards with p
        rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gEps_pos ε p.2)]
        have hle := mul_le_of_le_one_right
          (mul_nonneg (abs_nonneg (G p.1)) (gEps_pos ε p.2).le) (Real.abs_cos_le_one (2 * Real.pi * p.2 * p.1))
        simpa [Real.norm_eq_abs] using hle
    rw [integral_integral_swap hprod]
    apply integral_congr_ae
    filter_upwards with t
    rw [realFourier_eq_integral_cos G hInt t, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    have hc : Real.cos (2 * Real.pi * t * z) = Real.cos (2 * Real.pi * z * t) := by ring_nf
    rw [hc]; ring
  let C_G : ℝ := ∫ x : ℝ, |G x|
  have hCG_nn : 0 ≤ C_G := integral_nonneg (fun _ => abs_nonneg _)
  have hint_Fg : Integrable (fun t : ℝ => realFourier G t * gEps ε t) volume := by
    refine ((integrable_gEps hε).const_mul C_G).mono' ?_ ?_
    · exact (continuous_realFourier G hInt).aestronglyMeasurable.mul (integrable_gEps hε).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps_pos ε t)]
      exact mul_le_mul_of_nonneg_right (abs_realFourier_le G hInt t) (gEps_pos ε t).le
  have hint_pFg : Integrable (fun t : ℝ => ψ t * realFourier G t * gEps ε t) volume := by
    refine ((integrable_gEps hε).const_mul (3 * C_G)).mono' ?_ ?_
    · exact (hψ_meas.mul (continuous_realFourier G hInt).aestronglyMeasurable).mul
        (integrable_gEps hε).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gEps_pos ε t)]
      have h1 : |ψ t| * |realFourier G t| ≤ 3 * C_G :=
        mul_le_mul (hψ_abs t) (abs_realFourier_le G hInt t) (abs_nonneg _) (by norm_num)
      exact mul_le_mul_of_nonneg_right h1 (gEps_pos ε t).le
  have hint_1mpFg : Integrable (fun t : ℝ => (1 - ψ t) * realFourier G t * gEps ε t) volume := by
    have heq : (fun t : ℝ => (1 - ψ t) * realFourier G t * gEps ε t) =
        fun t : ℝ => realFourier G t * gEps ε t - ψ t * realFourier G t * gEps ε t := by
      ext t; ring
    rw [heq]; exact hint_Fg.sub hint_pFg
  have hsplit_t : ∫ t : ℝ, realFourier G t * gEps ε t =
      (∫ t : ℝ, ψ t * realFourier G t * gEps ε t) +
      (∫ t : ℝ, (1 - ψ t) * realFourier G t * gEps ε t) := by
    rw [← integral_add hint_pFg hint_1mpFg]
    apply integral_congr_ae; filter_upwards with t; ring
  have htail_le : ∫ t : ℝ, (1 - ψ t) * realFourier G t * gEps ε t ≤
      4 * ∫ t in {t : ℝ | 1 < |t|}, max (realFourier G t) 0 := by
    let Tset : Set ℝ := {t : ℝ | 1 < |t|}
    have hTm : MeasurableSet Tset := measurableSet_lt measurable_const continuous_abs.measurable
    have hInd_int : Integrable (Tset.indicator fun t => 4 * max (realFourier G t) 0) volume :=
      (integrable_indicator_iff hTm).mpr (hTail.const_mul 4)
    have hae : ∀ᵐ t ∂volume, (1 - ψ t) * realFourier G t * gEps ε t ≤
        Tset.indicator (fun t => 4 * max (realFourier G t) 0) t := by
      have hnull : ({(1 : ℝ), -1} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite ({(1 : ℝ), -1} : Set ℝ)).measure_zero volume
      filter_upwards [hnull] with t ht
      have hne1 : t ≠ 1 := fun h => ht (by simp [h])
      have hnem1 : t ≠ -1 := fun h => ht (by simp [h])
      have habs_ne : |t| ≠ 1 := by
        intro h
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h1 | h2
        · exact hne1 h1
        · exact hnem1 h2
      rcases lt_or_gt_of_ne habs_ne with hlt | hgt
      · have hnot : t ∉ Tset := by simp [Tset]; linarith
        rw [Set.indicator_of_notMem hnot, hψ_one t hlt]
        ring_nf; exact le_refl 0
      · have hmem : t ∈ Tset := hgt
        rw [Set.indicator_of_mem hmem]
        have h1mp_nn : 0 ≤ 1 - ψ t := by linarith [hψ_hi t]
        have h1mp_le : 1 - ψ t ≤ 4 := by linarith [hψ_lo t]
        have hg_nn : 0 ≤ gEps ε t := (gEps_pos ε t).le
        have hg_le : gEps ε t ≤ 1 := gEps_le_one hε t
        by_cases hF : 0 ≤ realFourier G t
        · rw [max_eq_left hF]
          have hprod_le : (1 - ψ t) * gEps ε t ≤ 4 := by nlinarith
          have : (1 - ψ t) * realFourier G t * gEps ε t = ((1 - ψ t) * gEps ε t) * realFourier G t := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hprod_le hF
        · have hFlt : realFourier G t < 0 := lt_of_not_ge hF
          rw [max_eq_right hFlt.le, mul_zero]
          have h1 : (1 - ψ t) * realFourier G t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1mp_nn hFlt.le
          exact mul_nonpos_of_nonpos_of_nonneg h1 hg_nn
    calc ∫ t : ℝ, (1 - ψ t) * realFourier G t * gEps ε t
        ≤ ∫ t : ℝ, Tset.indicator (fun t => 4 * max (realFourier G t) 0) t :=
          integral_mono_ae hint_1mpFg hInd_int hae
      _ = ∫ t in Tset, 4 * max (realFourier G t) 0 := integral_indicator hTm
      _ = 4 * ∫ t in Tset, max (realFourier G t) 0 := integral_const_mul _ _
  let K : ℝ → ℝ := fun z => ∫ t : ℝ, ψ t * gEps ε t * Real.cos (2 * Real.pi * t * z)
  have hRHS_fub : ∫ t : ℝ, ψ t * realFourier G t * gEps ε t = ∫ z : ℝ, G z * K z := by
    have hprod : Integrable (Function.uncurry fun t z : ℝ =>
        ψ t * gEps ε t * G z * Real.cos (2 * Real.pi * z * t)) (volume.prod volume) := by
      refine (((integrable_gEps hε).const_mul 3).mul_prod hInt.norm).mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ p.1) (volume.prod volume) :=
          hψ_meas.comp_fst
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.2) (volume.prod volume) :=
          hInt.aestronglyMeasurable.comp_snd
        have hm3 : Continuous (fun p : ℝ × ℝ => gEps ε p.1 * Real.cos (2 * Real.pi * p.2 * p.1)) := by
          unfold gEps; fun_prop
        have : (fun p : ℝ × ℝ => ψ p.1 * gEps ε p.1 * G p.2 * Real.cos (2 * Real.pi * p.2 * p.1)) =
            fun p : ℝ × ℝ => (ψ p.1 * G p.2) * (gEps ε p.1 * Real.cos (2 * Real.pi * p.2 * p.1)) := by
          ext p; ring
        rw [Function.uncurry_def, this]
        exact (hm1.mul hm2).mul hm3.aestronglyMeasurable
      · filter_upwards with p
        rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gEps_pos ε p.1)]
        have h1 : |ψ p.1| * gEps ε p.1 ≤ 3 * gEps ε p.1 :=
          mul_le_mul_of_nonneg_right (hψ_abs p.1) (gEps_pos ε p.1).le
        have h2 : |ψ p.1| * gEps ε p.1 * |G p.2| ≤ 3 * gEps ε p.1 * |G p.2| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have h3 : |ψ p.1| * gEps ε p.1 * |G p.2| * |Real.cos (2 * Real.pi * p.2 * p.1)| ≤
            |ψ p.1| * gEps ε p.1 * |G p.2| :=
          mul_le_of_le_one_right (mul_nonneg (mul_nonneg (abs_nonneg _) (gEps_pos ε p.1).le) (abs_nonneg _))
            (Real.abs_cos_le_one _)
        simpa [Real.norm_eq_abs] using h3.trans h2
    have hstep1 : ∫ t : ℝ, ψ t * realFourier G t * gEps ε t =
        ∫ t : ℝ, ∫ z : ℝ, ψ t * gEps ε t * G z * Real.cos (2 * Real.pi * z * t) := by
      apply integral_congr_ae; filter_upwards with t
      rw [realFourier_eq_integral_cos G hInt t, mul_right_comm, ← integral_const_mul]
      apply integral_congr_ae; filter_upwards with z; ring
    rw [hstep1, integral_integral_swap hprod]
    apply integral_congr_ae; filter_upwards with z
    dsimp only [K]
    rw [← integral_const_mul]
    apply integral_congr_ae; filter_upwards with t
    have hc : Real.cos (2 * Real.pi * z * t) = Real.cos (2 * Real.pi * t * z) := by ring_nf
    rw [hc]; ring
  have hK_le : ∀ z : ℝ, |K z| ≤ B := by
    intro z
    have hwshift : Integrable (fun x : ℝ => wEps ε (z - x)) volume :=
      (integrable_wEps hε).comp_sub_left z
    have hK_eq : K z = ∫ x : ℝ, wEps ε (z - x) * h x := by
      dsimp only [K]
      have hdecomp : ∀ t : ℝ, ψ t * gEps ε t * Real.cos (2 * Real.pi * t * z) =
          ψEff t * gEps ε t * Real.cos (2 * Real.pi * t * z) +
          ∑ k : Fin n, a k * (dirichletKer (y k) t * gEps ε t * Real.cos (2 * Real.pi * t * z)) := by
        intro t
        rw [hψ_decomp t, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1; apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hdecomp]
      have hint_eff : Integrable (fun t : ℝ => ψEff t * gEps ε t * Real.cos (2 * Real.pi * t * z)) volume := by
        refine hψEff_int.norm.mono' ?_ ?_
        · exact (hψEff_int.aestronglyMeasurable.mul (integrable_gEps hε).aestronglyMeasurable).mul (by fun_prop)
        · filter_upwards with t
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gEps_pos ε t)]
          have h1 : |ψEff t| * gEps ε t ≤ |ψEff t| :=
            mul_le_of_le_one_right (abs_nonneg _) (gEps_le_one hε t)
          have h2 : |ψEff t| * gEps ε t * |Real.cos (2 * Real.pi * t * z)| ≤ |ψEff t| * gEps ε t :=
            mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (gEps_pos ε t).le) (Real.abs_cos_le_one _)
          simpa [Real.norm_eq_abs] using h2.trans h1
      have hint_dir : ∀ k : Fin n, Integrable (fun t : ℝ =>
          a k * (dirichletKer (y k) t * gEps ε t * Real.cos (2 * Real.pi * t * z))) volume := by
        intro k
        refine ((integrable_gEps hε).const_mul (|a k| * (2 * y k))).mono' ?_ ?_
        · exact ((((continuous_dirichletKer (y k)).aestronglyMeasurable.mul
            (integrable_gEps hε).aestronglyMeasurable).mul (by fun_prop))).const_mul _
        · filter_upwards with t
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gEps_pos ε t)]
          have h1 : |dirichletKer (y k) t| * gEps ε t ≤ 2 * y k * gEps ε t :=
            mul_le_mul_of_nonneg_right (abs_dirichletKer_le (hy k) t) (gEps_pos ε t).le
          have h2 : |dirichletKer (y k) t| * gEps ε t * |Real.cos (2 * Real.pi * t * z)| ≤
              |dirichletKer (y k) t| * gEps ε t :=
            mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (gEps_pos ε t).le) (Real.abs_cos_le_one _)
          have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (abs_nonneg (a k))
          linarith
      rw [integral_add hint_eff (integrable_finset_sum_aux Finset.univ _ fun k _ => hint_dir k),
          integral_finset_sum_aux Finset.univ _ fun k _ => hint_dir k,
          integral_psiEff_mul_gEps_cos hε ψEff hψEff_int z]
      have hsum_dir : ∑ k : Fin n, ∫ t : ℝ, a k * (dirichletKer (y k) t * gEps ε t * Real.cos (2 * Real.pi * t * z)) =
          ∑ k : Fin n, ∫ x : ℝ, wEps ε (z - x) * (a k * (if |x| < y k then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl; intro k _
        rw [integral_const_mul, integral_dirichletKer_mul_gEps_cos hε (hy k) z, ← integral_const_mul]
        apply integral_congr_ae; filter_upwards with x; ring
      rw [hsum_dir]
      have hint_x_eff : Integrable (fun x : ℝ => wEps ε (z - x) *
          (∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t))) volume := by
        refine (hwshift.const_mul (∫ t : ℝ, |ψEff t|)).mono' ?_ ?_
        · have hcont_e : Continuous (fun x : ℝ => ∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) := by
            have heq : (fun x : ℝ => ∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) = realFourier ψEff := by
              ext x; rw [realFourier_eq_integral_cos ψEff hψEff_int x]
              apply integral_congr_ae; filter_upwards with t
              have : 2 * Real.pi * x * t = 2 * Real.pi * t * x := by ring
              rw [this]
            rw [heq]; exact continuous_realFourier ψEff hψEff_int
          exact hwshift.aestronglyMeasurable.mul hcont_e.aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps_pos hε (z - x)), mul_comm]
          have hb : |∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)| ≤ ∫ t : ℝ, |ψEff t| := by
            have := abs_realFourier_le ψEff hψEff_int x
            rw [realFourier_eq_integral_cos ψEff hψEff_int x] at this
            have heq : (∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) =
                ∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * t * x) := by
              apply integral_congr_ae; filter_upwards with t
              have : 2 * Real.pi * x * t = 2 * Real.pi * t * x := by ring
              rw [this]
            rwa [heq]
          exact mul_le_mul_of_nonneg_right hb (wEps_pos hε (z - x)).le
      have hint_x_k : ∀ k : Fin n, Integrable (fun x : ℝ =>
          wEps ε (z - x) * (a k * (if |x| < y k then (1 : ℝ) else 0))) volume := by
        intro k
        refine (hwshift.const_mul |a k|).mono' ?_ ?_
        · have hm : Measurable (fun x : ℝ => a k * (if |x| < y k then (1 : ℝ) else 0)) :=
            measurable_const.mul (Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
              measurable_const measurable_const)
          exact hwshift.aestronglyMeasurable.mul hm.aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps_pos hε (z - x)), mul_comm]
          have hb : |a k * (if |x| < y k then (1 : ℝ) else 0)| ≤ |a k| := by
            split_ifs <;> simp
          exact mul_le_mul_of_nonneg_right hb (wEps_pos hε (z - x)).le
      rw [← integral_finset_sum_aux Finset.univ _ fun k _ => hint_x_k k,
          ← integral_add hint_x_eff (integrable_finset_sum_aux Finset.univ _ fun k _ => hint_x_k k)]
      apply integral_congr_ae; filter_upwards with x
      dsimp only [h]; rw [mul_add, Finset.mul_sum]
    rw [hK_eq]
    have hint_wh : Integrable (fun x : ℝ => wEps ε (z - x) * h x) volume := by
      refine (hwshift.const_mul B).mono' ?_ ?_
      · have hcont_e : Continuous (fun x : ℝ => ∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) := by
          have heq : (fun x : ℝ => ∫ t : ℝ, ψEff t * Real.cos (2 * Real.pi * x * t)) = realFourier ψEff := by
            ext x; rw [realFourier_eq_integral_cos ψEff hψEff_int x]
            apply integral_congr_ae; filter_upwards with t
            have : 2 * Real.pi * x * t = 2 * Real.pi * t * x := by ring
            rw [this]
          rw [heq]; exact continuous_realFourier ψEff hψEff_int
        have hm_sum : Measurable (fun x : ℝ => ∑ k : Fin n, a k * (if |x| < y k then (1 : ℝ) else 0)) :=
          Finset.measurable_sum _ fun k _ =>
            measurable_const.mul (Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
              measurable_const measurable_const)
        exact hwshift.aestronglyMeasurable.mul (hcont_e.aestronglyMeasurable.add hm_sum.aestronglyMeasurable)
      · filter_upwards [hh_sup] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps_pos hε (z - x)), mul_comm]
        exact mul_le_mul_of_nonneg_right hx (wEps_pos hε (z - x)).le
    have hw_int1 : ∫ x : ℝ, wEps ε (z - x) = 1 := by
      rw [integral_sub_left_eq_self (wEps ε) volume z, integral_wEps hε]
    calc |∫ x : ℝ, wEps ε (z - x) * h x|
        ≤ ∫ x : ℝ, |wEps ε (z - x) * h x| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, B * wEps ε (z - x) := by
          apply integral_mono_ae hint_wh.abs (hwshift.const_mul B)
          filter_upwards [hh_sup] with x hx
          rw [abs_mul, abs_of_pos (wEps_pos hε (z - x)), mul_comm]
          exact mul_le_mul_of_nonneg_right hx (wEps_pos hε (z - x)).le
      _ = B := by rw [integral_const_mul, hw_int1, mul_one]
  have hGK_le : ∫ z : ℝ, G z * K z ≤ B * ∫ z : ℝ, |G z| := by
    have hint_GK : Integrable (fun z : ℝ => G z * K z) volume := by
      refine (hInt.abs.const_mul B).mono' ?_ ?_
      · have hK_cont : Continuous K := by
          have hpg_int : Integrable (fun t : ℝ => ψ t * gEps ε t) volume := by
            refine ((integrable_gEps hε).const_mul 3).mono'
              (hψ_meas.mul (integrable_gEps hε).aestronglyMeasurable) ?_
            filter_upwards with t
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps_pos ε t)]
            exact mul_le_mul_of_nonneg_right (hψ_abs t) (gEps_pos ε t).le
          have heq : K = realFourier (fun t => ψ t * gEps ε t) := by
            ext z; dsimp only [K]; rw [realFourier_eq_integral_cos _ hpg_int z]
          rw [heq]; exact continuous_realFourier _ hpg_int
        exact hInt.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK_le z) (abs_nonneg _)
    calc ∫ z : ℝ, G z * K z
        ≤ ∫ z : ℝ, B * |G z| := by
          apply integral_mono hint_GK (hInt.abs.const_mul B)
          intro z
          calc G z * K z ≤ |G z * K z| := le_abs_self _
            _ = |G z| * |K z| := abs_mul _ _
            _ ≤ |G z| * B := mul_le_mul_of_nonneg_left (hK_le z) (abs_nonneg _)
            _ = B * |G z| := mul_comm _ _
      _ = B * ∫ z : ℝ, |G z| := integral_const_mul _ _
  linarith

end ErdosC97a
