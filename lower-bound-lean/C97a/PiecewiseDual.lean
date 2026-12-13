module

public import C97a.FourierForm
public import Mathlib.MeasureTheory.Integral.Bochner.Set


@[expose] public section

open MeasureTheory Real Finset Topology Filter

namespace ErdosC97a

structure DualCert (M K : ℕ) where
  t : Fin (M + 1) → ℝ
  p : Fin (M + 1) → ℝ
  y : Fin K → ℝ
  a : Fin K → ℝ
  hM : 0 < M
  ht0 : t 0 = 1
  hmono : ∀ j : Fin M, t j.castSucc < t j.succ
  hp_lo : ∀ j, -3 ≤ p j
  hp_hi : ∀ j, p j ≤ 1
  hy_pos : ∀ k, 0 < y k
  ha_sum : ∑ k : Fin K, |a k| ≤ Real.pi * t (Fin.last M)

namespace DualCert

variable {M K : ℕ} (C : DualCert M K)

def T : ℝ := C.t (Fin.last M)

lemma t_strictMono : StrictMono C.t :=
  Fin.strictMono_iff_lt_succ.mpr C.hmono

lemma one_le_t (j : Fin (M + 1)) : 1 ≤ C.t j := by
  rw [← C.ht0]
  exact C.t_strictMono.monotone (Fin.zero_le j)

lemma one_lt_T : 1 < C.T := by
  unfold T
  rw [← C.ht0]
  exact C.t_strictMono (Fin.mk_lt_mk.mpr C.hM)

lemma T_pos : 0 < C.T := by linarith [C.one_lt_T]

noncomputable def slope (j : Fin M) : ℝ :=
  (C.p j.succ - C.p j.castSucc) / (C.t j.succ - C.t j.castSucc)

noncomputable def segVal (j : Fin M) (u : ℝ) : ℝ :=
  C.p j.castSucc + C.slope j * (u - C.t j.castSucc)

lemma segVal_bounds {j : Fin M} {u : ℝ} (hlo : C.t j.castSucc ≤ u) (hhi : u ≤ C.t j.succ) :
    -3 ≤ C.segVal j u ∧ C.segVal j u ≤ 1 := by
  unfold segVal slope
  have hdt : 0 < C.t j.succ - C.t j.castSucc := sub_pos.mpr (C.hmono j)
  let θ : ℝ := (u - C.t j.castSucc) / (C.t j.succ - C.t j.castSucc)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hdt.le
  have hθ1 : θ ≤ 1 := (div_le_one hdt).mpr (by linarith)
  have hconv : C.p j.castSucc + (C.p j.succ - C.p j.castSucc) / (C.t j.succ - C.t j.castSucc) *
      (u - C.t j.castSucc) = (1 - θ) * C.p j.castSucc + θ * C.p j.succ := by
    dsimp only [θ]; field_simp [hdt.ne']; ring
  rw [hconv]
  have hp0l := C.hp_lo j.castSucc; have hp0h := C.hp_hi j.castSucc
  have hp1l := C.hp_lo j.succ; have hp1h := C.hp_hi j.succ
  constructor <;> nlinarith

noncomputable def psiCore (t : ℝ) : ℝ :=
  (if |t| < 1 then (1 : ℝ) else 0) +
    ∑ j : Fin M, if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| else 0

noncomputable def psiTail (t : ℝ) : ℝ :=
  ∑ k : Fin K, C.a k * dirichletKer (C.y k) t

noncomputable def psiTotal (t : ℝ) : ℝ :=
  if |t| < C.T then C.psiCore t else C.psiTail t

noncomputable def psiEff (t : ℝ) : ℝ :=
  if |t| < C.T then C.psiCore t - C.psiTail t else 0

lemma psiTotal_decomp (t : ℝ) :
    C.psiTotal t = C.psiEff t + ∑ k : Fin K, C.a k * dirichletKer (C.y k) t := by
  unfold psiTotal psiEff psiTail
  split_ifs <;> ring

lemma psiCore_zero_of_ge_T {t : ℝ} (ht : C.T ≤ |t|) : C.psiCore t = 0 := by
  unfold psiCore
  have h1 : ¬ (|t| < 1) := by linarith [C.one_lt_T]
  simp only [h1, ite_false, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  have hle : C.t j.succ ≤ C.T := C.t_strictMono.monotone (Fin.le_last _)
  have hnot : ¬ (C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ) := by intro h; linarith [h.2]
  simp [hnot]

lemma psiCore_eq_one_of_lt_one {t : ℝ} (ht : |t| < 1) : C.psiCore t = 1 := by
  unfold psiCore
  simp only [ht, ite_true]
  have hsum : ∑ j : Fin M, (if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hge := C.one_le_t j.castSucc
    have hnot : ¬ (C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ) := by intro h; linarith [h.1]
    simp [hnot]
  rw [hsum, add_zero]

lemma psiCore_bounds (t : ℝ) : -3 ≤ C.psiCore t ∧ C.psiCore t ≤ 1 := by
  by_cases h1 : |t| < 1
  · rw [C.psiCore_eq_one_of_lt_one h1]; norm_num
  · unfold psiCore
    simp only [h1, ite_false, zero_add]
    by_cases hex : ∃ j : Fin M, C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ
    · obtain ⟨j₀, hj₀⟩ := hex
      have huniq : ∀ j : Fin M, j ≠ j₀ → ¬ (C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ) := by
        intro j hne h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : C.t j.succ ≤ C.t j₀.castSucc :=
            C.t_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          linarith [h.2, hj₀.1]
        · have hle : C.t j₀.succ ≤ C.t j.castSucc :=
            C.t_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          linarith [hj₀.2, h.1]
      rw [Finset.sum_eq_single j₀ (fun j _ hne => by simp [huniq j hne]) (by simp)]
      simp only [hj₀, and_self, ite_true]
      exact C.segVal_bounds hj₀.1 hj₀.2.le
    · push Not at hex
      have h0 : ∑ j : Fin M, (if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by
          have hnot : ¬ (C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ) := fun h => not_lt.mpr (hex j h.1) h.2
          simp [hnot])
      rw [h0]; norm_num

lemma abs_psiCore_le_three (t : ℝ) : |C.psiCore t| ≤ 3 := by
  rw [abs_le]; have := C.psiCore_bounds t; constructor <;> linarith

lemma abs_psiTail_le_one_of_ge_T {t : ℝ} (ht : C.T ≤ |t|) : |C.psiTail t| ≤ 1 := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le C.T_pos ht
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  unfold psiTail
  calc |∑ k : Fin K, C.a k * dirichletKer (C.y k) t|
      ≤ ∑ k : Fin K, |C.a k * dirichletKer (C.y k) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin K, |C.a k| * (1 / (Real.pi * |t|)) := by
        apply Finset.sum_le_sum; intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_dirichletKer_le_inv_pi_mul_abs (C.y k) ht_ne) (abs_nonneg _)
    _ = (∑ k : Fin K, |C.a k|) / (Real.pi * |t|) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (Real.pi * C.T) / (Real.pi * C.T) := by
        have h1 : (∑ k : Fin K, |C.a k|) / (Real.pi * |t|) ≤ (Real.pi * C.T) / (Real.pi * |t|) :=
          div_le_div_of_nonneg_right C.ha_sum (by positivity)
        have h2 : (Real.pi * C.T) / (Real.pi * |t|) ≤ (Real.pi * C.T) / (Real.pi * C.T) :=
          div_le_div_of_nonneg_left (mul_pos Real.pi_pos C.T_pos).le (mul_pos Real.pi_pos C.T_pos)
            (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
        exact h1.trans h2
    _ = 1 := div_self (mul_pos Real.pi_pos C.T_pos).ne'

lemma psiTotal_one {t : ℝ} (ht : |t| < 1) : C.psiTotal t = 1 := by
  unfold psiTotal
  simp only [lt_trans ht C.one_lt_T, ite_true]
  exact C.psiCore_eq_one_of_lt_one ht

lemma psiTotal_bounds (t : ℝ) : -3 ≤ C.psiTotal t ∧ C.psiTotal t ≤ 1 := by
  unfold psiTotal
  split_ifs with hT
  · exact C.psiCore_bounds t
  · have h := abs_le.mp (C.abs_psiTail_le_one_of_ge_T (not_lt.mp hT))
    constructor <;> linarith

lemma measurable_psiCore : Measurable C.psiCore := by
  unfold psiCore
  have h1 : Measurable (fun t : ℝ => if |t| < 1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const measurable_const
  have h2 : Measurable (fun t : ℝ => ∑ j : Fin M,
      if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| else 0) := by
    apply Finset.measurable_sum
    intro j _
    have hm_set : MeasurableSet {t : ℝ | C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ} :=
      (measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)
    have hm_seg : Measurable (fun t : ℝ => C.segVal j |t|) := by
      unfold segVal; fun_prop
    exact Measurable.ite hm_set hm_seg measurable_const
  exact h1.add h2

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private lemma intervalIntegral_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
      have : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
      rw [this]
      exact IntervalIntegrable.sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hx,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma continuous_psiTail : Continuous C.psiTail := by
  unfold psiTail
  exact continuous_finset_sum_aux _ _ (fun k _ => continuous_const.mul (continuous_dirichletKer (C.y k)))

lemma measurable_psiTotal : Measurable C.psiTotal := by
  unfold psiTotal
  exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    C.measurable_psiCore C.continuous_psiTail.measurable

lemma integrable_psiCore : Integrable C.psiCore volume := by
  have hSet : MeasurableSet (Set.Icc (-C.T) C.T) := measurableSet_Icc
  have hdom : Integrable ((Set.Icc (-C.T) C.T).indicator (fun _ : ℝ => (3 : ℝ))) volume := by
    rw [integrable_indicator_iff hSet]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  refine hdom.mono' C.measurable_psiCore.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  by_cases ht : |t| < C.T
  · have hmem : t ∈ Set.Icc (-C.T) C.T := by rw [Set.mem_Icc]; exact abs_le.mp ht.le
    rw [Set.indicator_of_mem hmem]
    exact C.abs_psiCore_le_three t
  · rw [C.psiCore_zero_of_ge_T (not_lt.mp ht), abs_zero]
    by_cases hmem : t ∈ Set.Icc (-C.T) C.T
    · rw [Set.indicator_of_mem hmem]; norm_num
    · rw [Set.indicator_of_notMem hmem]

lemma integrable_psiEff : Integrable C.psiEff volume := by
  let B : ℝ := 3 + ∑ k : Fin K, |C.a k| * (2 * C.y k)
  have hB : 0 ≤ B := by
    dsimp only [B]
    have hsum : 0 ≤ ∑ k : Fin K, |C.a k| * (2 * C.y k) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (by linarith [C.hy_pos k]))
    linarith
  have hSet : MeasurableSet (Set.Icc (-C.T) C.T) := measurableSet_Icc
  have hdom : Integrable ((Set.Icc (-C.T) C.T).indicator (fun _ : ℝ => B)) volume := by
    rw [integrable_indicator_iff hSet]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hm : Measurable C.psiEff := by
    unfold psiEff
    exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
      (C.measurable_psiCore.sub C.continuous_psiTail.measurable) measurable_const
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  unfold psiEff
  split_ifs with ht
  · have hmem : t ∈ Set.Icc (-C.T) C.T := by rw [Set.mem_Icc]; exact abs_le.mp ht.le
    rw [Set.indicator_of_mem hmem]
    have htail_le : |C.psiTail t| ≤ ∑ k : Fin K, |C.a k| * (2 * C.y k) := by
      unfold psiTail
      calc |∑ k : Fin K, C.a k * dirichletKer (C.y k) t|
          ≤ ∑ k : Fin K, |C.a k * dirichletKer (C.y k) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin K, |C.a k| * (2 * C.y k) := by
            apply Finset.sum_le_sum; intro k _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_dirichletKer_le (C.hy_pos k) t) (abs_nonneg _)
    calc |C.psiCore t - C.psiTail t|
        ≤ |C.psiCore t| + |C.psiTail t| := abs_sub _ _
      _ ≤ 3 + ∑ k : Fin K, |C.a k| * (2 * C.y k) := add_le_add (C.abs_psiCore_le_three t) htail_le
  · rw [abs_zero]
    by_cases hmem : t ∈ Set.Icc (-C.T) C.T
    · rw [Set.indicator_of_mem hmem]; exact hB
    · rw [Set.indicator_of_notMem hmem]

noncomputable def hCore (x : ℝ) : ℝ :=
  ∫ t : ℝ, C.psiCore t * Real.cos (2 * Real.pi * x * t)

noncomputable def hSiTail (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∑ k : Fin K, C.a k *
    (Si (2 * Real.pi * C.T * (C.y k + x)) + Si (2 * Real.pi * C.T * (C.y k - x)))

noncomputable def hStep (x : ℝ) : ℝ :=
  ∑ k : Fin K, C.a k * (if |x| < C.y k then (1 : ℝ) else 0)

noncomputable def hTotal (x : ℝ) : ℝ :=
  (∫ t : ℝ, C.psiEff t * Real.cos (2 * Real.pi * x * t)) + C.hStep x

lemma hTotal_eq (x : ℝ) : C.hTotal x = C.hCore x - C.hSiTail x + C.hStep x := by
  unfold hTotal hCore hSiTail
  congr 1
  have hpt : ∀ t : ℝ, C.psiEff t * Real.cos (2 * Real.pi * x * t) =
      C.psiCore t * Real.cos (2 * Real.pi * x * t) -
      (Set.Ioo (-C.T) C.T).indicator (fun u => C.psiTail u * Real.cos (2 * Real.pi * x * u)) t := by
    intro t
    have hmem : t ∈ Set.Ioo (-C.T) C.T ↔ |t| < C.T := by simp [Set.mem_Ioo, abs_lt]
    unfold psiEff
    by_cases ht : |t| < C.T
    · simp only [ht, ite_true, Set.indicator_of_mem (hmem.mpr ht)]; ring
    · simp only [ht, ite_false, Set.indicator_of_notMem (fun h => ht (hmem.mp h)),
          C.psiCore_zero_of_ge_T (not_lt.mp ht)]
      ring
  simp_rw [hpt]
  have hint_core : Integrable (fun t : ℝ => C.psiCore t * Real.cos (2 * Real.pi * x * t)) volume := by
    refine C.integrable_psiCore.norm.mono' ?_ ?_
    · exact C.measurable_psiCore.aestronglyMeasurable.mul (by fun_prop)
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hint_tail : Integrable ((Set.Ioo (-C.T) C.T).indicator (fun u => C.psiTail u * Real.cos (2 * Real.pi * x * u))) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (C.continuous_psiTail.mul (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [integral_sub hint_core hint_tail]
  congr 1
  rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [C.T_pos])]
  unfold psiTail
  have hsum_fn : (fun t : ℝ => (∑ k : Fin K, C.a k * dirichletKer (C.y k) t) * Real.cos (2 * Real.pi * x * t)) =
      fun t => ∑ k : Fin K, C.a k * (dirichletKer (C.y k) t * Real.cos (2 * Real.pi * x * t)) := by
    ext t; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hsum_fn, intervalIntegral_sum_aux]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_dirichletKer_cos_eq_Si]
    ring
  · intro k _
    exact (continuous_const.mul ((continuous_dirichletKer (C.y k)).mul (by fun_prop))).intervalIntegrable _ _

private lemma integral_even_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ t : ℝ, (if a ≤ |t| ∧ |t| < b then f |t| else 0) = 2 * ∫ t in a..b, f t := by
  let S₁ : Set ℝ := Set.Ioo a b
  let S₂ : Set ℝ := Set.Ioo (-b) (-a)
  have hnull : ({a, -a} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact (Set.toFinite ({a, -a} : Set ℝ)).measure_zero volume
  have hsplit : (fun t : ℝ => if a ≤ |t| ∧ |t| < b then f |t| else 0) =ᵐ[volume]
      fun t : ℝ => S₁.indicator (fun u => f u) t + S₂.indicator (fun u => f (-u)) t := by
    filter_upwards [hnull] with t ht
    have hnea : t ≠ a := fun h => ht (by simp [h])
    have hnema : t ≠ -a := fun h => ht (by simp [h])
    by_cases ht0 : 0 ≤ t
    · have habs : |t| = t := abs_of_nonneg ht0
      have hnot2 : t ∉ S₂ := by simp only [S₂, Set.mem_Ioo]; intro h; linarith
      rw [Set.indicator_of_notMem hnot2, add_zero, habs]
      by_cases h1 : a ≤ t ∧ t < b
      · have hmem1 : t ∈ S₁ := ⟨lt_of_le_of_ne h1.1 hnea.symm, h1.2⟩
        simp only [h1, and_self, ite_true, Set.indicator_of_mem hmem1]
      · have hnot1 : t ∉ S₁ := by simp only [S₁, Set.mem_Ioo]; intro h; exact h1 ⟨h.1.le, h.2⟩
        simp only [h1, ite_false, Set.indicator_of_notMem hnot1]
    · have htneg : t < 0 := lt_of_not_ge ht0
      have habs : |t| = -t := abs_of_neg htneg
      have hnot1 : t ∉ S₁ := by simp only [S₁, Set.mem_Ioo]; intro h; linarith
      rw [Set.indicator_of_notMem hnot1, zero_add, habs]
      by_cases h2 : a ≤ -t ∧ -t < b
      · have hmem2 : t ∈ S₂ := by
          have hlt : t < -a := lt_of_le_of_ne (by linarith [h2.1]) hnema
          exact ⟨by linarith [h2.2], hlt⟩
        simp only [h2, and_self, ite_true, Set.indicator_of_mem hmem2]
      · have hnot2 : t ∉ S₂ := by simp only [S₂, Set.mem_Ioo]; intro h; exact h2 ⟨by linarith, by linarith⟩
        simp only [h2, ite_false, Set.indicator_of_notMem hnot2]
  rw [integral_congr_ae hsplit]
  have hint1 : Integrable (S₁.indicator f) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (hf.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint2 : Integrable (S₂.indicator (fun u => f (-u))) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hcont2 : ContinuousOn (fun u => f (-u)) (Set.Icc (-b) (-a)) := by
      refine hf.comp continuous_neg.continuousOn ?_
      intro u hu; simp only [Set.mem_Icc] at hu ⊢; constructor <;> linarith
    exact (hcont2.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo]
  have hi1 : ∫ t in S₁, f t = ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hi2 : ∫ t in S₂, f (-t) = ∫ t in a..b, f t := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -b ≤ -a)]
    have hneg := intervalIntegral.integral_comp_neg (a := -b) (b := -a) f
    simp at hneg ⊢
  rw [hi1, hi2]; ring

lemma hCore_eq_sum_segments (x : ℝ) :
    C.hCore x =
      2 * (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * x * t)) +
      ∑ j : Fin M, 2 * ∫ t in C.t j.castSucc..C.t j.succ, C.segVal j t * Real.cos (2 * Real.pi * x * t) := by
  unfold hCore psiCore
  have hpt : ∀ t : ℝ,
      ((if |t| < 1 then (1 : ℝ) else 0) +
        ∑ j : Fin M, if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| else 0) *
        Real.cos (2 * Real.pi * x * t) =
      (if 0 ≤ |t| ∧ |t| < 1 then Real.cos (2 * Real.pi * x * |t|) else 0) +
      ∑ j : Fin M, (if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then
        C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0) := by
    intro t
    have hcos_abs : Real.cos (2 * Real.pi * x * |t|) = Real.cos (2 * Real.pi * x * t) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, mul_neg, Real.cos_neg]
    rw [add_mul, Finset.sum_mul, hcos_abs]
    congr 1
    · by_cases h : |t| < 1
      · simp [h, abs_nonneg t]
      · simp [h]
    · apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
  simp_rw [hpt]
  have hint0 : Integrable (fun t : ℝ => if 0 ≤ |t| ∧ |t| < 1 then Real.cos (2 * Real.pi * x * |t|) else 0) volume := by
    have hdom : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    have hm : Measurable (fun t : ℝ => if 0 ≤ |t| ∧ |t| < 1 then Real.cos (2 * Real.pi * x * |t|) else 0) :=
      Measurable.ite ((measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)) (by fun_prop) measurable_const
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [Set.indicator_of_mem (by rw [Set.mem_Icc]; exact abs_le.mp h.2.le)]
      exact Real.abs_cos_le_one _
    · rw [abs_zero]
      by_cases hm : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [Set.indicator, hm]
  have hint_j : ∀ j : Fin M, Integrable (fun t : ℝ =>
      if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0) volume := by
    intro j
    have hdom : Integrable ((Set.Icc (-C.T) C.T).indicator (fun _ : ℝ => (3 : ℝ))) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    have hm : Measurable (fun t : ℝ =>
        if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0) :=
      Measurable.ite ((measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)) (by unfold segVal; fun_prop) measurable_const
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    split_ifs with h
    · have hleT : |t| ≤ C.T := h.2.le.trans (C.t_strictMono.monotone (Fin.le_last _))
      rw [Set.indicator_of_mem (by rw [Set.mem_Icc]; exact abs_le.mp hleT), abs_mul]
      have hsb := C.segVal_bounds h.1 h.2.le
      have habs : |C.segVal j (|t|)| ≤ 3 := abs_le.mpr ⟨hsb.1, by linarith [hsb.2]⟩
      calc |C.segVal j (|t|)| * |Real.cos (2 * Real.pi * x * |t|)|
          ≤ |C.segVal j (|t|)| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        _ ≤ 3 := habs
    · rw [abs_zero]
      by_cases hm : t ∈ Set.Icc (-C.T) C.T <;> simp [Set.indicator, hm]
  have hint_sum_aux : ∀ (s : Finset (Fin M)),
      Integrable (fun t : ℝ => ∑ j ∈ s,
        if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0) volume ∧
      ∫ t : ℝ, (∑ j ∈ s,
        if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0) =
      ∑ j ∈ s, ∫ t : ℝ,
        if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun t : ℝ => ∑ j ∈ insert a s,
          if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0) =
          fun t => (if C.t a.castSucc ≤ |t| ∧ |t| < C.t a.succ then C.segVal a |t| * Real.cos (2 * Real.pi * x * |t|) else 0) +
            ∑ j ∈ s, if C.t j.castSucc ≤ |t| ∧ |t| < C.t j.succ then C.segVal j |t| * Real.cos (2 * Real.pi * x * |t|) else 0 := by
        ext t; exact Finset.sum_insert ha
      rw [heq]
      exact ⟨(hint_j a).add ih.1, by rw [integral_add (hint_j a) ih.1, Finset.sum_insert ha, ih.2]⟩
  rw [integral_add hint0 (hint_sum_aux Finset.univ).1, (hint_sum_aux Finset.univ).2]
  congr 1
  · exact integral_even_annulus (le_refl 0) (by norm_num) (fun u => Real.cos (2 * Real.pi * x * u))
      (by fun_prop)
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_even_annulus (by linarith [C.one_le_t j.castSucc]) (C.hmono j).le
      (fun u => C.segVal j u * Real.cos (2 * Real.pi * x * u))
      (by unfold segVal; fun_prop)

private lemma fin_sum_telescope : ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp [Fin.last]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_telescope (fun i : Fin (n + 1) => f i.castSucc)
    have hstep : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) = f (Fin.last n).castSucc - f 0 := by
      simpa only [Fin.castSucc_succ, Fin.castSucc_zero] using ih
    rw [hstep]
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    rw [hsucc]
    ring

lemma hCore_eq_ibp1 {x : ℝ} (hx : x ≠ 0) :
    let w := 2 * Real.pi * x
    C.hCore x =
      (2 / w) * ((1 - C.p 0) * Real.sin w + C.p (Fin.last M) * Real.sin (w * C.T) -
        ∑ j : Fin M, C.slope j * ∫ t in C.t j.castSucc..C.t j.succ, Real.sin (w * t)) := by
  intro w
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
  rw [C.hCore_eq_sum_segments x]
  have h0 : 2 * ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * x * t) = (2 / w) * Real.sin w := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => Real.sin (w * u) / w) (Real.cos (w * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u => w * u) w t := by simpa using (hasDerivAt_id t).const_mul w
      convert h1.sin.div_const w using 1; field_simp
    have harg : (fun t : ℝ => Real.cos (2 * Real.pi * x * t)) = fun t => Real.cos (w * t) := rfl
    rw [harg, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp [mul_one, mul_zero]; ring
  have hseg : ∀ j : Fin M,
      2 * ∫ t in C.t j.castSucc..C.t j.succ, C.segVal j t * Real.cos (2 * Real.pi * x * t) =
        (2 / w) * (C.p j.succ * Real.sin (w * C.t j.succ) - C.p j.castSucc * Real.sin (w * C.t j.castSucc)) -
        (2 / w) * (C.slope j * ∫ t in C.t j.castSucc..C.t j.succ, Real.sin (w * t)) := by
    intro j
    have h1 := integral_linear_mul_cos (C.hmono j) hw (p₀ := C.p j.castSucc) (p₁ := C.p j.succ)
    change 2 * ∫ t in C.t j.castSucc..C.t j.succ, C.segVal j t * Real.cos (w * t) = _
    unfold segVal slope at *
    rw [h1]
    ring
  rw [h0]
  simp_rw [hseg, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [fin_sum_telescope (fun i : Fin (M + 1) => C.p i * Real.sin (w * C.t i))]
  rw [C.ht0, mul_one]
  unfold T
  ring

lemma abs_hTotal_le_boundA {x : ℝ} (hx : 0 < x) (hyx : ∀ k : Fin K, C.y k < x) :
    let w := 2 * Real.pi * x
    |C.hTotal x| ≤
      (2 / w) * (|1 - C.p 0| + |C.p (Fin.last M)| +
        ∑ j : Fin M, min |C.p j.succ - C.p j.castSucc| (2 * |C.slope j| / w)) +
      ∑ k : Fin K, |C.a k| / (Real.pi ^ 2 * C.T * (x - C.y k)) := by
  intro w
  have hw : 0 < w := mul_pos (mul_pos two_pos Real.pi_pos) hx
  rw [C.hTotal_eq x]
  have hstep0 : C.hStep x = 0 := by
    unfold hStep
    apply Finset.sum_eq_zero; intro k _
    have hnot : ¬ (|x| < C.y k) := by rw [abs_of_pos hx]; linarith [hyx k]
    simp [hnot]
  rw [hstep0, add_zero]
  have hcore_le : |C.hCore x| ≤
      (2 / w) * (|1 - C.p 0| + |C.p (Fin.last M)| +
        ∑ j : Fin M, min |C.p j.succ - C.p j.castSucc| (2 * |C.slope j| / w)) := by
    rw [C.hCore_eq_ibp1 hx.ne']
    rw [abs_mul, abs_of_pos (div_pos two_pos hw)]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg two_pos.le hw.le)
    calc |(1 - C.p 0) * Real.sin w + C.p (Fin.last M) * Real.sin (w * C.T) -
            ∑ j : Fin M, C.slope j * ∫ t in C.t j.castSucc..C.t j.succ, Real.sin (w * t)|
        ≤ |(1 - C.p 0) * Real.sin w + C.p (Fin.last M) * Real.sin (w * C.T)| +
          |∑ j : Fin M, C.slope j * ∫ t in C.t j.castSucc..C.t j.succ, Real.sin (w * t)| := abs_sub _ _
      _ ≤ (|(1 - C.p 0) * Real.sin w| + |C.p (Fin.last M) * Real.sin (w * C.T)|) +
          ∑ j : Fin M, |C.slope j * ∫ t in C.t j.castSucc..C.t j.succ, Real.sin (w * t)| :=
            add_le_add (abs_add_le _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (|1 - C.p 0| + |C.p (Fin.last M)|) +
          ∑ j : Fin M, min |C.p j.succ - C.p j.castSucc| (2 * |C.slope j| / w) := by
            apply add_le_add
            · apply add_le_add
              · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
              · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
            · apply Finset.sum_le_sum; intro j _
              exact abs_slope_mul_integral_sin_le (C.hmono j) hw
  have hsi_le : |C.hSiTail x| ≤ ∑ k : Fin K, |C.a k| / (Real.pi ^ 2 * C.T * (x - C.y k)) := by
    unfold hSiTail
    rw [abs_mul, abs_of_pos (div_pos one_pos Real.pi_pos)]
    calc (1 / Real.pi) * |∑ k : Fin K, C.a k * (Si (2 * Real.pi * C.T * (C.y k + x)) + Si (2 * Real.pi * C.T * (C.y k - x)))|
        ≤ (1 / Real.pi) * ∑ k : Fin K, |C.a k * (Si (2 * Real.pi * C.T * (C.y k + x)) + Si (2 * Real.pi * C.T * (C.y k - x)))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ k : Fin K, (1 / Real.pi) * (|C.a k| * |Si (2 * Real.pi * C.T * (C.y k + x)) + Si (2 * Real.pi * C.T * (C.y k - x))|) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [abs_mul]
      _ ≤ ∑ k : Fin K, |C.a k| / (Real.pi ^ 2 * C.T * (x - C.y k)) := by
            apply Finset.sum_le_sum; intro k _
            have hneg : 2 * Real.pi * C.T * (C.y k - x) = -(2 * Real.pi * C.T * (x - C.y k)) := by ring
            rw [hneg, Si_neg, ← sub_eq_add_neg]
            have hu2 : 0 < 2 * Real.pi * C.T * (x - C.y k) :=
              mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) C.T_pos) (sub_pos.mpr (hyx k))
            have hle : 2 * Real.pi * C.T * (x - C.y k) ≤ 2 * Real.pi * C.T * (C.y k + x) := by
              have h2pT : 0 < 2 * Real.pi * C.T := mul_pos (mul_pos two_pos Real.pi_pos) C.T_pos
              nlinarith [C.hy_pos k]
            have hsi := abs_Si_sub_le hu2 hle
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsi (abs_nonneg (C.a k)))
              (div_nonneg one_pos.le Real.pi_pos.le)
            refine h1.trans_eq ?_
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hT : C.T ≠ 0 := C.T_pos.ne'
            have hxy : x - C.y k ≠ 0 := (sub_pos.mpr (hyx k)).ne'
            field_simp
  exact (abs_sub _ _).trans (add_le_add hcore_le hsi_le)

noncomputable def kappa (j : Fin (M + 1)) : ℝ :=
  (if h : 0 < j.val then C.slope ⟨j.val - 1, by omega⟩ else 0) -
  (if h : j.val < M then C.slope ⟨j.val, h⟩ else 0)

lemma sum_slope_cos_diff (w : ℝ) :
    ∑ j : Fin M, C.slope j * (Real.cos (w * C.t j.succ) - Real.cos (w * C.t j.castSucc)) =
      ∑ j : Fin (M + 1), C.kappa j * Real.cos (w * C.t j) := by
  have h1 : ∑ j : Fin M, C.slope j * (Real.cos (w * C.t j.succ) - Real.cos (w * C.t j.castSucc)) =
      (∑ j : Fin M, C.slope j * Real.cos (w * C.t j.succ)) -
      (∑ j : Fin M, C.slope j * Real.cos (w * C.t j.castSucc)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hL : ∑ j : Fin M, C.slope j * Real.cos (w * C.t j.succ) =
      ∑ j : Fin (M + 1), (if h : 0 < j.val then C.slope ⟨j.val - 1, by omega⟩ else 0) * Real.cos (w * C.t j) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
    apply Finset.sum_congr rfl; intro j _
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
  have hR : ∑ j : Fin M, C.slope j * Real.cos (w * C.t j.castSucc) =
      ∑ j : Fin (M + 1), (if h : j.val < M then C.slope ⟨j.val, h⟩ else 0) * Real.cos (w * C.t j) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro j _
    simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
  rw [h1, hL, hR, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _; unfold kappa; ring

noncomputable def N1 (w : ℝ) : ℝ :=
  2 * ((1 - C.p 0) * Real.sin w + C.p (Fin.last M) * Real.sin (w * C.T))

noncomputable def N2 (w : ℝ) : ℝ :=
  2 * ∑ j : Fin (M + 1), C.kappa j * Real.cos (w * C.t j)

lemma sq_mul_hCore_eq {x : ℝ} (hx : x ≠ 0) :
    let w := 2 * Real.pi * x
    w ^ 2 * C.hCore x = w * C.N1 w + C.N2 w := by
  intro w
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
  rw [C.hCore_eq_ibp1 hx]
  have hsin : ∑ j : Fin M, C.slope j * ∫ t in C.t j.castSucc..C.t j.succ, Real.sin (w * t) =
      -(1 / w) * ∑ j : Fin (M + 1), C.kappa j * Real.cos (w * C.t j) := by
    rw [← C.sum_slope_cos_diff w, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [integral_sin_mul _ _ hw]; ring
  rw [hsin]
  unfold N1 N2
  field_simp [hw]
  ring

noncomputable def hCoreTaylor (c : ℝ) (m : ℕ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..C.T,
    C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
      (2 * Real.pi * t) ^ m / (m.factorial : ℝ)

lemma hCore_eq_two_integral_T (x : ℝ) :
    C.hCore x = 2 * ∫ t in (0 : ℝ)..C.T, C.psiCore t * Real.cos (2 * Real.pi * x * t) := by
  unfold hCore
  have hsupp : ∀ t : ℝ, C.psiCore t * Real.cos (2 * Real.pi * x * t) =
      (Set.Ioo (-C.T) C.T).indicator (fun u => C.psiCore u * Real.cos (2 * Real.pi * x * u)) t := by
    intro t
    have hmem : t ∈ Set.Ioo (-C.T) C.T ↔ |t| < C.T := by simp [Set.mem_Ioo, abs_lt]
    by_cases ht : |t| < C.T
    · rw [Set.indicator_of_mem (hmem.mpr ht)]
    · rw [Set.indicator_of_notMem (fun h => ht (hmem.mp h)), C.psiCore_zero_of_ge_T (not_lt.mp ht), zero_mul]
  conv_lhs => arg 2; ext t; rw [hsupp t]
  rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [C.T_pos])]
  have hint_full : IntervalIntegrable (fun t => C.psiCore t * Real.cos (2 * Real.pi * x * t)) volume (-C.T) 0 ∧
      IntervalIntegrable (fun t => C.psiCore t * Real.cos (2 * Real.pi * x * t)) volume 0 C.T := by
    have hInt : Integrable (fun t => C.psiCore t * Real.cos (2 * Real.pi * x * t)) volume := by
      refine C.integrable_psiCore.norm.mono' (C.measurable_psiCore.aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact ⟨hInt.intervalIntegrable, hInt.intervalIntegrable⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_full.1 hint_full.2]
  have hev : ∀ t : ℝ, C.psiCore (-t) * Real.cos (2 * Real.pi * x * (-t)) =
      C.psiCore t * Real.cos (2 * Real.pi * x * t) := by
    intro t
    have hp : C.psiCore (-t) = C.psiCore t := by unfold psiCore; simp only [abs_neg]
    rw [hp, mul_neg, Real.cos_neg]
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := C.T)
    (fun t => C.psiCore t * Real.cos (2 * Real.pi * x * t))
  rw [neg_zero] at hneg
  simp_rw [hev] at hneg
  rw [hneg]; ring

lemma abs_hCore_sub_taylor_le (d : ℕ) (c s : ℝ) :
    |C.hCore (c + s) - ∑ m ∈ Finset.range (d + 1), C.hCoreTaylor c m * s ^ m| ≤
      6 * (2 * Real.pi * |s|) ^ (d + 1) / ((d + 1).factorial : ℝ) *
        (C.T ^ (d + 2) / ((d + 2 : ℕ) : ℝ)) := by
  rw [C.hCore_eq_two_integral_T (c + s)]
  have hint_m : ∀ m : ℕ, IntervalIntegrable
      (fun t => C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
        (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m) volume 0 C.T := by
    intro m
    have hdom : IntegrableOn (fun t : ℝ => 3 * (2 * Real.pi * C.T) ^ m / (m.factorial : ℝ) * |s| ^ m)
        (Set.Icc 0 C.T) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    have hm : Measurable (fun t : ℝ => C.psiCore t *
        Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
        (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m) := by
      have h1 : Measurable (fun t : ℝ => Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2))) := by fun_prop
      have h2 : Measurable (fun t : ℝ => (2 * Real.pi * t) ^ m) := by fun_prop
      exact (((C.measurable_psiCore.mul h1).mul h2).div_const _).mul_const _
    have hI : IntegrableOn (fun t : ℝ => C.psiCore t *
        Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
        (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m) (Set.Icc 0 C.T) volume := by
      refine hdom.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast]
      have h1 : |C.psiCore t| * |Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2))| ≤ 3 :=
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (C.abs_psiCore_le_three t)
      have h2 : (|(2 : ℝ)| * |Real.pi| * |t|) ^ m ≤ (2 * Real.pi * C.T) ^ m := by
        rw [abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_nonneg ht.1]
        exact pow_le_pow_left₀ (by positivity [ht.1]) (by nlinarith [Real.pi_pos, ht.2]) m
      have h3 : |C.psiCore t| * |Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2))| *
          (|(2 : ℝ)| * |Real.pi| * |t|) ^ m ≤ 3 * (2 * Real.pi * C.T) ^ m :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
      have h4 := div_le_div_of_nonneg_right h3 (Nat.cast_nonneg (m.factorial))
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le C.T_pos.le).mpr hI
  have hsum_eq : ∑ m ∈ Finset.range (d + 1), C.hCoreTaylor c m * s ^ m =
      2 * ∫ t in (0 : ℝ)..C.T, ∑ m ∈ Finset.range (d + 1),
        C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m := by
    rw [intervalIntegral_sum_aux _ _ _ _ (fun m _ => hint_m m), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    unfold hCoreTaylor
    rw [intervalIntegral.integral_mul_const]; ring
  rw [hsum_eq, ← mul_sub]
  have hint_lhs : IntervalIntegrable (fun t => C.psiCore t * Real.cos (2 * Real.pi * (c + s) * t)) volume 0 C.T := by
    have hInt : Integrable (fun t => C.psiCore t * Real.cos (2 * Real.pi * (c + s) * t)) volume := by
      refine C.integrable_psiCore.norm.mono' (C.measurable_psiCore.aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact hInt.intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun t => ∑ m ∈ Finset.range (d + 1),
      C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
        (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m) volume 0 C.T := by
    have heq : (fun t => ∑ m ∈ Finset.range (d + 1),
        C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m) =
        ∑ m ∈ Finset.range (d + 1), fun t => C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m := by ext t; simp
    rw [heq]; exact IntervalIntegrable.sum _ (fun m _ => hint_m m)
  rw [← intervalIntegral.integral_sub hint_lhs hint_rhs]
  have hpt : ∀ t : ℝ,
      C.psiCore t * Real.cos (2 * Real.pi * (c + s) * t) -
        ∑ m ∈ Finset.range (d + 1), C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m =
      C.psiCore t * cosTail d (2 * Real.pi * c * t) (2 * Real.pi * s * t) := by
    intro t
    unfold cosTail
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · congr 1; ring
    · apply Finset.sum_congr rfl; intro m _
      rw [show 2 * Real.pi * s * t = (2 * Real.pi * t) * s by ring, mul_pow]
      ring
  simp_rw [hpt]
  rw [abs_mul, abs_of_pos two_pos]
  have hint_tail : IntervalIntegrable (fun t => C.psiCore t * cosTail d (2 * Real.pi * c * t) (2 * Real.pi * s * t)) volume 0 C.T := by
    have heq : (fun t => C.psiCore t * cosTail d (2 * Real.pi * c * t) (2 * Real.pi * s * t)) =
        fun t => C.psiCore t * Real.cos (2 * Real.pi * (c + s) * t) -
          ∑ m ∈ Finset.range (d + 1), C.psiCore t * Real.cos (2 * Real.pi * c * t + (m : ℝ) * (Real.pi / 2)) *
            (2 * Real.pi * t) ^ m / (m.factorial : ℝ) * s ^ m := by
      ext t; exact (hpt t).symm
    rw [heq]; exact hint_lhs.sub hint_rhs
  have hint_pow : ∫ t in (0 : ℝ)..C.T, 3 * (2 * Real.pi * |s|) ^ (d + 1) / ((d + 1).factorial : ℝ) * t ^ (d + 1) =
      3 * (2 * Real.pi * |s|) ^ (d + 1) / ((d + 1).factorial : ℝ) * (C.T ^ (d + 2) / ((d + 2 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast; ring
  calc 2 * |∫ t in (0 : ℝ)..C.T, C.psiCore t * cosTail d (2 * Real.pi * c * t) (2 * Real.pi * s * t)|
      ≤ 2 * ∫ t in (0 : ℝ)..C.T, |C.psiCore t * cosTail d (2 * Real.pi * c * t) (2 * Real.pi * s * t)| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs C.T_pos.le) two_pos.le
    _ ≤ 2 * ∫ t in (0 : ℝ)..C.T, 3 * (2 * Real.pi * |s|) ^ (d + 1) / ((d + 1).factorial : ℝ) * t ^ (d + 1) := by
          apply mul_le_mul_of_nonneg_left _ two_pos.le
          apply intervalIntegral.integral_mono_on C.T_pos.le hint_tail.abs
            ((continuous_const.mul (continuous_pow (d + 1))).intervalIntegrable 0 C.T)
          intro t ht
          rw [abs_mul]
          have hc := abs_cosTail_le d (2 * Real.pi * c * t) (2 * Real.pi * s * t)
          have habs : |2 * Real.pi * s * t| = (2 * Real.pi * |s|) * t := by
            rw [abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_nonneg ht.1]
          rw [habs, mul_pow] at hc
          have h1 := mul_le_mul (C.abs_psiCore_le_three t) hc (abs_nonneg _) (by norm_num)
          refine h1.trans_eq ?_; simp only [Pi.mul_apply]; ring
    _ = 6 * (2 * Real.pi * |s|) ^ (d + 1) / ((d + 1).factorial : ℝ) * (C.T ^ (d + 2) / ((d + 2 : ℕ) : ℝ)) := by
          rw [hint_pow]; ring

lemma poly_coeff_eq_zero_of_bigO {d : ℕ} {c : ℕ → ℝ} {K δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, 0 < s → s < δ → |∑ m ∈ Finset.range (d + 1), c m * s ^ m| ≤ K * s ^ (d + 1)) :
    ∀ m ≤ d, c m = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hne
    have hpos : 0 < |c k| := abs_pos.mpr hne
    let Mtail : ℝ := |K| + ∑ j ∈ Finset.range (d + 1), |c j|
    have hMnn : 0 ≤ Mtail := add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    let s : ℝ := min (δ / 2) (min (1 / 2) (|c k| / (2 * (Mtail + 1))))
    have hs_pos : 0 < s := by
      apply lt_min (by positivity)
      apply lt_min (by norm_num)
      exact div_pos hpos (by linarith)
    have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (by linarith)
    have hs_le_half : s ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hs_le_c : s ≤ |c k| / (2 * (Mtail + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hzero_lt : ∀ j < k, c j = 0 := fun j hj => ih j hj (hj.le.trans hm)
    have hsplit : ∑ m ∈ Finset.range (d + 1), c m * s ^ m =
        c k * s ^ k + ∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), c m * s ^ m := by
      have hk_mem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      rw [← Finset.add_sum_erase _ _ hk_mem]
      congr 1
      symm
      apply Finset.sum_subset
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_erase] at hj ⊢
        exact ⟨ne_of_gt hj.2, hj.1⟩
      · intro j hj hnot
        simp only [Finset.mem_erase, Finset.mem_filter] at hj hnot
        have hlt : j < k := by
          have : ¬ (k < j) := fun hgt => hnot ⟨hj.2, hgt⟩
          omega
        rw [hzero_lt j hlt, zero_mul]
    have htail_le : |∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), c m * s ^ m| ≤
        (∑ j ∈ Finset.range (d + 1), |c j|) * s ^ (k + 1) := by
      calc |∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), c m * s ^ m|
          ≤ ∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), |c m * s ^ m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), |c m| * s ^ (k + 1) := by
            apply Finset.sum_le_sum; intro m hm'
            simp only [Finset.mem_filter] at hm'
            rw [abs_mul, abs_pow, abs_of_pos hs_pos]
            have hpow : s ^ m ≤ s ^ (k + 1) := pow_le_pow_of_le_one hs_pos.le (by linarith) hm'.2
            exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = (∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), |c m|) * s ^ (k + 1) := by
            rw [Finset.sum_mul]
        _ ≤ (∑ j ∈ Finset.range (d + 1), |c j|) * s ^ (k + 1) := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs_pos.le _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    have hmain := h s hs_pos hs_lt_δ
    rw [hsplit] at hmain
    have hpow_d : s ^ (d + 1) ≤ s ^ (k + 1) := pow_le_pow_of_le_one hs_pos.le (by linarith) (Nat.succ_le_succ hm)
    have hbound_k : |c k| * s ^ k ≤ Mtail * s ^ (k + 1) := by
      have h1 : |c k * s ^ k| ≤ |c k * s ^ k + ∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), c m * s ^ m| +
          |∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), c m * s ^ m| := by
        have := abs_sub (c k * s ^ k + ∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), c m * s ^ m)
          (∑ m ∈ (Finset.range (d + 1)).filter (fun m => k < m), c m * s ^ m)
        simpa [add_sub_cancel_right] using this
      rw [abs_mul, abs_pow, abs_of_pos hs_pos] at h1
      have hK : K * s ^ (d + 1) ≤ |K| * s ^ (k + 1) := by
        calc K * s ^ (d + 1) ≤ |K| * s ^ (d + 1) := mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hs_pos.le _)
          _ ≤ |K| * s ^ (k + 1) := mul_le_mul_of_nonneg_left hpow_d (abs_nonneg _)
      dsimp only [Mtail]; linarith
    have hdiv : |c k| ≤ Mtail * s := by
      have hsk : 0 < s ^ k := pow_pos hs_pos k
      have : |c k| * s ^ k ≤ (Mtail * s) * s ^ k := by rw [pow_succ'] at hbound_k; linarith
      exact le_of_mul_le_mul_right this hsk
    have hms : Mtail * s ≤ |c k| / 2 := by
      have h1 : Mtail * s ≤ Mtail * (|c k| / (2 * (Mtail + 1))) := mul_le_mul_of_nonneg_left hs_le_c hMnn
      have h2 : Mtail * (|c k| / (2 * (Mtail + 1))) ≤ |c k| / 2 := by
        rw [show Mtail * (|c k| / (2 * (Mtail + 1))) = (Mtail / (Mtail + 1)) * (|c k| / 2) by
          field_simp [show Mtail + 1 ≠ 0 by linarith]]
        have hfrac : Mtail / (Mtail + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith
      exact h1.trans h2
    linarith

noncomputable def N1Taylor (c : ℝ) (m : ℕ) : ℝ :=
  2 * ((1 - C.p 0) * Real.cos (2 * Real.pi * c - Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) * (2 * Real.pi) ^ m +
    C.p (Fin.last M) * Real.cos (2 * Real.pi * c * C.T - Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) *
      (2 * Real.pi * C.T) ^ m) / (m.factorial : ℝ)

noncomputable def N2Taylor (c : ℝ) (m : ℕ) : ℝ :=
  2 * (∑ j : Fin (M + 1), C.kappa j *
    Real.cos (2 * Real.pi * c * C.t j + (m : ℝ) * (Real.pi / 2)) * (2 * Real.pi * C.t j) ^ m) /
    (m.factorial : ℝ)

noncomputable def gTaylor (c : ℝ) (m : ℕ) : ℝ :=
  (2 * Real.pi * c) * C.N1Taylor c m +
    (if m = 0 then 0 else (2 * Real.pi) * C.N1Taylor c (m - 1)) +
    C.N2Taylor c m

lemma hCoreTaylor_rec {c : ℝ} (hc : 0 < c) (d : ℕ) :
    let w₀ := 2 * Real.pi * c
    ∀ m ≤ d,
      w₀ ^ 2 * C.hCoreTaylor c m +
        (if m = 0 then 0 else 2 * w₀ * (2 * Real.pi) * C.hCoreTaylor c (m - 1)) +
        (if m < 2 then 0 else (2 * Real.pi) ^ 2 * C.hCoreTaylor c (m - 2)) =
      C.gTaylor c m := by
  intro w₀
  let a : ℕ → ℝ := fun m => C.hCoreTaylor c m
  let n1 : ℕ → ℝ := fun m => C.N1Taylor c m
  let n2 : ℕ → ℝ := fun m => C.N2Taylor c m
  let lhsCoeff : ℕ → ℝ := fun m =>
    w₀ ^ 2 * a m + (if m = 0 then 0 else 2 * w₀ * (2 * Real.pi) * a (m - 1)) +
      (if m < 2 then 0 else (2 * Real.pi) ^ 2 * a (m - 2))
  let diffCoeff : ℕ → ℝ := fun m => lhsCoeff m - C.gTaylor c m
  have hpoly_lhs : ∀ s : ℝ,
      (w₀ + 2 * Real.pi * s) ^ 2 * (∑ m ∈ Finset.range (d + 1), a m * s ^ m) =
        (∑ m ∈ Finset.range (d + 1), lhsCoeff m * s ^ m) +
        (2 * w₀ * (2 * Real.pi) * a d + (2 * Real.pi) ^ 2 * (if d = 0 then 0 else a (d - 1))) * s ^ (d + 1) +
        (2 * Real.pi) ^ 2 * a d * s ^ (d + 2) := by
    intro s
    have hsq : (w₀ + 2 * Real.pi * s) ^ 2 = w₀ ^ 2 + 2 * w₀ * (2 * Real.pi) * s + (2 * Real.pi) ^ 2 * s ^ 2 := by ring
    rw [hsq]
    have hS1 : ∑ m ∈ Finset.range (d + 1), (if m = 0 then 0 else 2 * w₀ * (2 * Real.pi) * a (m - 1)) * s ^ m +
        2 * w₀ * (2 * Real.pi) * a d * s ^ (d + 1) =
        2 * w₀ * (2 * Real.pi) * s * ∑ m ∈ Finset.range (d + 1), a m * s ^ m := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, zero_mul, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro m _; rw [pow_succ]; ring
      · rw [pow_succ]; ring
    have hS2 : ∑ m ∈ Finset.range (d + 1), (if m < 2 then 0 else (2 * Real.pi) ^ 2 * a (m - 2)) * s ^ m +
        (2 * Real.pi) ^ 2 * (if d = 0 then 0 else a (d - 1)) * s ^ (d + 1) +
        (2 * Real.pi) ^ 2 * a d * s ^ (d + 2) =
        (2 * Real.pi) ^ 2 * s ^ 2 * ∑ m ∈ Finset.range (d + 1), a m * s ^ m := by
      cases d with
      | zero => simp; ring
      | succ d' =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.lt_succ_self, Nat.zero_lt_two, ite_true, zero_mul, add_zero]
        have hge : ∀ m : ℕ, ¬ (m + 2 < 2) := fun m => by omega
        have hsub2 : ∀ x : ℕ, x + 1 + 1 - 2 = x := fun x => by omega
        have hadd2 : ∀ x : ℕ, x + 1 + 1 = x + 2 := fun x => by omega
        simp only [hge, ite_false, Nat.add_sub_cancel, Nat.succ_ne_zero, hsub2, hadd2]
        rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
        have hshift : ∑ x ∈ Finset.range d', (2 * Real.pi) ^ 2 * a x * s ^ (x + 2) =
            ∑ x ∈ Finset.range d', (2 * Real.pi) ^ 2 * s ^ 2 * (a x * s ^ x) := by
          apply Finset.sum_congr rfl; intro x _; rw [pow_add]; ring
        rw [hshift]
        have hp1 : s ^ (d' + 2) = s ^ 2 * s ^ d' := by rw [pow_add]; ring
        have hp2 : s ^ (d' + 3) = s ^ 2 * s ^ (d' + 1) := by rw [pow_add]; ring
        have hd3 : d' + 1 + 2 = d' + 3 := by omega
        rw [hd3, hp1, hp2]; ring
    have hsplit_lhs : ∑ m ∈ Finset.range (d + 1), lhsCoeff m * s ^ m =
        w₀ ^ 2 * (∑ m ∈ Finset.range (d + 1), a m * s ^ m) +
        (∑ m ∈ Finset.range (d + 1), (if m = 0 then 0 else 2 * w₀ * (2 * Real.pi) * a (m - 1)) * s ^ m) +
        (∑ m ∈ Finset.range (d + 1), (if m < 2 then 0 else (2 * Real.pi) ^ 2 * a (m - 2)) * s ^ m) := by
      simp only [lhsCoeff, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 2; apply Finset.sum_congr rfl; intro m _; ring
    linarith
  have hpoly_g : ∀ s : ℝ,
      (w₀ + 2 * Real.pi * s) * (∑ m ∈ Finset.range (d + 1), n1 m * s ^ m) +
        (∑ m ∈ Finset.range (d + 1), n2 m * s ^ m) =
        (∑ m ∈ Finset.range (d + 1), C.gTaylor c m * s ^ m) +
        (2 * Real.pi) * n1 d * s ^ (d + 1) := by
    intro s
    have hS1 : ∑ m ∈ Finset.range (d + 1), (if m = 0 then 0 else 2 * Real.pi * n1 (m - 1)) * s ^ m +
        2 * Real.pi * n1 d * s ^ (d + 1) =
        2 * Real.pi * s * ∑ m ∈ Finset.range (d + 1), n1 m * s ^ m := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, zero_mul, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro m _; rw [pow_succ]; ring
      · rw [pow_succ]; ring
    have hsplit_g : ∑ m ∈ Finset.range (d + 1), C.gTaylor c m * s ^ m =
        w₀ * (∑ m ∈ Finset.range (d + 1), n1 m * s ^ m) +
        (∑ m ∈ Finset.range (d + 1), (if m = 0 then 0 else 2 * Real.pi * n1 (m - 1)) * s ^ m) +
        (∑ m ∈ Finset.range (d + 1), n2 m * s ^ m) := by
      simp only [gTaylor, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 2; apply Finset.sum_congr rfl; intro m _; dsimp only [w₀, n1]; ring
    linarith
  have hN1_rem : ∃ K1 : ℝ, ∀ s : ℝ, 0 < s →
      |C.N1 (w₀ + 2 * Real.pi * s) - ∑ m ∈ Finset.range (d + 1), n1 m * s ^ m| ≤ K1 * s ^ (d + 1) := by
    refine ⟨2 * (|1 - C.p 0| * (2 * Real.pi) ^ (d + 1) + |C.p (Fin.last M)| * (2 * Real.pi * C.T) ^ (d + 1)) /
      ((d + 1).factorial : ℝ), fun s hs => ?_⟩
    have hsin_eq : ∀ u : ℝ, Real.sin u = Real.cos (u - Real.pi / 2) := fun u => (Real.cos_sub_pi_div_two u).symm
    have hdiff : C.N1 (w₀ + 2 * Real.pi * s) - ∑ m ∈ Finset.range (d + 1), n1 m * s ^ m =
        2 * ((1 - C.p 0) * cosTail d (w₀ - Real.pi / 2) (2 * Real.pi * s) +
          C.p (Fin.last M) * cosTail d (w₀ * C.T - Real.pi / 2) (2 * Real.pi * C.T * s)) := by
      unfold N1 cosTail
      simp only [n1, N1Taylor, hsin_eq]
      have harg1 : w₀ + 2 * Real.pi * s - Real.pi / 2 = (w₀ - Real.pi / 2) + 2 * Real.pi * s := by ring
      have harg2 : (w₀ + 2 * Real.pi * s) * C.T - Real.pi / 2 = (w₀ * C.T - Real.pi / 2) + 2 * Real.pi * C.T * s := by ring
      rw [harg1, harg2]
      have hsum_eq : ∑ m ∈ Finset.range (d + 1),
          2 * ((1 - C.p 0) * Real.cos (2 * Real.pi * c - Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) * (2 * Real.pi) ^ m +
            C.p (Fin.last M) * Real.cos (2 * Real.pi * c * C.T - Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) *
              (2 * Real.pi * C.T) ^ m) / (m.factorial : ℝ) * s ^ m =
          (∑ m ∈ Finset.range (d + 1), 2 * ((1 - C.p 0) * (Real.cos (w₀ - Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) *
            (2 * Real.pi * s) ^ m / (m.factorial : ℝ)))) +
          (∑ m ∈ Finset.range (d + 1), 2 * (C.p (Fin.last M) * (Real.cos (w₀ * C.T - Real.pi / 2 + (m : ℝ) * (Real.pi / 2)) *
            (2 * Real.pi * C.T * s) ^ m / (m.factorial : ℝ)))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _
        rw [mul_pow (2 * Real.pi) s, mul_pow (2 * Real.pi * C.T) s]
        dsimp only [w₀]; ring
      rw [hsum_eq]
      simp only [mul_sub, Finset.mul_sum, mul_add]
      ring
    rw [hdiff, abs_mul, abs_of_pos two_pos]
    have ht1 := abs_cosTail_le d (w₀ - Real.pi / 2) (2 * Real.pi * s)
    have ht2 := abs_cosTail_le d (w₀ * C.T - Real.pi / 2) (2 * Real.pi * C.T * s)
    rw [abs_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hs), mul_pow] at ht1
    rw [abs_of_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) C.T_pos) hs), mul_pow] at ht2
    calc 2 * |(1 - C.p 0) * cosTail d (w₀ - Real.pi / 2) (2 * Real.pi * s) +
            C.p (Fin.last M) * cosTail d (w₀ * C.T - Real.pi / 2) (2 * Real.pi * C.T * s)|
        ≤ 2 * (|(1 - C.p 0) * cosTail d (w₀ - Real.pi / 2) (2 * Real.pi * s)| +
            |C.p (Fin.last M) * cosTail d (w₀ * C.T - Real.pi / 2) (2 * Real.pi * C.T * s)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) two_pos.le
      _ ≤ 2 * (|1 - C.p 0| * ((2 * Real.pi) ^ (d + 1) * s ^ (d + 1) / ((d + 1).factorial : ℝ)) +
            |C.p (Fin.last M)| * ((2 * Real.pi * C.T) ^ (d + 1) * s ^ (d + 1) / ((d + 1).factorial : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ two_pos.le
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ht2 (abs_nonneg _))
      _ = _ := by ring
  have hN2_rem : ∃ K2 : ℝ, ∀ s : ℝ, 0 < s →
      |C.N2 (w₀ + 2 * Real.pi * s) - ∑ m ∈ Finset.range (d + 1), n2 m * s ^ m| ≤ K2 * s ^ (d + 1) := by
    refine ⟨2 * (∑ j : Fin (M + 1), |C.kappa j| * (2 * Real.pi * C.t j) ^ (d + 1)) /
      ((d + 1).factorial : ℝ), fun s hs => ?_⟩
    have hdiff : C.N2 (w₀ + 2 * Real.pi * s) - ∑ m ∈ Finset.range (d + 1), n2 m * s ^ m =
        2 * ∑ j : Fin (M + 1), C.kappa j * cosTail d (w₀ * C.t j) (2 * Real.pi * C.t j * s) := by
      unfold N2 cosTail
      simp only [n2, N2Taylor]
      have harg : ∀ j : Fin (M + 1), (w₀ + 2 * Real.pi * s) * C.t j = w₀ * C.t j + 2 * Real.pi * C.t j * s :=
        fun j => by ring
      simp_rw [harg, mul_sub, Finset.sum_sub_distrib, mul_sub]
      congr 1
      rw [Finset.mul_sum]
      conv_rhs => arg 2; ext j; rw [Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_pow (2 * Real.pi * C.t j) s]; dsimp only [w₀]; ring
    rw [hdiff, abs_mul, abs_of_pos two_pos]
    calc 2 * |∑ j : Fin (M + 1), C.kappa j * cosTail d (w₀ * C.t j) (2 * Real.pi * C.t j * s)|
        ≤ 2 * ∑ j : Fin (M + 1), |C.kappa j| * |cosTail d (w₀ * C.t j) (2 * Real.pi * C.t j * s)| := by
          apply mul_le_mul_of_nonneg_left _ two_pos.le
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl (fun j _ => abs_mul _ _))
      _ ≤ 2 * ∑ j : Fin (M + 1), |C.kappa j| * ((2 * Real.pi * C.t j) ^ (d + 1) * s ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ two_pos.le
          apply Finset.sum_le_sum; intro j _
          have ht := abs_cosTail_le d (w₀ * C.t j) (2 * Real.pi * C.t j * s)
          have htpos : 0 < C.t j := by linarith [C.one_le_t j]
          rw [abs_of_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) htpos) hs), mul_pow] at ht
          exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
  obtain ⟨K1, hK1⟩ := hN1_rem
  obtain ⟨K2, hK2⟩ := hN2_rem
  let Kf : ℝ := 6 * (2 * Real.pi) ^ (d + 1) / ((d + 1).factorial : ℝ) * (C.T ^ (d + 2) / ((d + 2 : ℕ) : ℝ))
  let W : ℝ := w₀ + 2 * Real.pi
  let Ktot : ℝ := W ^ 2 * Kf + W * |K1| + |K2| +
    |2 * w₀ * (2 * Real.pi) * a d + (2 * Real.pi) ^ 2 * (if d = 0 then 0 else a (d - 1))| +
    |(2 * Real.pi) ^ 2 * a d| + |(2 * Real.pi) * n1 d|
  have hbigO : ∀ s : ℝ, 0 < s → s < 1 →
      |∑ m ∈ Finset.range (d + 1), diffCoeff m * s ^ m| ≤ Ktot * s ^ (d + 1) := by
    intro s hs hs1
    have hcs_pos : 0 < c + s := by linarith
    have hid := C.sq_mul_hCore_eq hcs_pos.ne'
    have hw_eq : 2 * Real.pi * (c + s) = w₀ + 2 * Real.pi * s := by dsimp only [w₀]; ring
    rw [hw_eq] at hid
    let Pf := ∑ m ∈ Finset.range (d + 1), a m * s ^ m
    let Pn1 := ∑ m ∈ Finset.range (d + 1), n1 m * s ^ m
    let Pn2 := ∑ m ∈ Finset.range (d + 1), n2 m * s ^ m
    have hdiff_id : ∑ m ∈ Finset.range (d + 1), diffCoeff m * s ^ m =
        (w₀ + 2 * Real.pi * s) ^ 2 * (Pf - C.hCore (c + s)) +
        (w₀ + 2 * Real.pi * s) * (C.N1 (w₀ + 2 * Real.pi * s) - Pn1) +
        (C.N2 (w₀ + 2 * Real.pi * s) - Pn2) -
        (2 * w₀ * (2 * Real.pi) * a d + (2 * Real.pi) ^ 2 * (if d = 0 then 0 else a (d - 1))) * s ^ (d + 1) -
        (2 * Real.pi) ^ 2 * a d * s ^ (d + 2) +
        (2 * Real.pi) * n1 d * s ^ (d + 1) := by
      have hsd : ∑ m ∈ Finset.range (d + 1), diffCoeff m * s ^ m =
          (∑ m ∈ Finset.range (d + 1), lhsCoeff m * s ^ m) -
          (∑ m ∈ Finset.range (d + 1), C.gTaylor c m * s ^ m) := by
        simp only [diffCoeff, sub_mul, Finset.sum_sub_distrib]
      have hpl := hpoly_lhs s
      have hpg := hpoly_g s
      linarith
    rw [hdiff_id]
    have hws_pos : 0 < w₀ + 2 * Real.pi * s := by dsimp only [w₀]; positivity
    have hws_le : w₀ + 2 * Real.pi * s ≤ W := by dsimp only [W]; nlinarith [Real.pi_pos]
    have hW_pos : 0 < W := lt_of_lt_of_le hws_pos hws_le
    have hf_le : |Pf - C.hCore (c + s)| ≤ Kf * s ^ (d + 1) := by
      rw [abs_sub_comm]
      have hf := C.abs_hCore_sub_taylor_le d c s
      rw [abs_of_pos hs, mul_pow (2 * Real.pi) s] at hf
      refine hf.trans_eq ?_; dsimp only [Kf]; ring
    have h1 : |(w₀ + 2 * Real.pi * s) ^ 2 * (Pf - C.hCore (c + s))| ≤ W ^ 2 * Kf * s ^ (d + 1) := by
      rw [abs_mul, abs_pow, abs_of_pos hws_pos]
      have hsq : (w₀ + 2 * Real.pi * s) ^ 2 ≤ W ^ 2 := by nlinarith
      calc (w₀ + 2 * Real.pi * s) ^ 2 * |Pf - C.hCore (c + s)|
          ≤ W ^ 2 * (Kf * s ^ (d + 1)) := mul_le_mul hsq hf_le (abs_nonneg _) (sq_nonneg W)
        _ = W ^ 2 * Kf * s ^ (d + 1) := by ring
    have h2 : |(w₀ + 2 * Real.pi * s) * (C.N1 (w₀ + 2 * Real.pi * s) - Pn1)| ≤ W * |K1| * s ^ (d + 1) := by
      rw [abs_mul, abs_of_pos hws_pos]
      have hle1 : |C.N1 (w₀ + 2 * Real.pi * s) - Pn1| ≤ |K1| * s ^ (d + 1) :=
        (hK1 s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self K1) (pow_nonneg hs.le _))
      calc (w₀ + 2 * Real.pi * s) * |C.N1 (w₀ + 2 * Real.pi * s) - Pn1|
          ≤ W * (|K1| * s ^ (d + 1)) := mul_le_mul hws_le hle1 (abs_nonneg _) hW_pos.le
        _ = W * |K1| * s ^ (d + 1) := by ring
    have h3 : |C.N2 (w₀ + 2 * Real.pi * s) - Pn2| ≤ |K2| * s ^ (d + 1) :=
      (hK2 s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self K2) (pow_nonneg hs.le _))
    have h4 : |((2 * w₀ * (2 * Real.pi) * a d + (2 * Real.pi) ^ 2 * (if d = 0 then 0 else a (d - 1))) * s ^ (d + 1))| =
        |2 * w₀ * (2 * Real.pi) * a d + (2 * Real.pi) ^ 2 * (if d = 0 then 0 else a (d - 1))| * s ^ (d + 1) := by
      rw [abs_mul, abs_pow, abs_of_pos hs]
    have h5 : |((2 * Real.pi) ^ 2 * a d * s ^ (d + 2))| ≤ |(2 * Real.pi) ^ 2 * a d| * s ^ (d + 1) := by
      rw [abs_mul, abs_pow, abs_of_pos hs]
      have hsp : s ^ (d + 2) ≤ s ^ (d + 1) := pow_le_pow_of_le_one hs.le hs1.le (Nat.le_succ _)
      exact mul_le_mul_of_nonneg_left hsp (abs_nonneg _)
    have h6 : |(2 * Real.pi * n1 d * s ^ (d + 1))| = |2 * Real.pi * n1 d| * s ^ (d + 1) := by
      rw [abs_mul, abs_pow, abs_of_pos hs]
    have htri : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
        |x1 + x2 + x3 - x4 - x5 + x6| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by
      intro x1 x2 x3 x4 x5 x6
      calc |x1 + x2 + x3 - x4 - x5 + x6|
          ≤ |x1 + x2 + x3 - x4 - x5| + |x6| := abs_add_le _ _
        _ ≤ |x1 + x2 + x3 - x4| + |x5| + |x6| := by linarith [abs_sub (x1 + x2 + x3 - x4) x5]
        _ ≤ |x1 + x2 + x3| + |x4| + |x5| + |x6| := by linarith [abs_sub (x1 + x2 + x3) x4]
        _ ≤ |x1 + x2| + |x3| + |x4| + |x5| + |x6| := by linarith [abs_add_le (x1 + x2) x3]
        _ ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by linarith [abs_add_le x1 x2]
    refine (htri _ _ _ _ _ _).trans ?_
    dsimp only [Ktot]
    linarith [h1, h2, h3, h4, h5, h6]
  intro m hm
  have h0 := poly_coeff_eq_zero_of_bigO one_pos hbigO m hm
  dsimp only [diffCoeff, lhsCoeff] at h0
  linarith

end DualCert

end ErdosC97a
