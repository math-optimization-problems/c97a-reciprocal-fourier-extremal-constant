module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


@[expose] public section

open Real MeasureTheory Finset

namespace ErdosC97a

lemma machin_identity : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num : (1 / 5 : ℝ) * (1 / 5) < 1)]
    congr 1; norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num : (5 / 12 : ℝ) * (5 / 12) < 1)]
    congr 1; norm_num
  have h4 : 4 * Real.arctan (1 / 5) = Real.arctan (120 / 119) := by linarith
  have h3 : Real.arctan (120 / 119) + Real.arctan (-1 / 239) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num : (120 / 119 : ℝ) * (-1 / 239) < 1)]
    congr 1; norm_num
  have hneg : Real.arctan (-1 / 239) = -Real.arctan (1 / 239) := by
    have : (-1 / 239 : ℝ) = -(1 / 239) := by ring
    rw [this, Real.arctan_neg]
  rw [h4, Real.arctan_one] at *
  linarith

def arctanInvAux : ℕ → Int → Int × Int × Int
  | 0, _ => (0, 1, 1)
  | n + 1, d =>
    let (num, oddProd, dPow) := arctanInvAux n d
    let odd : Int := (2 * n + 1 : ℕ)
    let sgn : Int := if n % 2 = 0 then 1 else -1
    ((num * odd + sgn * oddProd) * (d * d), oddProd * odd, dPow * (d * d))

def arctanInvNum (N : ℕ) (d : Int) : Int := (arctanInvAux N d).1
def arctanInvDen (N : ℕ) (d : Int) : Int := (arctanInvAux N d).2.1 * (arctanInvAux N d).2.2 * d

lemma arctanInvAux_inv (N : ℕ) {d : Int} (hd : 0 < d) :
    0 < (arctanInvAux N d).2.1 ∧ (arctanInvAux N d).2.2 = d ^ (2 * N) ∧
    ((arctanInvAux N d).1 : ℝ) / (((arctanInvAux N d).2.1 * (arctanInvAux N d).2.2 * d : Int) : ℝ) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * ((1 : ℝ) / (d : ℝ)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  induction N with
  | zero =>
    simp [arctanInvAux]
  | succ n ih =>
    rcases ih with ⟨hodd_pos, hdpow_eq, hval⟩
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hoddR : (0 : ℝ) < ((arctanInvAux n d).2.1 : ℝ) := by exact_mod_cast hodd_pos
    have hdpowR : ((arctanInvAux n d).2.2 : ℝ) = (d : ℝ) ^ (2 * n) := by exact_mod_cast hdpow_eq
    have hdpow_ne : ((arctanInvAux n d).2.2 : ℝ) ≠ 0 := by rw [hdpowR]; positivity
    have hodd_step_pos : (0 : Int) < ((2 * n + 1 : ℕ) : Int) := by positivity
    have hodd_stepR : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    refine ⟨mul_pos hodd_pos hodd_step_pos, ?_, ?_⟩
    · simp only [arctanInvAux]
      rw [hdpow_eq]
      have : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [this, pow_add, sq]
    · simp only [arctanInvAux, Finset.sum_range_succ, ← hval]
      have hsgn : (if n % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ n := by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hm : (2 * m) % 2 = 0 := by omega
          simp [hm, pow_mul]
        · have _ : (2 * m + 1) % 2 ≠ 0 := by omega
          simp [pow_succ, pow_mul]
      have hterm : ((1 : ℝ) / (d : ℝ)) ^ (2 * n + 1) = 1 / (((arctanInvAux n d).2.2 : ℝ) * (d : ℝ)) := by
        rw [one_div_pow, pow_succ, hdpowR]
      rw [hterm]
      push_cast
      rw [hsgn]
      field_simp [hdR.ne', hoddR.ne', hdpow_ne, hodd_stepR.ne']

lemma arctanInvDen_pos (N : ℕ) {d : Int} (hd : 0 < d) : 0 < arctanInvDen N d := by
  unfold arctanInvDen
  rcases arctanInvAux_inv N hd with ⟨h1, h2, _⟩
  rw [h2]
  exact mul_pos (mul_pos h1 (pow_pos hd _)) hd

lemma arctanInv_val (N : ℕ) {d : Int} (hd : 0 < d) :
    (arctanInvNum N d : ℝ) / (arctanInvDen N d : ℝ) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * ((1 : ℝ) / (d : ℝ)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  unfold arctanInvNum arctanInvDen
  exact (arctanInvAux_inv N hd).2.2

lemma arctan_sub_sum_eq (N : ℕ) (x : ℝ) :
    Real.arctan x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2) := by
  have hgeom : ∀ t : ℝ, (1 : ℝ) / (1 + t ^ 2) -
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
    intro t
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hgs := geom_sum_mul (-t ^ 2) N
    have hsum_eq : ∑ k ∈ Finset.range N, (-t ^ 2) ^ k = ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) := by
      apply Finset.sum_congr rfl; intro k _
      rw [show (-t ^ 2 : ℝ) = (-1 : ℝ) * t ^ 2 by ring, mul_pow, ← pow_mul]
    rw [hsum_eq] at hgs
    have hlhs : (-t ^ 2) ^ N = (-1 : ℝ) ^ N * t ^ (2 * N) := by
      rw [show (-t ^ 2 : ℝ) = (-1 : ℝ) * t ^ 2 by ring, mul_pow, ← pow_mul]
    rw [hlhs] at hgs
    field_simp
    linarith
  have hatan : Real.arctan x = ∫ t in (0 : ℝ)..x, (1 : ℝ) / (1 + t ^ 2) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt Real.arctan ((1 : ℝ) / (1 + t ^ 2)) t := by
      intro t _; simpa [one_div] using Real.hasDerivAt_arctan t
    have hc : Continuous (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
    rw [Real.arctan_zero, sub_zero] at h1
    exact h1.symm
  have hpoly : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      ∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) := by
    clear hgeom
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) =
          ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ n * t ^ (2 * n) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        push_cast; ring
      rw [hterm]
      have hc1 : Continuous (fun t : ℝ => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) := by fun_prop
      have hc2 : Continuous (fun t : ℝ => (-1 : ℝ) ^ n * t ^ (2 * n)) := by fun_prop
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 x) (hc2.intervalIntegrable 0 x)]
      apply intervalIntegral.integral_congr
      intro t _
      exact (Finset.sum_range_succ (fun k => (-1 : ℝ) ^ k * t ^ (2 * k)) n).symm
  rw [hatan, hpoly]
  have hc1 : Continuous (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hc2 : Continuous (fun t : ℝ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) := by fun_prop
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 x) (hc2.intervalIntegrable 0 x)]
  simp_rw [hgeom, mul_div_assoc]
  rw [intervalIntegral.integral_const_mul]

lemma arctan_le_even_sum (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  have h := arctan_sub_sum_eq (2 * m + 1) x
  have hneg : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hneg, neg_one_mul] at h
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (2 * (2 * m + 1)) / (1 + t ^ 2) :=
    intervalIntegral.integral_nonneg hx (fun t ht => div_nonneg (pow_nonneg ht.1 _) (by positivity))
  linarith

lemma odd_sum_le_arctan (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.arctan x := by
  have h := arctan_sub_sum_eq (2 * m) x
  have hpos : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [hpos, one_mul] at h
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (2 * (2 * m)) / (1 + t ^ 2) :=
    intervalIntegral.integral_nonneg hx (fun t ht => div_nonneg (pow_nonneg ht.1 _) (by positivity))
  linarith

def pi108_lo : Int := 1019505104126898525104217885171767
def pi108_hi : Int := 1019505104126898525104217885171768

def scale108 : Int := 324518553658426726783156020576256

lemma scale108_eq : (scale108 : ℝ) = (2 : ℝ) ^ (108 : ℕ) := by
  unfold scale108; norm_num

private lemma int_pi_lo :
    pi108_lo * (arctanInvDen 24 5 * arctanInvDen 9 239) <
      4 * (4 * arctanInvNum 24 5 * arctanInvDen 9 239 - arctanInvNum 9 239 * arctanInvDen 24 5) * scale108 := by
  decide

private lemma int_pi_hi :
    4 * (4 * arctanInvNum 25 5 * arctanInvDen 8 239 - arctanInvNum 8 239 * arctanInvDen 25 5) * scale108 <
      pi108_hi * (arctanInvDen 25 5 * arctanInvDen 8 239) := by
  decide

lemma pi_gt_108 : (pi108_lo : ℝ) / (scale108 : ℝ) < Real.pi := by
  have hmach := machin_identity
  have h1 := odd_sum_le_arctan 12 (x := (1 / 5 : ℝ)) (by norm_num)
  have h2 := arctan_le_even_sum 4 (x := (1 / 239 : ℝ)) (by norm_num)
  have h1' : (arctanInvNum 24 5 : ℝ) / (arctanInvDen 24 5 : ℝ) ≤ Real.arctan (1 / 5) := by
    have hv := arctanInv_val 24 (d := 5) (by decide)
    norm_num at hv
    linarith
  have h2' : Real.arctan (1 / 239) ≤ (arctanInvNum 9 239 : ℝ) / (arctanInvDen 9 239 : ℝ) := by
    have hv := arctanInv_val 9 (d := 239) (by decide)
    norm_num at hv
    linarith
  have hd1 : (0 : ℝ) < (arctanInvDen 24 5 : ℝ) := by exact_mod_cast arctanInvDen_pos 24 (d := 5) (by decide)
  have hd2 : (0 : ℝ) < (arctanInvDen 9 239 : ℝ) := by exact_mod_cast arctanInvDen_pos 9 (d := 239) (by decide)
  have hsc : (0 : ℝ) < (scale108 : ℝ) := by unfold scale108; norm_num
  have hintR : (pi108_lo : ℝ) * ((arctanInvDen 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ)) <
      4 * (4 * (arctanInvNum 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ) -
           (arctanInvNum 9 239 : ℝ) * (arctanInvDen 24 5 : ℝ)) * (scale108 : ℝ) := by
    exact_mod_cast int_pi_lo
  have hqR : (pi108_lo : ℝ) / (scale108 : ℝ) <
      4 * (4 * ((arctanInvNum 24 5 : ℝ) / (arctanInvDen 24 5 : ℝ)) -
           ((arctanInvNum 9 239 : ℝ) / (arctanInvDen 9 239 : ℝ))) := by
    have hmul : (pi108_lo : ℝ) / (scale108 : ℝ) * ((scale108 : ℝ) * (arctanInvDen 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ)) <
        4 * (4 * ((arctanInvNum 24 5 : ℝ) / (arctanInvDen 24 5 : ℝ)) -
             ((arctanInvNum 9 239 : ℝ) / (arctanInvDen 9 239 : ℝ))) *
          ((scale108 : ℝ) * (arctanInvDen 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ)) := by
      have hL : (pi108_lo : ℝ) / (scale108 : ℝ) * ((scale108 : ℝ) * (arctanInvDen 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ)) =
          (pi108_lo : ℝ) * ((arctanInvDen 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ)) := by
        field_simp [hsc.ne']
      have hR : 4 * (4 * ((arctanInvNum 24 5 : ℝ) / (arctanInvDen 24 5 : ℝ)) -
             ((arctanInvNum 9 239 : ℝ) / (arctanInvDen 9 239 : ℝ))) *
          ((scale108 : ℝ) * (arctanInvDen 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ)) =
          4 * (4 * (arctanInvNum 24 5 : ℝ) * (arctanInvDen 9 239 : ℝ) -
               (arctanInvNum 9 239 : ℝ) * (arctanInvDen 24 5 : ℝ)) * (scale108 : ℝ) := by
        field_simp [hd1.ne', hd2.ne']
      rw [hL, hR]; exact hintR
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  linarith

lemma pi_lt_108 : Real.pi < (pi108_hi : ℝ) / (scale108 : ℝ) := by
  have hmach := machin_identity
  have h1 := arctan_le_even_sum 12 (x := (1 / 5 : ℝ)) (by norm_num)
  have h2 := odd_sum_le_arctan 4 (x := (1 / 239 : ℝ)) (by norm_num)
  have h1' : Real.arctan (1 / 5) ≤ (arctanInvNum 25 5 : ℝ) / (arctanInvDen 25 5 : ℝ) := by
    have hv := arctanInv_val 25 (d := 5) (by decide)
    norm_num at hv
    linarith
  have h2' : (arctanInvNum 8 239 : ℝ) / (arctanInvDen 8 239 : ℝ) ≤ Real.arctan (1 / 239) := by
    have hv := arctanInv_val 8 (d := 239) (by decide)
    norm_num at hv
    linarith
  have hd1 : (0 : ℝ) < (arctanInvDen 25 5 : ℝ) := by exact_mod_cast arctanInvDen_pos 25 (d := 5) (by decide)
  have hd2 : (0 : ℝ) < (arctanInvDen 8 239 : ℝ) := by exact_mod_cast arctanInvDen_pos 8 (d := 239) (by decide)
  have hsc : (0 : ℝ) < (scale108 : ℝ) := by unfold scale108; norm_num
  have hintR : 4 * (4 * (arctanInvNum 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ) -
           (arctanInvNum 8 239 : ℝ) * (arctanInvDen 25 5 : ℝ)) * (scale108 : ℝ) <
      (pi108_hi : ℝ) * ((arctanInvDen 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ)) := by
    exact_mod_cast int_pi_hi
  have hqR : 4 * (4 * ((arctanInvNum 25 5 : ℝ) / (arctanInvDen 25 5 : ℝ)) -
           ((arctanInvNum 8 239 : ℝ) / (arctanInvDen 8 239 : ℝ))) <
      (pi108_hi : ℝ) / (scale108 : ℝ) := by
    have hmul : 4 * (4 * ((arctanInvNum 25 5 : ℝ) / (arctanInvDen 25 5 : ℝ)) -
             ((arctanInvNum 8 239 : ℝ) / (arctanInvDen 8 239 : ℝ))) *
          ((scale108 : ℝ) * (arctanInvDen 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ)) <
        (pi108_hi : ℝ) / (scale108 : ℝ) * ((scale108 : ℝ) * (arctanInvDen 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ)) := by
      have hR : (pi108_hi : ℝ) / (scale108 : ℝ) * ((scale108 : ℝ) * (arctanInvDen 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ)) =
          (pi108_hi : ℝ) * ((arctanInvDen 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ)) := by
        field_simp [hsc.ne']
      have hL : 4 * (4 * ((arctanInvNum 25 5 : ℝ) / (arctanInvDen 25 5 : ℝ)) -
             ((arctanInvNum 8 239 : ℝ) / (arctanInvDen 8 239 : ℝ))) *
          ((scale108 : ℝ) * (arctanInvDen 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ)) =
          4 * (4 * (arctanInvNum 25 5 : ℝ) * (arctanInvDen 8 239 : ℝ) -
               (arctanInvNum 8 239 : ℝ) * (arctanInvDen 25 5 : ℝ)) * (scale108 : ℝ) := by
        field_simp [hd1.ne', hd2.ne']
      rw [hL, hR]; exact hintR
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  linarith

end ErdosC97a
