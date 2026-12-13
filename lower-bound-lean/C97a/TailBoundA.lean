module

public import C97a.CertData
public import C97a.DyadicFFT


@[expose] public section

open Real Finset

namespace ErdosC97a

private def piLo48 : Int := DIv.piIv48.lo

private lemma piLo48_pos : (0 : Int) < piLo48 := by decide

private lemma piLo48_le_pi : (piLo48 : ℝ) / (S48 : ℝ) ≤ Real.pi :=
  DIv.mem_piIv48.1

private def w64Lo : Int := 128 * piLo48

private lemma w64Lo_pos : (0 : Int) < w64Lo := by decide

private lemma w64Lo_le_w {x : ℝ} (hx : 64 ≤ x) :
    (w64Lo : ℝ) / (S48 : ℝ) ≤ 2 * Real.pi * x := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by exact_mod_cast S48_pos
  have hpi := piLo48_le_pi
  have h1 : (w64Lo : ℝ) / (S48 : ℝ) = 128 * ((piLo48 : ℝ) / (S48 : ℝ)) := by
    unfold w64Lo; push_cast; ring
  rw [h1]
  have hpi_nn : (0 : ℝ) ≤ (piLo48 : ℝ) / (S48 : ℝ) := div_nonneg (by exact_mod_cast piLo48_pos.le) hS.le
  nlinarith

private def ceilDivNN (a b : Int) : Int := (a + b - 1) / b

private lemma le_ceilDivNN {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNN a b : ℝ) := by
  unfold ceilDivNN
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hm := Int.mul_ediv_add_emod (a + b - 1) b
  have hlt := Int.emod_lt_of_pos (a + b - 1) hb
  have hint : a ≤ ((a + b - 1) / b) * b := by nlinarith
  exact_mod_cast hint

private def iabs (x : Int) : Int := if 0 ≤ x then x else -x

private lemma iabs_cast (x : Int) : (iabs x : ℝ) = |(x : ℝ)| := by
  unfold iabs
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h)]
  · have hlt : x < 0 := by omega
    rw [abs_of_neg (by exact_mod_cast hlt)]; push_cast; rfl

private def segBound48 (j : ℕ) : Int :=
  let dp := iabs (pGet (j + 1) - pGet j)
  let dt := tGet (j + 1) - tGet j
  let b1 := ceilDivNN (dp * S48) certDP
  let b2 := ceilDivNN (2 * dp * certDT * S48 * S48) (certDP * dt * w64Lo)
  min b1 b2

private def sumSegBound (lo hi : ℕ) : ℕ → Int
  | 0 => if lo < hi then segBound48 lo else 0
  | dep + 1 =>
    if hi ≤ lo then 0
    else if lo + 1 = hi then segBound48 lo
    else
      let mid := (lo + hi) / 2
      sumSegBound lo mid dep + sumSegBound mid hi dep

private lemma sumSegBound_eq_finset : ∀ (dep lo hi : ℕ), hi - lo ≤ 2 ^ dep →
    sumSegBound lo hi dep = ∑ j ∈ Finset.Ico lo hi, segBound48 j
  | 0, lo, hi, hle => by
    unfold sumSegBound
    split_ifs with hlt
    · have : Finset.Ico lo hi = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [this, Finset.sum_singleton]
    · rw [Finset.Ico_eq_empty hlt, Finset.sum_empty]
  | dep + 1, lo, hi, hle => by
    unfold sumSegBound
    split_ifs with h1 h2
    · rw [Finset.Ico_eq_empty (not_lt.mpr h1), Finset.sum_empty]
    · have : Finset.Ico lo hi = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [this, Finset.sum_singleton]
    · set mid := (lo + hi) / 2
      have hlo_m : lo ≤ mid := by omega
      have hm_hi : mid ≤ hi := by omega
      have hp : 2 ^ (dep + 1) = 2 * 2 ^ dep := by rw [pow_succ']
      dsimp only
      rw [sumSegBound_eq_finset dep lo mid (by omega), sumSegBound_eq_finset dep mid hi (by omega),
          Finset.sum_Ico_consecutive _ hlo_m hm_hi]

private def siTailBound48 (k : ℕ) : Int :=
  let ak := iabs (aNumArr.getD k 0)
  let yk := yNumArr.getD k 0
  ceilDivNN (ak * S48 * S48 * S48) (piLo48 * piLo48 * 24 * (64 * certDP - yk))

private def sumSiTail : ℕ → Int
  | 0 => 0
  | k + 1 => sumSiTail k + siTailBound48 k

private lemma sumSiTail_eq_finset : ∀ n : ℕ, sumSiTail n = ∑ k ∈ Finset.range n, siTailBound48 k
  | 0 => rfl
  | k + 1 => by rw [sumSiTail, sumSiTail_eq_finset k, Finset.sum_range_succ]

private def segPart0 : Int := sumSegBound 0 384 9
private def segPart1 : Int := sumSegBound 384 768 9
private def segPart2 : Int := sumSegBound 768 1152 9
private def segPart3 : Int := sumSegBound 1152 certM 9

private lemma segPart0_ub : segPart0 ≤ 40500000000000000 := by decide
private lemma segPart1_ub : segPart1 ≤ 12600000000000000 := by decide
private lemma segPart2_ub : segPart2 ≤ 4100000000000000 := by decide
private lemma segPart3_ub : segPart3 ≤ 2100000000000000 := by decide

private def totalBoundA48 : Int :=
  let bdy := ceilDivNN ((iabs (certDP - pGet 0) + iabs (pGet certM)) * S48) certDP
  let innerSum := bdy + (40500000000000000 + 12600000000000000 + 4100000000000000 + 2100000000000000)
  let hcUb := ceilDivNN (2 * innerSum * S48) w64Lo
  let siUb := sumSiTail certK
  hcUb + siUb

private lemma y_lt_64 : ∀ k : Fin certK, yNum k < 64 * certDP := by decide

private lemma totalBoundA48_lt_B :
    totalBoundA48 * 10000000000 ≤ 11750175505 * S48 := by decide

theorem abs_hTotal_le_B_of_ge_64 {x : ℝ} (hx : 64 ≤ x) :
    |c97aCert.hTotal x| ≤ B_bound := by
  have hx_pos : 0 < x := by linarith
  have hy_lt : ∀ k : Fin certK, c97aCert.y k < x := by
    intro k
    have hk : c97aCert.y k < 64 := by
      change (yNum k : ℝ) / (certDP : ℝ) < 64
      rw [div_lt_iff₀ certDP_pos]
      exact_mod_cast y_lt_64 k
    linarith
  have hBA := c97aCert.abs_hTotal_le_boundA hx_pos hy_lt
  dsimp only at hBA
  have hS : (0 : ℝ) < (S48 : ℝ) := by exact_mod_cast S48_pos
  have hw64 : (0 : ℝ) < (w64Lo : ℝ) / (S48 : ℝ) := div_pos (by exact_mod_cast w64Lo_pos) hS
  have hw_le : (w64Lo : ℝ) / (S48 : ℝ) ≤ 2 * Real.pi * x := w64Lo_le_w hx
  have hw_pos : 0 < 2 * Real.pi * x := lt_of_lt_of_le hw64 hw_le
  have hbdy_le : |1 - c97aCert.p 0| + |c97aCert.p (Fin.last certM)| ≤
      (ceilDivNN ((iabs (certDP - pGet 0) + iabs (pGet certM)) * S48) certDP : ℝ) / (S48 : ℝ) := by
    have h0 : |1 - c97aCert.p 0| = (iabs (certDP - pGet 0) : ℝ) / (certDP : ℝ) := by
      change |1 - (pNum 0 : ℝ) / (certDP : ℝ)| = _
      have hget : pGet 0 = pNum 0 := rfl
      rw [hget, show (1 : ℝ) - (pNum 0 : ℝ) / (certDP : ℝ) = ((certDP - pNum 0 : Int) : ℝ) / (certDP : ℝ) by
        push_cast; field_simp [certDP_pos.ne']]
      rw [abs_div, abs_of_pos certDP_pos, iabs_cast]
    have hM : |c97aCert.p (Fin.last certM)| = (iabs (pGet certM) : ℝ) / (certDP : ℝ) := by
      change |(pNum (Fin.last certM) : ℝ) / (certDP : ℝ)| = _
      have hget : pGet certM = pNum (Fin.last certM) := rfl
      rw [hget, abs_div, abs_of_pos certDP_pos, iabs_cast]
    rw [h0, hM, ← add_div]
    have hceil := le_ceilDivNN (a := (iabs (certDP - pGet 0) + iabs (pGet certM)) * S48)
      (b := certDP) (by decide)
    rw [le_div_iff₀ hS]
    have heq : ((iabs (certDP - pGet 0) : ℝ) + (iabs (pGet certM) : ℝ)) / (certDP : ℝ) * (S48 : ℝ) =
        (((iabs (certDP - pGet 0) + iabs (pGet certM)) * S48 : Int) : ℝ) / (certDP : ℝ) := by
      push_cast; ring
    rw [heq]; exact hceil
  have hseg_le : ∀ j : Fin certM,
      min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x)) ≤
        (segBound48 j.val : ℝ) / (S48 : ℝ) := by
    intro j
    have hj_lt : j.val < certM := j.isLt
    have hpj : pGet j.val = pNum j.castSucc := rfl
    have hpj1 : pGet (j.val + 1) = pNum j.succ := rfl
    have htj : tGet j.val = tNum j.castSucc := rfl
    have htj1 : tGet (j.val + 1) = tNum j.succ := rfl
    have hdt_pos : (0 : Int) < tNum j.succ - tNum j.castSucc := by
      have hm := c97aCert.hmono j
      change (tNum j.castSucc : ℝ) / (certDT : ℝ) < (tNum j.succ : ℝ) / (certDT : ℝ) at hm
      have hm' : (tNum j.castSucc : ℝ) < (tNum j.succ : ℝ) := (div_lt_div_iff_of_pos_right certDT_pos).mp hm
      have : tNum j.castSucc < tNum j.succ := Int.cast_lt.mp hm'
      omega
    have hdp_eq : |c97aCert.p j.succ - c97aCert.p j.castSucc| =
        (iabs (pNum j.succ - pNum j.castSucc) : ℝ) / (certDP : ℝ) := by
      change |(pNum j.succ : ℝ) / (certDP : ℝ) - (pNum j.castSucc : ℝ) / (certDP : ℝ)| = _
      rw [← sub_div, abs_div, abs_of_pos certDP_pos, ← Int.cast_sub, iabs_cast]
    have hdt_eq : c97aCert.t j.succ - c97aCert.t j.castSucc =
        ((tNum j.succ - tNum j.castSucc : Int) : ℝ) / (certDT : ℝ) := by
      change (tNum j.succ : ℝ) / (certDT : ℝ) - (tNum j.castSucc : ℝ) / (certDT : ℝ) = _
      rw [← sub_div, Int.cast_sub]
    unfold segBound48
    rw [hpj, hpj1, htj, htj1, Int.cast_min, le_div_iff₀ hS, ← le_div_iff₀ hS]
    rw [le_div_iff₀ hS]
    apply le_min
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hS.le).trans ?_
      rw [hdp_eq]
      have hc1 := le_ceilDivNN (a := iabs (pNum j.succ - pNum j.castSucc) * S48) (b := certDP) (by decide)
      have heq : (iabs (pNum j.succ - pNum j.castSucc) : ℝ) / (certDP : ℝ) * (S48 : ℝ) =
          ((iabs (pNum j.succ - pNum j.castSucc) * S48 : Int) : ℝ) / (certDP : ℝ) := by push_cast; ring
      rw [heq]; exact hc1
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hS.le).trans ?_
      have hs_eq : |c97aCert.slope j| =
          (iabs (pNum j.succ - pNum j.castSucc) : ℝ) * (certDT : ℝ) /
            ((certDP : ℝ) * ((tNum j.succ - tNum j.castSucc : Int) : ℝ)) := by
        unfold DualCert.slope
        rw [abs_div, hdp_eq, hdt_eq, abs_of_pos (div_pos (by exact_mod_cast hdt_pos) certDT_pos)]
        have hdtR : ((tNum j.succ - tNum j.castSucc : Int) : ℝ) ≠ 0 := by exact_mod_cast hdt_pos.ne'
        field_simp [certDP_pos.ne', certDT_pos.ne', hdtR]
      have hmon : 2 * |c97aCert.slope j| / (2 * Real.pi * x) ≤ 2 * |c97aCert.slope j| / ((w64Lo : ℝ) / (S48 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hw64 hw_le
      refine (mul_le_mul_of_nonneg_right hmon hS.le).trans ?_
      rw [hs_eq]
      have hden_pos : (0 : Int) < certDP * (tNum j.succ - tNum j.castSucc) * w64Lo :=
        mul_pos (mul_pos (by decide) hdt_pos) w64Lo_pos
      have hc2 := le_ceilDivNN (a := 2 * iabs (pNum j.succ - pNum j.castSucc) * certDT * S48 * S48)
        (b := certDP * (tNum j.succ - tNum j.castSucc) * w64Lo) hden_pos
      have hdtR : ((tNum j.succ - tNum j.castSucc : Int) : ℝ) ≠ 0 := by exact_mod_cast hdt_pos.ne'
      have hwR : (w64Lo : ℝ) ≠ 0 := by exact_mod_cast w64Lo_pos.ne'
      have heq : 2 * ((iabs (pNum j.succ - pNum j.castSucc) : ℝ) * (certDT : ℝ) /
          ((certDP : ℝ) * ((tNum j.succ - tNum j.castSucc : Int) : ℝ))) / ((w64Lo : ℝ) / (S48 : ℝ)) * (S48 : ℝ) =
          ((2 * iabs (pNum j.succ - pNum j.castSucc) * certDT * S48 * S48 : Int) : ℝ) /
            ((certDP * (tNum j.succ - tNum j.castSucc) * w64Lo : Int) : ℝ) := by
        push_cast; field_simp [certDP_pos.ne', hdtR, hwR, hS.ne']
      rw [heq]; exact hc2
  have hsum_cast : ∀ (N : ℕ), ∑ j : Fin N, (segBound48 j.val : ℝ) = ((∑ j ∈ Finset.Ico 0 N, segBound48 j : Int) : ℝ) := by
    intro N; rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range (fun i => segBound48 i)]; push_cast; rfl
  have hico_split : ∑ j ∈ Finset.Ico 0 certM, segBound48 j = segPart0 + segPart1 + segPart2 + segPart3 := by
    have h0 := sumSegBound_eq_finset 9 0 384 (by decide)
    have h1 := sumSegBound_eq_finset 9 384 768 (by decide)
    have h2 := sumSegBound_eq_finset 9 768 1152 (by decide)
    have h3 := sumSegBound_eq_finset 9 1152 certM (by decide)
    unfold segPart0 segPart1 segPart2 segPart3
    rw [h0, h1, h2, h3,
        Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 384) (by decide : 384 ≤ 768),
        Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 768) (by decide : 768 ≤ 1152),
        Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 1152) (by decide : 1152 ≤ certM)]
  have hsum_seg : ∑ j : Fin certM, min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x)) ≤
      ((40500000000000000 + 12600000000000000 + 4100000000000000 + 2100000000000000 : Int) : ℝ) / (S48 : ℝ) := by
    have hleI : ∑ j ∈ Finset.Ico 0 certM, segBound48 j ≤
        40500000000000000 + 12600000000000000 + 4100000000000000 + 2100000000000000 := by
      rw [hico_split]; linarith [segPart0_ub, segPart1_ub, segPart2_ub, segPart3_ub]
    calc ∑ j : Fin certM, min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x))
        ≤ ∑ j : Fin certM, (segBound48 j.val : ℝ) / (S48 : ℝ) := Finset.sum_le_sum (fun j _ => hseg_le j)
      _ = (∑ j : Fin certM, (segBound48 j.val : ℝ)) / (S48 : ℝ) := (Finset.sum_div _ _ _).symm
      _ = ((∑ j ∈ Finset.Ico 0 certM, segBound48 j : Int) : ℝ) / (S48 : ℝ) := by rw [hsum_cast]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hleI) hS.le
  let bdy := ceilDivNN ((iabs (certDP - pGet 0) + iabs (pGet certM)) * S48) certDP
  let innerSum : Int := bdy + (40500000000000000 + 12600000000000000 + 4100000000000000 + 2100000000000000)
  have hinner_le : |1 - c97aCert.p 0| + |c97aCert.p (Fin.last certM)| +
      ∑ j : Fin certM, min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x)) ≤
      (innerSum : ℝ) / (S48 : ℝ) := by
    dsimp only [innerSum, bdy]; push_cast; rw [add_div]; linarith
  have hhc_le : (2 / (2 * Real.pi * x)) * (|1 - c97aCert.p 0| + |c97aCert.p (Fin.last certM)| +
      ∑ j : Fin certM, min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x))) ≤
      (ceilDivNN (2 * innerSum * S48) w64Lo : ℝ) / (S48 : ℝ) := by
    have hnn_in : 0 ≤ |1 - c97aCert.p 0| + |c97aCert.p (Fin.last certM)| +
        ∑ j : Fin certM, min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x)) := by
      have h1 : 0 ≤ ∑ j : Fin certM, min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x)) :=
        Finset.sum_nonneg (fun j _ => le_min (abs_nonneg _) (by positivity))
      linarith [abs_nonneg (1 - c97aCert.p 0), abs_nonneg (c97aCert.p (Fin.last certM))]
    have hinv : 2 / (2 * Real.pi * x) ≤ 2 / ((w64Lo : ℝ) / (S48 : ℝ)) :=
      div_le_div_of_nonneg_left two_pos.le hw64 hw_le
    calc (2 / (2 * Real.pi * x)) * (|1 - c97aCert.p 0| + |c97aCert.p (Fin.last certM)| +
            ∑ j : Fin certM, min |c97aCert.p j.succ - c97aCert.p j.castSucc| (2 * |c97aCert.slope j| / (2 * Real.pi * x)))
        ≤ (2 / ((w64Lo : ℝ) / (S48 : ℝ))) * ((innerSum : ℝ) / (S48 : ℝ)) :=
          mul_le_mul hinv hinner_le hnn_in (by positivity)
      _ = ((2 * innerSum * S48 : Int) : ℝ) / (w64Lo : ℝ) / (S48 : ℝ) := by
          have hwR : (w64Lo : ℝ) ≠ 0 := by exact_mod_cast w64Lo_pos.ne'
          push_cast; field_simp [hwR, hS.ne']
      _ ≤ (ceilDivNN (2 * innerSum * S48) w64Lo : ℝ) / (S48 : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNN w64Lo_pos) hS.le
  have hsi_le : ∑ k : Fin certK, |c97aCert.a k| / (Real.pi ^ 2 * c97aCert.T * (x - c97aCert.y k)) ≤
      ((∑ k ∈ Finset.range certK, siTailBound48 k : Int) : ℝ) / (S48 : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => siTailBound48 k)]
    push_cast; rw [Finset.sum_div]
    apply Finset.sum_le_sum; intro k _
    rw [c97aCert_T]
    have hak : aNumArr.getD k.val 0 = aNum k := by
      unfold aNum; simp [Array.getD, show k.val < aNumArr.size by rw [aNumArr_size]; exact k.isLt]
    have hyk : yNumArr.getD k.val 0 = yNum k := by
      unfold yNum; simp [Array.getD, show k.val < yNumArr.size by rw [yNumArr_size]; exact k.isLt]
    have h64y : (0 : Int) < 64 * certDP - yNum k := by have := y_lt_64 k; omega
    have h64yR : (0 : ℝ) < ((64 * certDP - yNum k : Int) : ℝ) / (certDP : ℝ) :=
      div_pos (by exact_mod_cast h64y) certDP_pos
    have hpi_sq : ((piLo48 : ℝ) / (S48 : ℝ)) ^ 2 ≤ Real.pi ^ 2 := by
      have h0 : 0 ≤ (piLo48 : ℝ) / (S48 : ℝ) := div_nonneg (by exact_mod_cast piLo48_pos.le) hS.le
      exact pow_le_pow_left₀ h0 piLo48_le_pi 2
    have hxy_ge : ((64 * certDP - yNum k : Int) : ℝ) / (certDP : ℝ) ≤ x - c97aCert.y k := by
      change _ ≤ x - (yNum k : ℝ) / (certDP : ℝ)
      have heq : ((64 * certDP - yNum k : Int) : ℝ) / (certDP : ℝ) = 64 - (yNum k : ℝ) / (certDP : ℝ) := by
        push_cast; field_simp [certDP_pos.ne']
      rw [heq]; linarith
    have hden_le : ((piLo48 : ℝ) / (S48 : ℝ)) ^ 2 * 24 * (((64 * certDP - yNum k : Int) : ℝ) / (certDP : ℝ)) ≤
        Real.pi ^ 2 * 24 * (x - c97aCert.y k) := by
      have h1 : ((piLo48 : ℝ) / (S48 : ℝ)) ^ 2 * 24 ≤ Real.pi ^ 2 * 24 := by linarith
      exact mul_le_mul h1 hxy_ge h64yR.le (by positivity)
    have hmon : |c97aCert.a k| / (Real.pi ^ 2 * 24 * (x - c97aCert.y k)) ≤
        |c97aCert.a k| / (((piLo48 : ℝ) / (S48 : ℝ)) ^ 2 * 24 * (((64 * certDP - yNum k : Int) : ℝ) / (certDP : ℝ))) :=
      div_le_div_of_nonneg_left (abs_nonneg _)
        (mul_pos (mul_pos (pow_pos (div_pos (by exact_mod_cast piLo48_pos) hS) 2) (by norm_num)) h64yR) hden_le
    refine hmon.trans ?_
    unfold siTailBound48
    rw [hak, hyk]
    have ha_eq : |c97aCert.a k| = (iabs (aNum k) : ℝ) / (certDP : ℝ) := by
      change |(aNum k : ℝ) / (certDP : ℝ)| = _
      rw [abs_div, abs_of_pos certDP_pos, iabs_cast]
    rw [ha_eq]
    have hdenI : (0 : Int) < piLo48 * piLo48 * 24 * (64 * certDP - yNum k) :=
      mul_pos (mul_pos (mul_pos piLo48_pos piLo48_pos) (by decide)) h64y
    have hceil := le_ceilDivNN (a := iabs (aNum k) * S48 * S48 * S48)
      (b := piLo48 * piLo48 * 24 * (64 * certDP - yNum k)) hdenI
    have hpiR : (piLo48 : ℝ) ≠ 0 := by exact_mod_cast piLo48_pos.ne'
    have h64R : ((64 * certDP - yNum k : Int) : ℝ) ≠ 0 := by exact_mod_cast h64y.ne'
    have heq : (iabs (aNum k) : ℝ) / (certDP : ℝ) /
        (((piLo48 : ℝ) / (S48 : ℝ)) ^ 2 * 24 * (((64 * certDP - yNum k : Int) : ℝ) / (certDP : ℝ))) =
        ((iabs (aNum k) * S48 * S48 * S48 : Int) : ℝ) /
          ((piLo48 * piLo48 * 24 * (64 * certDP - yNum k) : Int) : ℝ) / (S48 : ℝ) := by
      push_cast; field_simp [certDP_pos.ne', hpiR, h64R, hS.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hceil hS.le
  have htot : |c97aCert.hTotal x| ≤ (totalBoundA48 : ℝ) / (S48 : ℝ) := by
    have hsum : (totalBoundA48 : ℝ) / (S48 : ℝ) =
        (ceilDivNN (2 * innerSum * S48) w64Lo : ℝ) / (S48 : ℝ) +
        ((∑ k ∈ Finset.range certK, siTailBound48 k : Int) : ℝ) / (S48 : ℝ) := by
      unfold totalBoundA48; rw [sumSiTail_eq_finset]; dsimp only [innerSum, bdy]; push_cast; rw [add_div]
    rw [hsum]
    linarith [hBA, hhc_le, hsi_le]
  have hB_le : (totalBoundA48 : ℝ) / (S48 : ℝ) ≤ B_bound := by
    unfold B_bound
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 10000000000)]
    exact_mod_cast totalBoundA48_lt_B
  exact htot.trans hB_le

end ErdosC97a
