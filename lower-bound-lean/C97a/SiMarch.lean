module

public import C97a.SiMarchCore
public import C97a.SiMarch0
public import C97a.SiMarch1
public import C97a.SiMarch2
public import C97a.SiMarch3
public import C97a.SiMarch4
public import C97a.SiMarch5
public import C97a.SiMarch6
public import C97a.SiMarch7
public import C97a.SiMarch8
public import C97a.SiMarch9
public import C97a.SiMarch10
public import C97a.SiMarch11
public import C97a.SiMarch12
public import C97a.SiMarch13


@[expose] public section

open Real Finset

namespace ErdosC97a

private lemma anchor_ok_all (k : Fin certK) : checkAnchors k.val = true := by
  have hk := k.isLt
  unfold certK at hk
  interval_cases h : k.val
  · exact anchor_ok_0
  · exact anchor_ok_1
  · exact anchor_ok_2
  · exact anchor_ok_3
  · exact anchor_ok_4
  · exact anchor_ok_5
  · exact anchor_ok_6
  · exact anchor_ok_7
  · exact anchor_ok_8
  · exact anchor_ok_9
  · exact anchor_ok_10
  · exact anchor_ok_11
  · exact anchor_ok_12
  · exact anchor_ok_13

lemma vMkCosSin_mem (k : Fin certK) :
    (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)).Mem S108
      (Real.cos (48 * Real.pi * (c97aCert.y k - ((2 * jumpMkArr.getD k.val 0 + 1 : ℕ) : ℝ) / 64)))
      (Real.sin (48 * Real.pi * (c97aCert.y k - ((2 * jumpMkArr.getD k.val 0 + 1 : ℕ) : ℝ) / 64))) := by
  have h := anchor_ok_all k
  unfold checkAnchors at h
  simp only [Bool.and_eq_true] at h
  have hcs := DIv.mem_cosSin108 (mem_v0Minus108 k (jumpMkArr.getD k.val 0))
  exact ⟨mem_of_checkDIvSub S108_pos hcs.1 h.1.1.1, mem_of_checkDIvSub S108_pos hcs.2 h.1.1.2⟩


lemma siL_mem (k : Fin certK) :
    (siLArr.getD k.val ⟨0, 0⟩).Mem S108
      (Si (48 * Real.pi * (c97aCert.y k - (jumpMkArr.getD k.val 0 : ℝ) / 32))) := by
  have h := anchor_ok_all k
  unfold checkAnchors at h
  simp only [Bool.and_eq_true] at h
  exact mem_of_checkDIvSub S108_pos (mem_siMaclaurin S108_pos (by decide) (mem_vEdgeMinus108 k _)) h.1.2

lemma siR_mem (k : Fin certK) :
    (siRArr.getD k.val ⟨0, 0⟩).Mem S108
      (Si (48 * Real.pi * (c97aCert.y k - ((jumpMkArr.getD k.val 0 + 1 : ℕ) : ℝ) / 32))) := by
  have h := anchor_ok_all k
  unfold checkAnchors at h
  simp only [Bool.and_eq_true] at h
  exact mem_of_checkDIvSub S108_pos (mem_siMaclaurin S108_pos (by decide) (mem_vEdgeMinus108 k _)) h.2

lemma cosSin_v0Plus_mem (k : Fin certK) (m : ℕ) :
    (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((m + jumpMkArr.getD k.val 0 + 1) % 4)).Mem S108
      (Real.cos (48 * Real.pi * (c97aCert.y k + ((2 * m + 1 : ℕ) : ℝ) / 64)))
      (Real.sin (48 * Real.pi * (c97aCert.y k + ((2 * m + 1 : ℕ) : ℝ) / 64))) := by
  have h1 := mem_rotN (vMkCosSin_mem k) (m + jumpMkArr.getD k.val 0 + 1)
  have hrot : rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((m + jumpMkArr.getD k.val 0 + 1) % 4) =
      rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) (m + jumpMkArr.getD k.val 0 + 1) := by
    unfold rotN; simp
  rw [hrot]
  convert h1 using 2 <;> (push_cast; ring)

lemma cosSin_v0Minus_lt_mem (k : Fin certK) {m : ℕ} (hm : m < jumpMkArr.getD k.val 0) :
    (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((jumpMkArr.getD k.val 0 - m) % 4)).Mem S108
      (Real.cos (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64)))
      (Real.sin (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64))) := by
  have h1 := mem_rotN (vMkCosSin_mem k) (jumpMkArr.getD k.val 0 - m)
  have hrot : rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((jumpMkArr.getD k.val 0 - m) % 4) =
      rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) (jumpMkArr.getD k.val 0 - m) := by
    unfold rotN; simp
  rw [hrot]
  have hsub : ((jumpMkArr.getD k.val 0 - m : ℕ) : ℝ) = (jumpMkArr.getD k.val 0 : ℝ) - (m : ℝ) :=
    Nat.cast_sub (le_of_lt hm)
  rw [hsub] at h1
  convert h1 using 2 <;> (push_cast; ring)

lemma cosSin_v0Minus_gt_mem (k : Fin certK) {m : ℕ} (hm : jumpMkArr.getD k.val 0 < m) :
    (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((4 - (m - jumpMkArr.getD k.val 0) % 4) % 4)).Mem S108
      (Real.cos (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64)))
      (Real.sin (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64))) := by
  have h1 := mem_rotN_neg (vMkCosSin_mem k) (m - jumpMkArr.getD k.val 0)
  have hsub : ((m - jumpMkArr.getD k.val 0 : ℕ) : ℝ) = (m : ℝ) - (jumpMkArr.getD k.val 0 : ℝ) :=
    Nat.cast_sub (le_of_lt hm)
  rw [hsub] at h1
  convert h1 using 2 <;> (push_cast; ring)


lemma marchPlus_spec (k : Fin certK) :
    ∀ (steps m : ℕ) (cur : DIv),
      cur.Mem S108 (Si (48 * Real.pi * (c97aCert.y k + (m : ℝ) / 32))) →
      (marchPlus k.val steps m cur).1 = true →
      (marchPlus k.val steps m cur).2.Mem S108 (Si (48 * Real.pi * (c97aCert.y k + ((m + steps : ℕ) : ℝ) / 32)))
  | 0, m, cur, hcur, _ => by simpa [marchPlus] using hcur
  | steps + 1, m, cur, hcur, hok => by
    unfold marchPlus at hok ⊢
    dsimp only at hok ⊢
    split_ifs at hok ⊢ with hnz
    · have hcur' : cur.Mem S108 (Si (48 * Real.pi * (c97aCert.y k + ((2 * m + 1 : ℕ) : ℝ) / 64) - 3 * Real.pi / 4)) := by
        convert hcur using 2; push_cast; ring
      have hstep := mem_siStepUpFast (mem_v0Plus108 k m) (nz_of_ile_or hnz) (cosSin_v0Plus_mem k m) hcur'
      have hstep' : (siStepUpFast (v0Plus108 k.val m) (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((m + jumpMkArr.getD k.val 0 + 1) % 4)) cur).Mem S108
          (Si (48 * Real.pi * (c97aCert.y k + ((m + 1 : ℕ) : ℝ) / 32))) := by
        convert hstep using 2; push_cast; ring
      have hih := marchPlus_spec k steps (m + 1) _ hstep' hok
      have heq : m + 1 + steps = m + (steps + 1) := by omega
      rwa [heq] at hih

lemma marchMinusDown_spec (k : Fin certK) :
    ∀ (steps mTop : ℕ) (cur : DIv),
      steps ≤ mTop → mTop ≤ jumpMkArr.getD k.val 0 →
      cur.Mem S108 (Si (48 * Real.pi * (c97aCert.y k - (mTop : ℝ) / 32))) →
      (marchMinusDown k.val steps mTop cur).1 = true →
      (marchMinusDown k.val steps mTop cur).2.Mem S108
        (Si (48 * Real.pi * (c97aCert.y k - ((mTop - steps : ℕ) : ℝ) / 32)))
  | 0, mTop, cur, _, _, hcur, _ => by simpa [marchMinusDown] using hcur
  | steps + 1, mTop, cur, hst, hle, hcur, hok => by
    unfold marchMinusDown at hok ⊢
    dsimp only at hok ⊢
    split_ifs at hok ⊢ with hnz
    · have hmlt : mTop - 1 < jumpMkArr.getD k.val 0 := by omega
      have hcur' : cur.Mem S108 (Si (48 * Real.pi * (c97aCert.y k - ((2 * (mTop - 1) + 1 : ℕ) : ℝ) / 64) - 3 * Real.pi / 4)) := by
        have hm1 : ((mTop - 1 : ℕ) : ℝ) = (mTop : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ mTop by omega)
        convert hcur using 2; push_cast; rw [hm1]; ring
      have hstep := mem_siStepUpFast (mem_v0Minus108 k (mTop - 1)) (nz_of_ile_or hnz) (cosSin_v0Minus_lt_mem k hmlt) hcur'
      have hstep' : (siStepUpFast (v0Minus108 k.val (mTop - 1)) (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((jumpMkArr.getD k.val 0 - (mTop - 1)) % 4)) cur).Mem S108
          (Si (48 * Real.pi * (c97aCert.y k - ((mTop - 1 : ℕ) : ℝ) / 32))) := by
        convert hstep using 2; push_cast; ring
      have hih := marchMinusDown_spec k steps (mTop - 1) _ (by omega) (by omega) hstep' hok
      have heq : mTop - 1 - steps = mTop - (steps + 1) := by omega
      rwa [heq] at hih

lemma marchMinusUp_spec (k : Fin certK) :
    ∀ (steps m : ℕ) (cur : DIv),
      jumpMkArr.getD k.val 0 < m →
      cur.Mem S108 (Si (48 * Real.pi * (c97aCert.y k - (m : ℝ) / 32))) →
      (marchMinusUp k.val steps m cur).1 = true →
      (marchMinusUp k.val steps m cur).2.Mem S108
        (Si (48 * Real.pi * (c97aCert.y k - ((m + steps : ℕ) : ℝ) / 32)))
  | 0, m, cur, _, hcur, _ => by simpa [marchMinusUp] using hcur
  | steps + 1, m, cur, hgt, hcur, hok => by
    unfold marchMinusUp at hok ⊢
    dsimp only at hok ⊢
    split_ifs at hok ⊢ with hnz
    · have hcur' : cur.Mem S108 (Si (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64) + 3 * Real.pi / 4)) := by
        convert hcur using 2; push_cast; ring
      have hstep := mem_siStepDownFast (mem_v0Minus108 k m) (nz_of_ile_or hnz) (cosSin_v0Minus_gt_mem k hgt) hcur'
      have hstep' : (siStepDownFast (v0Minus108 k.val m) (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((4 - (m - jumpMkArr.getD k.val 0) % 4) % 4)) cur).Mem S108
          (Si (48 * Real.pi * (c97aCert.y k - ((m + 1 : ℕ) : ℝ) / 32))) := by
        convert hstep using 2; push_cast; ring
      have hih := marchMinusUp_spec k steps (m + 1) _ (by omega) hstep' hok
      have heq : m + 1 + steps = m + (steps + 1) := by omega
      rwa [heq] at hih


private lemma checkJumpBdy_all (k : Fin certK) : checkJumpBdy k.val = true := by
  have hk := k.isLt; unfold certK at hk
  interval_cases h : k.val
  · exact jbdy_ok_0
  · exact jbdy_ok_1
  · exact jbdy_ok_2
  · exact jbdy_ok_3
  · exact jbdy_ok_4
  · exact jbdy_ok_5
  · exact jbdy_ok_6
  · exact jbdy_ok_7
  · exact jbdy_ok_8
  · exact jbdy_ok_9
  · exact jbdy_ok_10
  · exact jbdy_ok_11
  · exact jbdy_ok_12
  · exact jbdy_ok_13


private lemma checkPlusBlock_all (k : Fin certK) (b : ℕ) (hb : b < 80) : checkPlusBlock k.val b = true := by
  have hk := k.isLt; unfold certK at hk
  interval_cases hk_eq : k.val
  · exact checkPlusBlock_k0 b hb
  · exact checkPlusBlock_k1 b hb
  · exact checkPlusBlock_k2 b hb
  · exact checkPlusBlock_k3 b hb
  · exact checkPlusBlock_k4 b hb
  · exact checkPlusBlock_k5 b hb
  · exact checkPlusBlock_k6 b hb
  · exact checkPlusBlock_k7 b hb
  · exact checkPlusBlock_k8 b hb
  · exact checkPlusBlock_k9 b hb
  · exact checkPlusBlock_k10 b hb
  · exact checkPlusBlock_k11 b hb
  · exact checkPlusBlock_k12 b hb
  · exact checkPlusBlock_k13 b hb

private lemma checkMinusDownBlock_all (k : Fin certK) (b : ℕ) (hb : b < jumpMkArr.getD k.val 0 / 4) :
    checkMinusDownBlock k.val b = true := by
  have hk := k.isLt; unfold certK at hk
  interval_cases hk_eq : k.val
  · exact checkMinusDownBlock_k0 b hb
  · exact checkMinusDownBlock_k1 b hb
  · exact checkMinusDownBlock_k2 b hb
  · exact checkMinusDownBlock_k3 b hb
  · exact checkMinusDownBlock_k4 b hb
  · exact checkMinusDownBlock_k5 b hb
  · exact checkMinusDownBlock_k6 b hb
  · exact checkMinusDownBlock_k7 b hb
  · exact checkMinusDownBlock_k8 b hb
  · exact checkMinusDownBlock_k9 b hb
  · exact checkMinusDownBlock_k10 b hb
  · exact checkMinusDownBlock_k11 b hb
  · exact checkMinusDownBlock_k12 b hb
  · exact checkMinusDownBlock_k13 b hb

private lemma checkMinusUpBlock_all (k : Fin certK) (b : ℕ)
    (hb1 : jumpMkArr.getD k.val 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock k.val b = true := by
  have hk := k.isLt; unfold certK at hk
  interval_cases hk_eq : k.val
  · exact checkMinusUpBlock_k0 b hb1 hb2
  · exact checkMinusUpBlock_k1 b hb1 hb2
  · exact checkMinusUpBlock_k2 b hb1 hb2
  · exact checkMinusUpBlock_k3 b hb1 hb2
  · exact checkMinusUpBlock_k4 b hb1 hb2
  · exact checkMinusUpBlock_k5 b hb1 hb2
  · exact checkMinusUpBlock_k6 b hb1 hb2
  · exact checkMinusUpBlock_k7 b hb1 hb2
  · exact checkMinusUpBlock_k8 b hb1 hb2
  · exact checkMinusUpBlock_k9 b hb1 hb2
  · exact checkMinusUpBlock_k10 b hb1 hb2
  · exact checkMinusUpBlock_k11 b hb1 hb2
  · exact checkMinusUpBlock_k12 b hb1 hb2
  · exact checkMinusUpBlock_k13 b hb1 hb2


private lemma jump_bdy_mem (k : Fin certK) :
    let bk := jumpMkArr.getD k.val 0 / 4
    (getSiMinusBdy k.val bk).Mem S108 (Si (48 * Real.pi * (c97aCert.y k - ((4 * bk : ℕ) : ℝ) / 32))) ∧
    (getSiMinusBdy k.val (bk + 1)).Mem S108 (Si (48 * Real.pi * (c97aCert.y k - ((4 * (bk + 1) : ℕ) : ℝ) / 32))) := by
  set mk := jumpMkArr.getD k.val 0
  set bk := mk / 4
  have h := checkJumpBdy_all k
  unfold checkJumpBdy at h
  dsimp only at h
  cases hmrL : marchMinusDown k.val (mk - 4 * bk) mk (siLArr.getD k.val ⟨0, 0⟩) with
  | mk okL finL =>
    cases hmrR : marchMinusUp k.val (4 * (bk + 1) - (mk + 1)) (mk + 1) (siRArr.getD k.val ⟨0, 0⟩) with
    | mk okR finR =>
      rw [hmrL, hmrR] at h
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      have hL := marchMinusDown_spec k (mk - 4 * bk) mk (siLArr.getD k.val ⟨0, 0⟩) (by omega) (le_refl _) (siL_mem k) (by rw [hmrL]; exact h.1.1.1.1)
      rw [hmrL] at hL
      have heqL : mk - (mk - 4 * bk) = 4 * bk := by omega
      rw [heqL] at hL
      have hR := marchMinusUp_spec k (4 * (bk + 1) - (mk + 1)) (mk + 1) (siRArr.getD k.val ⟨0, 0⟩) (by omega) (siR_mem k) (by rw [hmrR]; exact h.1.1.2)
      rw [hmrR] at hR
      have heqR : mk + 1 + (4 * (bk + 1) - (mk + 1)) = 4 * (bk + 1) := by omega
      rw [heqR] at hR
      exact ⟨mem_of_checkDIvSub S108_pos hL h.1.1.1.2, mem_of_checkDIvSub S108_pos hR h.1.2⟩

theorem siMinusBdy_mem (k : Fin certK) :
    ∀ b ≤ 80, (getSiMinusBdy k.val b).Mem S108
      (Si (48 * Real.pi * (c97aCert.y k - ((4 * b : ℕ) : ℝ) / 32))) := by
  set bk := jumpMkArr.getD k.val 0 / 4
  have hjb := jump_bdy_mem k
  have hdown : ∀ d, d ≤ bk →
      (getSiMinusBdy k.val (bk - d)).Mem S108
        (Si (48 * Real.pi * (c97aCert.y k - ((4 * (bk - d) : ℕ) : ℝ) / 32))) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero]; exact hjb.1
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hbl := checkMinusDownBlock_all k (bk - (d + 1)) (by omega)
      unfold checkMinusDownBlock at hbl
      have heq1 : bk - (d + 1) + 1 = bk - d := by omega
      rw [heq1] at hbl
      cases hmr : marchMinusDown k.val 4 (4 * (bk - d)) (getSiMinusBdy k.val (bk - d)) with
      | mk ok fin =>
        rw [hmr] at hbl
        simp only [Bool.and_eq_true] at hbl
        have hstep := marchMinusDown_spec k 4 (4 * (bk - d)) (getSiMinusBdy k.val (bk - d))
          (by omega) (by omega) hprev (by rw [hmr]; exact hbl.1)
        rw [hmr] at hstep
        have heq2 : 4 * (bk - d) - 4 = 4 * (bk - (d + 1)) := by omega
        rw [heq2] at hstep
        exact mem_of_checkDIvSub S108_pos hstep hbl.2
  have hup : ∀ d, bk + 1 + d ≤ 80 →
      (getSiMinusBdy k.val (bk + 1 + d)).Mem S108
        (Si (48 * Real.pi * (c97aCert.y k - ((4 * (bk + 1 + d) : ℕ) : ℝ) / 32))) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero]; exact hjb.2
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hbl := checkMinusUpBlock_all k (bk + 1 + d) (by omega) (by omega)
      unfold checkMinusUpBlock at hbl
      cases hmr : marchMinusUp k.val 4 (4 * (bk + 1 + d)) (getSiMinusBdy k.val (bk + 1 + d)) with
      | mk ok fin =>
        rw [hmr] at hbl
        simp only [Bool.and_eq_true] at hbl
        have hstep := marchMinusUp_spec k 4 (4 * (bk + 1 + d)) (getSiMinusBdy k.val (bk + 1 + d))
          (by omega) hprev (by rw [hmr]; exact hbl.1)
        rw [hmr] at hstep
        have heq2 : 4 * (bk + 1 + d) + 4 = 4 * (bk + 1 + (d + 1)) := by omega
        rw [heq2] at hstep
        have heq3 : bk + 1 + d + 1 = bk + 1 + (d + 1) := by omega
        rw [heq3] at hbl
        exact mem_of_checkDIvSub S108_pos hstep hbl.2
  intro b hb
  by_cases hle : b ≤ bk
  · have h := hdown (bk - b) (by omega)
    rwa [show bk - (bk - b) = b by omega] at h
  · have h := hup (b - (bk + 1)) (by omega)
    rwa [show bk + 1 + (b - (bk + 1)) = b by omega] at h

theorem siPlusBdy_mem (k : Fin certK) :
    ∀ b ≤ 80, (getSiPlusBdy k.val b).Mem S108
      (Si (48 * Real.pi * (c97aCert.y k + ((4 * b : ℕ) : ℝ) / 32))) := by
  intro b
  induction b with
  | zero =>
    intro _
    have h0 := siMinusBdy_mem k 0 (Nat.zero_le _)
    have hjb := checkJumpBdy_all k
    set mk := jumpMkArr.getD k.val 0
    set bk := mk / 4
    unfold checkJumpBdy at hjb
    dsimp only at hjb
    cases hmrL : marchMinusDown k.val (mk - 4 * bk) mk (siLArr.getD k.val ⟨0, 0⟩) with
    | mk okL finL =>
      cases hmrR : marchMinusUp k.val (4 * (bk + 1) - (mk + 1)) (mk + 1) (siRArr.getD k.val ⟨0, 0⟩) with
      | mk okR finR =>
        rw [hmrL, hmrR] at hjb
        dsimp only at hjb
        simp only [Bool.and_eq_true] at hjb
        have h0' : (getSiMinusBdy k.val 0).Mem S108 (Si (48 * Real.pi * (c97aCert.y k + ((4 * 0 : ℕ) : ℝ) / 32))) := by
          simpa using h0
        exact mem_of_checkDIvSub S108_pos h0' hjb.2
  | succ b ih =>
    intro hb
    have hprev := ih (by omega)
    have hbl := checkPlusBlock_all k b (by omega)
    unfold checkPlusBlock at hbl
    cases hmr : marchPlus k.val 4 (4 * b) (getSiPlusBdy k.val b) with
    | mk ok fin =>
      rw [hmr] at hbl
      simp only [Bool.and_eq_true] at hbl
      have hstep := marchPlus_spec k 4 (4 * b) (getSiPlusBdy k.val b) hprev (by rw [hmr]; exact hbl.1)
      rw [hmr] at hstep
      have heq : 4 * b + 4 = 4 * (b + 1) := by omega
      rw [heq] at hstep
      exact mem_of_checkDIvSub S108_pos hstep hbl.2

end ErdosC97a
