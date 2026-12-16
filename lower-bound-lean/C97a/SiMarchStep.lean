module

public import C97a.SiMarchDefs
import C97a.CertHiCore


@[expose] public section

open Real Finset

namespace ErdosC97a

def siTaylorLoopFast (invAbs sv0 cv0 : DIv) (pos : Bool) :
    List DIv → ℕ → DIv → List DIv → List DIv
  | [], _, _, accRev => accRev.reverse
  | dpf :: dpfs, j, prevD, accRev =>
    let tr := match j % 4 with
      | 0 => sv0
      | 1 => cv0
      | 2 => fneg sv0
      | _ => fneg cv0
    let Sj := fmulPos S108 tr dpf
    let num := if j = 0 then Sj else fsub Sj (fmulPos S108 prevD Delta108Lit)
    let Dj0 := fmulPos S108 num invAbs
    match (if pos then Dj0 else fneg Dj0) with
    | ⟨dlo, dhi⟩ =>
      match fdivNat (fmulPos S108 ⟨dlo, dhi⟩ Delta108Lit) (j + 1) with
      | ⟨clo, chi⟩ =>
        siTaylorLoopFast invAbs sv0 cv0 pos dpfs (j + 1) ⟨dlo, dhi⟩ (⟨clo, chi⟩ :: accRev)

lemma siTaylorLoopFast_length (invAbs sv0 cv0 : DIv) (pos : Bool) :
    ∀ (dpfs : List DIv) (j : ℕ) (prevD : DIv) (accRev : List DIv),
      (siTaylorLoopFast invAbs sv0 cv0 pos dpfs j prevD accRev).length = accRev.length + dpfs.length
  | [], _, _, accRev => by simp [siTaylorLoopFast]
  | dpf :: dpfs, j, prevD, accRev => by
    dsimp only [siTaylorLoopFast]
    cases (if pos then fmulPos S108 _ invAbs else fneg (fmulPos S108 _ invAbs)) with | mk dlo dhi =>
    cases fdivNat (fmulPos S108 ⟨dlo, dhi⟩ Delta108Lit) (j + 1) with | mk clo chi =>
    rw [siTaylorLoopFast_length invAbs sv0 cv0 pos dpfs (j + 1)]
    simp; omega

lemma mem_siTaylorLoopFast {v₀ : ℝ} {invAbs sv0 cv0 : DIv} {pos : Bool}
    (hv₀_ne : v₀ ≠ 0) (hinv0 : 0 ≤ invAbs.lo)
    (hinvP : pos = true → invAbs.Mem S108 (1 / v₀))
    (hinvN : pos = false → invAbs.Mem S108 (1 / (-v₀)))
    (hsv0 : sv0.Mem S108 (Real.sin v₀)) (hcv0 : cv0.Mem S108 (Real.cos v₀)) :
    ∀ (dpfs : List DIv) (j : ℕ) (prevD : DIv) (accRev : List DIv),
      (hlen : accRev.length = j) →
      (∀ k (hk : k < dpfs.length),
        (dpfs[k]).Mem S108 ((3 * Real.pi / 4) ^ (j + k) / ((j + k).factorial : ℝ)) ∧ 0 ≤ (dpfs[k]).lo) →
      (j > 0 → prevD.Mem S108 (siE v₀ (j - 1))) →
      (∀ idx (hidx : idx < j),
        (accRev.reverse[idx]'(by rw [List.length_reverse, hlen]; exact hidx)).Mem S108
          ((3 * Real.pi / 4) * siE v₀ idx / ((idx + 1 : ℕ) : ℝ))) →
      ∀ idx (hidx : idx < j + dpfs.length),
        ((siTaylorLoopFast invAbs sv0 cv0 pos dpfs j prevD accRev)[idx]'(by rw [siTaylorLoopFast_length, hlen]; exact hidx)).Mem S108
          ((3 * Real.pi / 4) * siE v₀ idx / ((idx + 1 : ℕ) : ℝ))
  | [], j, _, accRev, hlen, _, _, hacc => by
    intro idx hidx; simpa [siTaylorLoopFast] using hacc idx (by simpa using hidx)
  | dpf :: dpfs, j, prevD, accRev, hlen, hdpfs, hprev, hacc => by
    have hdpf0 := hdpfs 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hdpf0
    set tr := match j % 4 with | 0 => sv0 | 1 => cv0 | 2 => fneg sv0 | _ => fneg cv0
    have htr : tr.Mem S108 (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2))) := by
      have hdm : j = 4 * (j / 4) + j % 4 := (Nat.div_add_mod j 4).symm
      have harg : v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2) =
          (v₀ - Real.pi / 2 + ((j % 4 : ℕ) : ℝ) * (Real.pi / 2)) + ((j / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
        have : (j : ℝ) = 4 * ((j / 4 : ℕ) : ℝ) + ((j % 4 : ℕ) : ℝ) := by exact_mod_cast hdm
        rw [this]; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      have hlt4 : j % 4 < 4 := Nat.mod_lt j (by decide)
      dsimp only [tr]
      interval_cases hmod : j % 4
      · simp [Real.cos_sub_pi_div_two]; exact hsv0
      · simp [show v₀ - Real.pi / 2 + Real.pi / 2 = v₀ by ring]; exact hcv0
      · push_cast; rw [show v₀ - Real.pi / 2 + 2 * (Real.pi / 2) = v₀ + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, fneg_eq]; exact DIv.mem_neg hsv0
      · push_cast; rw [show v₀ - Real.pi / 2 + 3 * (Real.pi / 2) = v₀ + Real.pi by ring,
            Real.cos_add_pi, fneg_eq]; exact DIv.mem_neg hcv0
    set Sj := fmulPos S108 tr dpf
    have hSj : Sj.Mem S108 (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * ((3 * Real.pi / 4) ^ j / (j.factorial : ℝ))) :=
      mem_fmulPos S108_pos htr hdpf0.1 hdpf0.2
    set num := if j = 0 then Sj else fsub Sj (fmulPos S108 prevD Delta108Lit)
    have hnum : num.Mem S108
        (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * (3 * Real.pi / 4) ^ j / (j.factorial : ℝ) -
          if j = 0 then 0 else (3 * Real.pi / 4) * siE v₀ (j - 1)) := by
      dsimp only [num]
      split_ifs with h0
      · simpa [mul_div_assoc] using hSj
      · rw [fsub_eq]
        have hmd := mem_fmulPos S108_pos (hprev (by omega)) mem_Delta108Lit Delta108Lit_nonneg
        have hsub := DIv.mem_sub hSj hmd
        convert hsub using 1; ring
    set Dj := if pos then fmulPos S108 num invAbs else fneg (fmulPos S108 num invAbs)
    have hDj : Dj.Mem S108 (siE v₀ j) := by
      rw [siE_rec hv₀_ne j]; dsimp only [Dj]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, fneg_eq]
        have hm := DIv.mem_neg (mem_fmulPos S108_pos hnum (hinvN rfl) hinv0)
        convert hm using 1; field_simp [hv₀_ne]
      · simp only [↓reduceIte]
        have hm := mem_fmulPos S108_pos hnum (hinvP rfl) hinv0
        convert hm using 1; field_simp [hv₀_ne]
    set Cnext := fdivNat (fmulPos S108 Dj Delta108Lit) (j + 1)
    have hCnext : Cnext.Mem S108 ((3 * Real.pi / 4) * siE v₀ j / ((j + 1 : ℕ) : ℝ)) := by
      dsimp only [Cnext]; rw [fdivNat_eq]
      have hm := mem_fmulPos S108_pos hDj mem_Delta108Lit Delta108Lit_nonneg
      have hd := DIv.mem_divNat S108_pos hm (Nat.succ_pos j)
      convert hd using 1; ring
    have hacc' : ∀ idx (hidx : idx < j + 1),
        ((Cnext :: accRev).reverse[idx]'(by rw [List.length_reverse]; simp [hlen]; omega)).Mem S108
          ((3 * Real.pi / 4) * siE v₀ idx / ((idx + 1 : ℕ) : ℝ)) := by
      intro idx hidx
      simp only [List.reverse_cons]
      by_cases hlt : idx < j
      · rw [List.getElem_append_left (by simp [hlen]; omega)]; exact hacc idx hlt
      · have heq : idx = j := by omega
        subst heq; rw [List.getElem_append_right (by simp [hlen])]
        simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem_cons_zero]
        exact hCnext
    have hdpfs' : ∀ k (hk : k < dpfs.length),
        (dpfs[k]).Mem S108 ((3 * Real.pi / 4) ^ (j + 1 + k) / ((j + 1 + k).factorial : ℝ)) ∧ 0 ≤ (dpfs[k]).lo := by
      intro k hk
      have h := hdpfs (k + 1) (by simp; exact hk)
      simp only [List.getElem_cons_succ] at h
      rwa [show j + (k + 1) = j + 1 + k by omega] at h
    have hih := mem_siTaylorLoopFast hv₀_ne hinv0 hinvP hinvN hsv0 hcv0 dpfs (j + 1) Dj (Cnext :: accRev)
      (by simp [hlen]) hdpfs' (fun _ => by simpa using hDj) hacc'
    intro idx hidx
    have hstep_eq : siTaylorLoopFast invAbs sv0 cv0 pos (dpf :: dpfs) j prevD accRev =
        siTaylorLoopFast invAbs sv0 cv0 pos dpfs (j + 1) Dj (Cnext :: accRev) := rfl
    simpa only [hstep_eq] using hih idx (by simp at hidx; omega)

def siStepLoopFast (invAbs sv0 cv0 : DIv) (pos : Bool) :
    List DIv → ℕ → DIv → DIv → DIv → DIv × DIv
  | [], _, _, sp, sm => (sp, sm)
  | dpf :: dpfs, j, prevD, sp, sm =>
    let tr := match j % 4 with
      | 0 => sv0
      | 1 => cv0
      | 2 => fneg sv0
      | _ => fneg cv0
    let Sj := fmulPos S108 tr dpf
    let num := if j = 0 then Sj else fsub Sj (fmulPos S108 prevD Delta108Lit)
    let Dj0 := fmulPos S108 num invAbs
    match (if pos then Dj0 else fneg Dj0) with
    | ⟨dlo, dhi⟩ =>
      match fdivNat (fmulPos S108 ⟨dlo, dhi⟩ Delta108Lit) (j + 1) with
      | ⟨clo, chi⟩ =>
        let Cj : DIv := ⟨clo, chi⟩
        match fadd sp Cj, fadd sm (if j % 2 = 0 then fneg Cj else Cj) with
        | ⟨p1, p2⟩, ⟨m1, m2⟩ =>
          siStepLoopFast invAbs sv0 cv0 pos dpfs (j + 1) ⟨dlo, dhi⟩ ⟨p1, p2⟩ ⟨m1, m2⟩

private lemma mem_siStepLoopFast {v₀ : ℝ} {invAbs sv0 cv0 : DIv} {pos : Bool}
    (hv₀_ne : v₀ ≠ 0) (hinv0 : 0 ≤ invAbs.lo)
    (hinvP : pos = true → invAbs.Mem S108 (1 / v₀))
    (hinvN : pos = false → invAbs.Mem S108 (1 / (-v₀)))
    (hsv0 : sv0.Mem S108 (Real.sin v₀)) (hcv0 : cv0.Mem S108 (Real.cos v₀)) :
    ∀ (dpfs : List DIv) (j : ℕ) (prevD sp sm : DIv) (vp vm : ℝ),
      (∀ k (hk : k < dpfs.length),
        (dpfs[k]).Mem S108 ((3 * Real.pi / 4) ^ (j + k) / ((j + k).factorial : ℝ)) ∧ 0 ≤ (dpfs[k]).lo) →
      (j > 0 → prevD.Mem S108 (siE v₀ (j - 1))) →
      sp.Mem S108 vp → sm.Mem S108 vm →
      let res := siStepLoopFast invAbs sv0 cv0 pos dpfs j prevD sp sm
      res.1.Mem S108 (vp + ∑ k ∈ Finset.range dpfs.length,
        (SiDerivTaylor v₀ (j + k) / (((j + k + 1 : ℕ) : ℝ))) * (3 * Real.pi / 4) ^ (j + k + 1)) ∧
      res.2.Mem S108 (vm + ∑ k ∈ Finset.range dpfs.length,
        (SiDerivTaylor v₀ (j + k) / (((j + k + 1 : ℕ) : ℝ))) * (-(3 * Real.pi / 4)) ^ (j + k + 1))
  | [], _, _, sp, sm, vp, vm, _, _, hsp, hsm => by simpa [siStepLoopFast] using ⟨hsp, hsm⟩
  | dpf :: dpfs, j, prevD, sp, sm, vp, vm, hdpfs, hprev, hsp, hsm => by
    have hdpf0 := hdpfs 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hdpf0
    set tr := match j % 4 with | 0 => sv0 | 1 => cv0 | 2 => fneg sv0 | _ => fneg cv0
    have htr : tr.Mem S108 (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2))) := by
      have hdm : j = 4 * (j / 4) + j % 4 := (Nat.div_add_mod j 4).symm
      have harg : v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2) =
          (v₀ - Real.pi / 2 + ((j % 4 : ℕ) : ℝ) * (Real.pi / 2)) + ((j / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
        have : (j : ℝ) = 4 * ((j / 4 : ℕ) : ℝ) + ((j % 4 : ℕ) : ℝ) := by exact_mod_cast hdm
        rw [this]; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      have hlt4 : j % 4 < 4 := Nat.mod_lt j (by decide)
      dsimp only [tr]
      interval_cases hmod : j % 4
      · simp [Real.cos_sub_pi_div_two]; exact hsv0
      · simp [show v₀ - Real.pi / 2 + Real.pi / 2 = v₀ by ring]; exact hcv0
      · push_cast; rw [show v₀ - Real.pi / 2 + 2 * (Real.pi / 2) = v₀ + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, fneg_eq]; exact DIv.mem_neg hsv0
      · push_cast; rw [show v₀ - Real.pi / 2 + 3 * (Real.pi / 2) = v₀ + Real.pi by ring,
            Real.cos_add_pi, fneg_eq]; exact DIv.mem_neg hcv0
    set Sj := fmulPos S108 tr dpf
    have hSj : Sj.Mem S108 (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * ((3 * Real.pi / 4) ^ j / (j.factorial : ℝ))) :=
      mem_fmulPos S108_pos htr hdpf0.1 hdpf0.2
    set num := if j = 0 then Sj else fsub Sj (fmulPos S108 prevD Delta108Lit)
    have hnum : num.Mem S108
        (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * (3 * Real.pi / 4) ^ j / (j.factorial : ℝ) -
          if j = 0 then 0 else (3 * Real.pi / 4) * siE v₀ (j - 1)) := by
      dsimp only [num]
      split_ifs with h0
      · simpa [mul_div_assoc] using hSj
      · rw [fsub_eq]
        have hmd := mem_fmulPos S108_pos (hprev (by omega)) mem_Delta108Lit Delta108Lit_nonneg
        have hsub := DIv.mem_sub hSj hmd
        convert hsub using 1; ring
    set Dj := if pos then fmulPos S108 num invAbs else fneg (fmulPos S108 num invAbs)
    have hDj : Dj.Mem S108 (siE v₀ j) := by
      rw [siE_rec hv₀_ne j]; dsimp only [Dj]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, fneg_eq]
        have hm := DIv.mem_neg (mem_fmulPos S108_pos hnum (hinvN rfl) hinv0)
        convert hm using 1; field_simp [hv₀_ne]
      · simp only [↓reduceIte]
        have hm := mem_fmulPos S108_pos hnum (hinvP rfl) hinv0
        convert hm using 1; field_simp [hv₀_ne]
    set Cnext := fdivNat (fmulPos S108 Dj Delta108Lit) (j + 1)
    have hCnext : Cnext.Mem S108 ((3 * Real.pi / 4) * siE v₀ j / ((j + 1 : ℕ) : ℝ)) := by
      dsimp only [Cnext]; rw [fdivNat_eq]
      have hm := mem_fmulPos S108_pos hDj mem_Delta108Lit Delta108Lit_nonneg
      have hd := DIv.mem_divNat S108_pos hm (Nat.succ_pos j)
      convert hd using 1; ring
    have hp_eq : (3 * Real.pi / 4) * siE v₀ j / (((j + 1 : ℕ) : ℝ)) =
        (SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ))) * (3 * Real.pi / 4) ^ (j + 1) := by
      unfold siE; rw [pow_succ']; ring
    have hm_eq : (if j % 2 = 0 then -((3 * Real.pi / 4) * siE v₀ j / (((j + 1 : ℕ) : ℝ)))
        else (3 * Real.pi / 4) * siE v₀ j / (((j + 1 : ℕ) : ℝ))) =
        (SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ))) * (-(3 * Real.pi / 4)) ^ (j + 1) := by
      rw [hp_eq, neg_pow]
      rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
      · have h0 : (2 * q) % 2 = 0 := by omega
        have hp1 : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        simp only [h0, ite_true]; rw [hp1]; ring
      · have h1 : (2 * q + 1) % 2 ≠ 0 := by omega
        have hp1 : (-1 : ℝ) ^ (2 * q + 1 + 1) = 1 := by
          rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, pow_mul]; norm_num
        simp only [h1, ite_false]; rw [hp1]; ring
    have hsp' : (fadd sp Cnext).Mem S108
        (vp + (SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ))) * (3 * Real.pi / 4) ^ (j + 1)) := by
      rw [fadd_eq, ← hp_eq]; exact DIv.mem_add hsp hCnext
    have hsm' : (fadd sm (if j % 2 = 0 then fneg Cnext else Cnext)).Mem S108
        (vm + (SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ))) * (-(3 * Real.pi / 4)) ^ (j + 1)) := by
      rw [fadd_eq, ← hm_eq]; apply DIv.mem_add hsm
      split_ifs
      · rw [fneg_eq]; exact DIv.mem_neg hCnext
      · exact hCnext
    have hdpfs' : ∀ k (hk : k < dpfs.length),
        (dpfs[k]).Mem S108 ((3 * Real.pi / 4) ^ (j + 1 + k) / ((j + 1 + k).factorial : ℝ)) ∧ 0 ≤ (dpfs[k]).lo := by
      intro k hk
      have h := hdpfs (k + 1) (by simp; exact hk)
      simp only [List.getElem_cons_succ] at h
      rwa [show j + (k + 1) = j + 1 + k by omega] at h
    have hih := mem_siStepLoopFast hv₀_ne hinv0 hinvP hinvN hsv0 hcv0 dpfs (j + 1) Dj
      (fadd sp Cnext) (fadd sm (if j % 2 = 0 then fneg Cnext else Cnext)) _ _
      hdpfs' (fun _ => by simpa using hDj) hsp' hsm'
    have hstep_eq : siStepLoopFast invAbs sv0 cv0 pos (dpf :: dpfs) j prevD sp sm =
        siStepLoopFast invAbs sv0 cv0 pos dpfs (j + 1) Dj
          (fadd sp Cnext) (fadd sm (if j % 2 = 0 then fneg Cnext else Cnext)) := rfl
    dsimp only at hih ⊢
    rw [hstep_eq]
    rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
    have hsh : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range dpfs.length, f (j + (k + 1)) =
        ∑ k ∈ Finset.range dpfs.length, f (j + 1 + k) := fun f => by
      apply Finset.sum_congr rfl; intro k _; rw [show j + (k + 1) = j + 1 + k by omega]
    refine ⟨?_, ?_⟩
    · have := hih.1
      rw [← hsh (fun n => SiDerivTaylor v₀ n / (((n + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (n + 1))] at this
      convert this using 1; simp only [Nat.add_zero]; ring
    · have := hih.2
      rw [← hsh (fun n => SiDerivTaylor v₀ n / (((n + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (n + 1))] at this
      convert this using 1; simp only [Nat.add_zero]; ring

def siStepUpFast (v0 : DIv) (cs : CIv) (curSi : DIv) : DIv :=
  let pos := ile 1 v0.lo
  let invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  match siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ with
  | (⟨spl, sph⟩, ⟨sml, smh⟩) =>
    match fwiden (fsub curSi ⟨sml, smh⟩) siRemOne108Hi with
    | ⟨s0l, s0h⟩ => fwiden (fadd ⟨s0l, s0h⟩ ⟨spl, sph⟩) siRemOne108Hi

def siStepDownFast (v0 : DIv) (cs : CIv) (curSi : DIv) : DIv :=
  let pos := ile 1 v0.lo
  let invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  match siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ with
  | (⟨spl, sph⟩, ⟨sml, smh⟩) =>
    match fwiden (fsub curSi ⟨spl, sph⟩) siRemOne108Hi with
    | ⟨s0l, s0h⟩ => fwiden (fadd ⟨s0l, s0h⟩ ⟨sml, smh⟩) siRemOne108Hi

lemma mem_siStepUpFast {v₀ : ℝ} {v0 : DIv} {cs : CIv} {curSi : DIv}
    (hv0 : v0.Mem S108 v₀) (hv0_nz : 0 < v0.lo ∨ v0.hi < 0)
    (hcs : cs.Mem S108 (Real.cos v₀) (Real.sin v₀))
    (hcur : curSi.Mem S108 (Si (v₀ - 3 * Real.pi / 4))) :
    (siStepUpFast v0 cs curSi).Mem S108 (Si (v₀ + 3 * Real.pi / 4)) := by
  have ⟨hv₀_ne, hinv0, hinvP, hinvN⟩ := mem_invAbs hv0 hv0_nz
  set pos := ile 1 v0.lo
  set invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  have hz0 : (⟨0, 0⟩ : DIv).Mem S108 0 := by simp [DIv.Mem]
  have hpm := mem_siStepLoopFast hv₀_ne hinv0 hinvP hinvN hcs.2 hcs.1
    dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ 0 0
    (fun k hk => by
      have hk24 : k < 24 := by rw [dPowFac108Lit_spec.1] at hk; exact hk
      simpa using dPowFac108Lit_spec.2 k hk24)
    (fun h => by omega) hz0 hz0
  dsimp only at hpm
  rw [dPowFac108Lit_spec.1, zero_add, zero_add] at hpm
  simp only [Nat.zero_add] at hpm
  have hrem_m := abs_Si_sub_taylor_le 24 v₀ (-(3 * Real.pi / 4))
  rw [abs_neg, abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_m
  have hrem_p := abs_Si_sub_taylor_le 24 v₀ (3 * Real.pi / 4)
  rw [abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_p
  have hsi_v0 : (fwiden (fsub curSi (siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩).2) siRemOne108Hi).Mem S108 (Si v₀) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fsub_eq]; exact DIv.mem_sub hcur hpm.2)
    have hrew : Si v₀ - (Si (v₀ - 3 * Real.pi / 4) -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1)) =
        -(Si (v₀ + -(3 * Real.pi / 4)) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1)) := by
      rw [show v₀ + -(3 * Real.pi / 4) = v₀ - 3 * Real.pi / 4 by ring]; ring
    rw [hrew, abs_neg]; exact hrem_m.trans mem_siRemOne108.2
  have hnext : (fwiden (fadd (fwiden (fsub curSi (siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩).2) siRemOne108Hi)
      (siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩).1) siRemOne108Hi).Mem S108 (Si (v₀ + 3 * Real.pi / 4)) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fadd_eq]; exact DIv.mem_add hsi_v0 hpm.1)
    have hrew : Si (v₀ + 3 * Real.pi / 4) - (Si v₀ +
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1)) =
        Si (v₀ + 3 * Real.pi / 4) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1) := by ring
    rw [hrew]; exact hrem_p.trans mem_siRemOne108.2
  unfold siStepUpFast; dsimp only
  cases hsp : siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ with
  | mk sp sm =>
    cases sp with | mk spl sph =>
    cases sm with | mk sml smh =>
    rw [hsp] at hsi_v0 hnext; dsimp only at hsi_v0 hnext ⊢
    cases hs0 : fwiden (fsub curSi ⟨sml, smh⟩) siRemOne108Hi with | mk s0l s0h =>
    rw [hs0] at hnext; exact hnext

lemma mem_siStepDownFast {v₀ : ℝ} {v0 : DIv} {cs : CIv} {curSi : DIv}
    (hv0 : v0.Mem S108 v₀) (hv0_nz : 0 < v0.lo ∨ v0.hi < 0)
    (hcs : cs.Mem S108 (Real.cos v₀) (Real.sin v₀))
    (hcur : curSi.Mem S108 (Si (v₀ + 3 * Real.pi / 4))) :
    (siStepDownFast v0 cs curSi).Mem S108 (Si (v₀ - 3 * Real.pi / 4)) := by
  have ⟨hv₀_ne, hinv0, hinvP, hinvN⟩ := mem_invAbs hv0 hv0_nz
  set pos := ile 1 v0.lo
  set invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  have hz0 : (⟨0, 0⟩ : DIv).Mem S108 0 := by simp [DIv.Mem]
  have hpm := mem_siStepLoopFast hv₀_ne hinv0 hinvP hinvN hcs.2 hcs.1
    dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ 0 0
    (fun k hk => by
      have hk24 : k < 24 := by rw [dPowFac108Lit_spec.1] at hk; exact hk
      simpa using dPowFac108Lit_spec.2 k hk24)
    (fun h => by omega) hz0 hz0
  dsimp only at hpm
  rw [dPowFac108Lit_spec.1, zero_add, zero_add] at hpm
  simp only [Nat.zero_add] at hpm
  have hrem_m := abs_Si_sub_taylor_le 24 v₀ (-(3 * Real.pi / 4))
  rw [abs_neg, abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_m
  have hrem_p := abs_Si_sub_taylor_le 24 v₀ (3 * Real.pi / 4)
  rw [abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_p
  have hsi_v0 : (fwiden (fsub curSi (siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩).1) siRemOne108Hi).Mem S108 (Si v₀) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fsub_eq]; exact DIv.mem_sub hcur hpm.1)
    have hrew : Si v₀ - (Si (v₀ + 3 * Real.pi / 4) -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1)) =
        -(Si (v₀ + 3 * Real.pi / 4) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1)) := by ring
    rw [hrew, abs_neg]; exact hrem_p.trans mem_siRemOne108.2
  have hnext : (fwiden (fadd (fwiden (fsub curSi (siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩).1) siRemOne108Hi)
      (siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩).2) siRemOne108Hi).Mem S108 (Si (v₀ - 3 * Real.pi / 4)) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fadd_eq]; exact DIv.mem_add hsi_v0 hpm.2)
    have hrew : Si (v₀ - 3 * Real.pi / 4) - (Si v₀ +
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1)) =
        Si (v₀ + -(3 * Real.pi / 4)) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1) := by
      rw [show v₀ + -(3 * Real.pi / 4) = v₀ - 3 * Real.pi / 4 by ring]; ring
    rw [hrew]; exact hrem_m.trans mem_siRemOne108.2
  unfold siStepDownFast; dsimp only
  cases hsp : siStepLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ with
  | mk sp sm =>
    cases sp with | mk spl sph =>
    cases sm with | mk sml smh =>
    rw [hsp] at hsi_v0 hnext; dsimp only at hsi_v0 hnext ⊢
    cases hs0 : fwiden (fsub curSi ⟨spl, sph⟩) siRemOne108Hi with | mk s0l s0h =>
    rw [hs0] at hnext; exact hnext


end ErdosC97a
