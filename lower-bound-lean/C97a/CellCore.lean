module

public import C97a.CertData
public import C97a.StripeFFT
public import C97a.StripeTables
import C97a.StripesHi1


@[expose] public section

open Real Finset

namespace ErdosC97a


@[inline] def imin (a b : Int) : Int := if ile a b then a else b
@[inline] def imax (a b : Int) : Int := if ile a b then b else a

lemma ile_eq_decide (a b : Int) : ile a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [(ile_eq_true_iff a b).mpr h, decide_eq_true h]
  · cases hc : ile a b
    · rw [decide_eq_false h]
    · exact absurd ((ile_eq_true_iff a b).mp hc) h

lemma imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin; rw [ile_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, min_eq_right (by omega : b ≤ a)]

lemma imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax; rw [ile_eq_decide]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, max_eq_left (by omega : b ≤ a)]

@[inline] def fadd (A B : DIv) : DIv :=
  forceInt (Int.add A.lo B.lo) fun lo =>
  forceInt (Int.add A.hi B.hi) fun hi => ⟨lo, hi⟩

@[inline] def fsub (A B : DIv) : DIv :=
  forceInt (Int.sub A.lo B.hi) fun lo =>
  forceInt (Int.sub A.hi B.lo) fun hi => ⟨lo, hi⟩

@[inline] def fneg (A : DIv) : DIv :=
  forceInt (Int.neg A.hi) fun lo =>
  forceInt (Int.neg A.lo) fun hi => ⟨lo, hi⟩

@[inline] def fscale (c : Int) (A : DIv) : DIv :=
  if ile 0 c then
    forceInt (Int.mul c A.lo) fun lo => forceInt (Int.mul c A.hi) fun hi => ⟨lo, hi⟩
  else
    forceInt (Int.mul c A.hi) fun lo => forceInt (Int.mul c A.lo) fun hi => ⟨lo, hi⟩

@[inline] def fdivNat (A : DIv) (q : ℕ) : DIv :=
  let qI := Int.ofNat q
  forceInt (Int.ediv A.lo qI) fun lo =>
  forceInt (Int.neg (Int.ediv (Int.neg A.hi) qI)) fun hi => ⟨lo, hi⟩

@[inline] def fmul (S : Int) (A B : DIv) : DIv :=
  forceInt (Int.mul A.lo B.lo) fun p1 =>
  forceInt (Int.mul A.lo B.hi) fun p2 =>
  forceInt (Int.mul A.hi B.lo) fun p3 =>
  forceInt (Int.mul A.hi B.hi) fun p4 =>
  forceInt (imin (imin p1 p2) (imin p3 p4)) fun mn =>
  forceInt (imax (imax p1 p2) (imax p3 p4)) fun mx =>
  forceInt (Int.ediv mn S) fun lo =>
  forceInt (Int.neg (Int.ediv (Int.neg mx) S)) fun hi => ⟨lo, hi⟩

@[inline] def fsq (S : Int) (A : DIv) : DIv :=
  if ile 0 A.lo then
    forceInt (Int.ediv (Int.mul A.lo A.lo) S) fun lo =>
    forceInt (Int.neg (Int.ediv (Int.neg (Int.mul A.hi A.hi)) S)) fun hi => ⟨lo, hi⟩
  else if ile A.hi 0 then
    forceInt (Int.ediv (Int.mul A.hi A.hi) S) fun lo =>
    forceInt (Int.neg (Int.ediv (Int.neg (Int.mul A.lo A.lo)) S)) fun hi => ⟨lo, hi⟩
  else
    forceInt (imax (Int.mul A.lo A.lo) (Int.mul A.hi A.hi)) fun mx =>
    forceInt (Int.neg (Int.ediv (Int.neg mx) S)) fun hi => ⟨0, hi⟩

@[inline] def fdivPos (S : Int) (A B : DIv) : DIv :=
  forceInt (Int.mul A.lo S) fun p1 =>
  forceInt (Int.mul A.hi S) fun p2 =>
  forceInt (if ile 0 A.lo then Int.ediv p1 B.hi else Int.ediv p1 B.lo) fun lo =>
  forceInt (if ile 0 A.hi then Int.neg (Int.ediv (Int.neg p2) B.lo)
            else Int.neg (Int.ediv (Int.neg p2) B.hi)) fun hi => ⟨lo, hi⟩

@[inline] def fdivNz (S : Int) (A B : DIv) : DIv :=
  if ile 1 B.lo then fdivPos S A B else fdivPos S (fneg A) (fneg B)

@[inline] def fwiden (A : DIv) (r : Int) : DIv :=
  forceInt (Int.sub A.lo r) fun lo => forceInt (Int.add A.hi r) fun hi => ⟨lo, hi⟩

@[inline] def fabsHi (A : DIv) : Int := imax (iabs A.lo) (iabs A.hi)

lemma fadd_eq (A B : DIv) : fadd A B = A.add B := by simp only [fadd, DIv.add, forceInt_eq]; rfl
lemma fsub_eq (A B : DIv) : fsub A B = A.sub B := by simp only [fsub, DIv.sub, forceInt_eq]; rfl
lemma fneg_eq (A : DIv) : fneg A = A.neg := by simp only [fneg, DIv.neg, forceInt_eq]; rfl

lemma fscale_eq (c : Int) (A : DIv) : fscale c A = A.scale c := by
  unfold fscale DIv.scale; rw [ile_eq_decide]
  by_cases h : 0 ≤ c
  · simp only [h, decide_true, ↓reduceIte, forceInt_eq]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, forceInt_eq]; rfl

lemma fdivNat_eq (A : DIv) (q : ℕ) : fdivNat A q = A.divNat q := by
  simp only [fdivNat, DIv.divNat, forceInt_eq]; rfl

lemma fmul_eq (S : Int) (A B : DIv) : fmul S A B = DIv.mul S A B := by
  simp only [fmul, DIv.mul, DIv.fdiv, DIv.cdiv, forceInt_eq, imin_eq, imax_eq]; rfl

lemma fsq_eq (S : Int) (A : DIv) : fsq S A = DIv.sq S A := by
  unfold fsq DIv.sq DIv.fdiv DIv.cdiv
  rw [ile_eq_decide, ile_eq_decide]
  by_cases h1 : 0 ≤ A.lo
  · simp only [h1, decide_true, ↓reduceIte, forceInt_eq]; rfl
  · by_cases h2 : A.hi ≤ 0
    · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, forceInt_eq]; rfl
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, forceInt_eq, imax_eq]; rfl

lemma fdivPos_eq (S : Int) (A B : DIv) : fdivPos S A B = DIv.divPos S A B := by
  unfold fdivPos DIv.divPos
  simp only [forceInt_eq, ile_eq_decide]
  by_cases h1 : 0 ≤ A.lo <;> by_cases h2 : 0 ≤ A.hi
  · simp only [h1, h2, decide_true, ↓reduceIte]; rfl
  · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

lemma fdivNz_eq (S : Int) (A B : DIv) : fdivNz S A B = DIv.divNz S A B := by
  unfold fdivNz DIv.divNz; rw [ile_eq_decide]
  by_cases h : 0 < B.lo
  · have h1 : (1 : Int) ≤ B.lo := by omega
    simp only [h, h1, decide_true, ↓reduceIte, fdivPos_eq]
  · have h1 : ¬ ((1 : Int) ≤ B.lo) := by omega
    simp only [h, h1, decide_false, Bool.false_eq_true, ↓reduceIte, fdivPos_eq, fneg_eq]

lemma fwiden_eq (A : DIv) (r : Int) : fwiden A r = A.widen r := by
  simp only [fwiden, DIv.widen, forceInt_eq]; rfl

lemma fabsHi_eq (A : DIv) : fabsHi A = A.absHi := by
  unfold fabsHi DIv.absHi
  rw [imax_eq]
  have ha : ∀ x : Int, iabs x = max x (-x) := fun x => by
    cases x with
    | ofNat n => simp [iabs]
    | negSucc n =>
      unfold iabs; dsimp only
      have h1 : Int.ofNat n.succ = (n : Int) + 1 := rfl
      rw [h1, Int.negSucc_eq, max_eq_right (by omega)]
      omega
  rw [ha A.lo, ha A.hi]

def fevalPoly (S : Int) (u : DIv) : List DIv → DIv
  | [] => ⟨0, 0⟩
  | c :: cs => fadd c (fmul S u (fevalPoly S u cs))

lemma fevalPoly_eq (S : Int) (u : DIv) : ∀ cs : List DIv, fevalPoly S u cs = DIv.evalPoly S u cs
  | [] => by simp [fevalPoly, DIv.evalPoly, DIv.ofInt]
  | c :: cs => by simp [fevalPoly, DIv.evalPoly, fadd_eq, fmul_eq, fevalPoly_eq S u cs]


def checkPolySub (S B_lo margin : Int) (poly : List DIv) (loU hiU : Int) : ℕ → Bool
  | 0 => false
  | dep + 1 =>
    let val := fevalPoly S ⟨loU, hiU⟩ poly
    let ub := Int.add (fabsHi val) margin
    if ile ub B_lo then true
    else
      let mid := Int.ediv (Int.add loU hiU) 2
      checkPolySub S B_lo margin poly loU mid dep &&
      checkPolySub S B_lo margin poly mid hiU dep

theorem abs_le_of_checkPolySub {S B_lo margin loU hiU : Int} (hS : 0 < S)
    {poly : List DIv} {rs : List ℝ} (hlen : poly.length = rs.length)
    (hpoly : ∀ i (hi : i < poly.length), (poly[i]).Mem S (rs[i]'(hlen ▸ hi)))
    {f : ℝ → ℝ} {B : ℝ}
    (hB : (B_lo : ℝ) / (S : ℝ) ≤ B)
    (hrem : ∀ u, (loU : ℝ) / (S : ℝ) ≤ u → u ≤ (hiU : ℝ) / (S : ℝ) →
      |f u - ∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i| ≤ (margin : ℝ) / (S : ℝ)) :
    ∀ (dep : ℕ) (lo hi : Int),
      loU ≤ lo → hi ≤ hiU →
      checkPolySub S B_lo margin poly lo hi dep = true →
      ∀ u, (lo : ℝ) / (S : ℝ) ≤ u → u ≤ (hi : ℝ) / (S : ℝ) → |f u| ≤ B
  | 0, _, _, _, _, hchk, _, _, _ => by simp [checkPolySub] at hchk
  | dep + 1, lo, hi, hlo0, hhi0, hchk, u, hlo, hhi => by
    unfold checkPolySub at hchk
    dsimp only at hchk
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    split_ifs at hchk with hleaf
    · have hleI : fabsHi (fevalPoly S ⟨lo, hi⟩ poly) + margin ≤ B_lo :=
        (ile_eq_true_iff _ _).mp hleaf
      have hU : (⟨lo, hi⟩ : DIv).Mem S u := ⟨hlo, hhi⟩
      have hval := DIv.mem_evalPoly hS hU poly rs hlen hpoly
      rw [← fevalPoly_eq] at hval
      have habs_p := DIv.abs_le_absHi hS hval
      rw [← fabsHi_eq] at habs_p
      have hu1 : (loU : ℝ) / (S : ℝ) ≤ u :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hlo0) hSR.le).trans hlo
      have hu2 : u ≤ (hiU : ℝ) / (S : ℝ) :=
        hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi0) hSR.le)
      have hrem_u := hrem u hu1 hu2
      have htri : |f u| ≤ |∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i| +
          |f u - ∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i| := by
        have := abs_add_le (∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i)
          (f u - ∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i)
        simpa [add_sub_cancel] using this
      have hleR : ((fabsHi (fevalPoly S ⟨lo, hi⟩ poly) : ℝ) + (margin : ℝ)) / (S : ℝ) ≤ (B_lo : ℝ) / (S : ℝ) := by
        have : ((fabsHi (fevalPoly S ⟨lo, hi⟩ poly) + margin : Int) : ℝ) / (S : ℝ) ≤ (B_lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hleI) hSR.le
        simpa using this
      rw [add_div] at hleR
      linarith
    · simp only [Bool.and_eq_true] at hchk
      set mid : Int := Int.ediv (Int.add lo hi) 2
      have hlo_le_hi : lo ≤ hi := by
        have h1 : (lo : ℝ) / (S : ℝ) ≤ (hi : ℝ) / (S : ℝ) := hlo.trans hhi
        have h2 : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right hSR).mp h1
        exact Int.cast_le.mp h2
      have hmid_bounds : lo ≤ mid ∧ mid ≤ hi := by
        have hm := Int.mul_ediv_add_emod (lo + hi) 2
        have hnn := Int.emod_nonneg (lo + hi) (by decide : (2 : Int) ≠ 0)
        have hlt := Int.emod_lt_of_pos (lo + hi) (by decide : (0 : Int) < 2)
        have hdef : mid = (lo + hi) / 2 := rfl
        omega
      by_cases hum : u ≤ (mid : ℝ) / (S : ℝ)
      · exact abs_le_of_checkPolySub hS hlen hpoly hB hrem dep lo mid hlo0 (hmid_bounds.2.trans hhi0)
          hchk.1 u hlo hum
      · exact abs_le_of_checkPolySub hS hlen hpoly hB hrem dep mid hi (hlo0.trans hmid_bounds.1) hhi0
          hchk.2 u (le_of_not_ge hum) hhi


noncomputable def cellA (m n : ℕ) : ℝ :=
  c97aCert.hCoreTaylor (((2 * m + 1 : ℕ) : ℝ) / 64) n * ((1 : ℝ) / 64) ^ n

noncomputable def cellN1 (m n : ℕ) : ℝ :=
  c97aCert.N1Taylor (((2 * m + 1 : ℕ) : ℝ) / 64) n * ((1 : ℝ) / 64) ^ n

noncomputable def cellN2 (m n : ℕ) : ℝ :=
  c97aCert.N2Taylor (((2 * m + 1 : ℕ) : ℝ) / 64) n * ((1 : ℝ) / 64) ^ n

lemma cellA_rec (m n : ℕ) :
    let c : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64
    let w₀ : ℝ := 2 * Real.pi * c
    let rc : ℝ := 1 / ((2 * m + 1 : ℕ) : ℝ)
    let Bn : ℝ := w₀ * cellN1 m n +
      (if n = 0 then 0 else (2 * Real.pi / 64) * cellN1 m (n - 1)) + cellN2 m n
    cellA m n = Bn / w₀ ^ 2 -
      (if n = 0 then 0 else 2 * (rc * cellA m (n - 1))) -
      (if n < 2 then 0 else rc ^ 2 * cellA m (n - 2)) := by
  intro c w₀ rc Bn
  have hc : 0 < c := by dsimp only [c]; positivity
  have hw₀ : 0 < w₀ := by dsimp only [w₀]; positivity
  have hw₀2 : w₀ ^ 2 ≠ 0 := (pow_pos hw₀ 2).ne'
  have hrec := c97aCert.hCoreTaylor_rec hc n n (le_refl n)
  have h2m_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrc_eq : rc = (2 * Real.pi * ((1 : ℝ) / 64)) / w₀ := by
    dsimp only [rc, w₀, c]; field_simp [Real.pi_ne_zero, h2m_ne]
  have hmul := congrArg (fun x => x * ((1 : ℝ) / 64) ^ n) hrec
  dsimp only [DualCert.gTaylor] at hmul
  have hLHS : w₀ ^ 2 * cellA m n +
      (if n = 0 then 0 else 2 * w₀ ^ 2 * rc * cellA m (n - 1)) +
      (if n < 2 then 0 else w₀ ^ 2 * rc ^ 2 * cellA m (n - 2)) = Bn := by
    have hT1 : (if n = 0 then 0 else 2 * w₀ * (2 * Real.pi) * c97aCert.hCoreTaylor c (n - 1)) * ((1 : ℝ) / 64) ^ n =
        if n = 0 then 0 else 2 * w₀ ^ 2 * rc * cellA m (n - 1) := by
      split_ifs with h0
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp only [Nat.succ_sub_one, cellA, pow_succ, hrc_eq]
        field_simp [hw₀.ne']; ring
    have hT2 : (if n < 2 then 0 else (2 * Real.pi) ^ 2 * c97aCert.hCoreTaylor c (n - 2)) * ((1 : ℝ) / 64) ^ n =
        if n < 2 then 0 else w₀ ^ 2 * rc ^ 2 * cellA m (n - 2) := by
      split_ifs with h2
      · simp
      · have hp : ((1 : ℝ) / 64) ^ n = ((1 : ℝ) / 64) ^ (n - 2) * ((1 : ℝ) / 64) ^ 2 := by
          rw [← pow_add, show (n - 2) + 2 = n by omega]
        rw [hp]
        simp only [cellA, hrc_eq]
        field_simp [hw₀.ne']; ring
    have hR1 : (if n = 0 then 0 else 2 * Real.pi * c97aCert.N1Taylor c (n - 1)) * ((1 : ℝ) / 64) ^ n =
        if n = 0 then 0 else (2 * Real.pi / 64) * cellN1 m (n - 1) := by
      split_ifs with h0
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp only [Nat.succ_sub_one, cellN1, pow_succ]; ring
    dsimp only [Bn, cellA, cellN1, cellN2] at hT1 hT2 hR1 ⊢
    rw [add_mul, add_mul, add_mul, add_mul] at hmul
    rw [hT1, hT2, hR1] at hmul
    linarith [show w₀ ^ 2 * c97aCert.hCoreTaylor c n * ((1 : ℝ) / 64) ^ n =
      w₀ ^ 2 * (c97aCert.hCoreTaylor c n * ((1 : ℝ) / 64) ^ n) by ring,
      show 2 * Real.pi * c * c97aCert.N1Taylor c n * ((1 : ℝ) / 64) ^ n =
      w₀ * (c97aCert.N1Taylor c n * ((1 : ℝ) / 64) ^ n) by dsimp only [w₀]; ring]
  have hdiv := congrArg (fun x => x / w₀ ^ 2) hLHS
  have hD1 : (if n = 0 then 0 else 2 * w₀ ^ 2 * rc * cellA m (n - 1)) / w₀ ^ 2 =
      if n = 0 then 0 else 2 * (rc * cellA m (n - 1)) := by
    split_ifs
    · simp
    · field_simp [hw₀2]
  have hD2 : (if n < 2 then 0 else w₀ ^ 2 * rc ^ 2 * cellA m (n - 2)) / w₀ ^ 2 =
      if n < 2 then 0 else rc ^ 2 * cellA m (n - 2) := by
    split_ifs
    · simp
    · field_simp [hw₀2]
  rw [add_div, add_div, mul_div_cancel_left₀ _ hw₀2, hD1, hD2] at hdiv
  linarith

lemma abs_hCore_sub_cellA_le (m d : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |c97aCert.hCore (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) -
      ∑ n ∈ Finset.range (d + 1), cellA m n * u ^ n| ≤
      6 * (24 : ℝ) ^ (d + 2) * Real.pi ^ (d + 1) /
        (((d + 1).factorial : ℝ) * ((d + 2 : ℕ) : ℝ) * (32 : ℝ) ^ (d + 1)) := by
  have h := c97aCert.abs_hCore_sub_taylor_le d (((2 * m + 1 : ℕ) : ℝ) / 64) (u / 64)
  rw [c97aCert_T] at h
  have hsum : ∑ n ∈ Finset.range (d + 1), c97aCert.hCoreTaylor (((2 * m + 1 : ℕ) : ℝ) / 64) n * (u / 64) ^ n =
      ∑ n ∈ Finset.range (d + 1), cellA m n * u ^ n := by
    apply Finset.sum_congr rfl; intro n _
    unfold cellA; rw [div_pow, div_pow, one_pow]; ring
  rw [hsum] at h
  refine h.trans ?_
  have habs : 2 * Real.pi * |u / 64| ≤ Real.pi / 32 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    have h1 : 2 * Real.pi * (|u| / 64) = (Real.pi / 32) * |u| := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (mul_one _)
  have hpow : (2 * Real.pi * |u / 64|) ^ (d + 1) ≤ (Real.pi / 32) ^ (d + 1) :=
    pow_le_pow_left₀ (by positivity) habs (d + 1)
  have h1 : 6 * (2 * Real.pi * |u / 64|) ^ (d + 1) / ((d + 1).factorial : ℝ) *
      ((24 : ℝ) ^ (d + 2) / ((d + 2 : ℕ) : ℝ)) ≤
      6 * (Real.pi / 32) ^ (d + 1) / ((d + 1).factorial : ℝ) *
      ((24 : ℝ) ^ (d + 2) / ((d + 2 : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Nat.cast_nonneg _)
  refine h1.trans_eq ?_
  rw [div_pow]
  have hfac : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h32 : (32 : ℝ) ^ (d + 1) ≠ 0 := by positivity
  field_simp

lemma cellN2_eq_outer_mul_grid_add_ng (m n : ℕ) :
    let c : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64
    cellN2 m n =
      (2 * Real.pi ^ n / (n.factorial : ℝ)) *
        ((∑ k ∈ Finset.Icc 64 1536,
            gridKapReal k * ((k : ℝ) / 2048) ^ n *
              Real.cos (2 * Real.pi * c * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2))) +
         (∑ i : Fin 60,
            c97aCert.kappa (ngFin i) * (c97aCert.t (ngFin i) / 32) ^ n *
              Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2)))) := by
  intro c
  unfold cellN2 DualCert.N2Taylor
  rw [sum_fin_certM_split]
  have hGrid : ∑ k ∈ Finset.Icc 64 1536,
      (if h : 64 ≤ k ∧ k ≤ 1536 then
        c97aCert.kappa (gridFin k h.1 h.2) *
          Real.cos (2 * Real.pi * c * c97aCert.t (gridFin k h.1 h.2) + (n : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * c97aCert.t (gridFin k h.1 h.2)) ^ n
       else 0) * ((1 : ℝ) / 64) ^ n =
      Real.pi ^ n * ∑ k ∈ Finset.Icc 64 1536,
        gridKapReal k * ((k : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * c * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_Icc] at hk
    unfold gridKapReal
    simp only [hk.1, hk.2, and_self, dite_true, c97aCert_t_grid k hk.1 hk.2]
    have hp : (2 * Real.pi * ((k : ℝ) / 64)) ^ n * ((1 : ℝ) / 64) ^ n = Real.pi ^ n * ((k : ℝ) / 2048) ^ n := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    calc c97aCert.kappa (gridFin k hk.1 hk.2) *
          Real.cos (2 * Real.pi * c * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * ((k : ℝ) / 64)) ^ n * ((1 : ℝ) / 64) ^ n
        = c97aCert.kappa (gridFin k hk.1 hk.2) *
          Real.cos (2 * Real.pi * c * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)) *
          ((2 * Real.pi * ((k : ℝ) / 64)) ^ n * ((1 : ℝ) / 64) ^ n) := by ring
      _ = Real.pi ^ n * (c97aCert.kappa (gridFin k hk.1 hk.2) * ((k : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * c * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2))) := by rw [hp]; ring
  have hNg : (∑ i : Fin 60,
      c97aCert.kappa (ngFin i) *
        Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2)) *
        (2 * Real.pi * c97aCert.t (ngFin i)) ^ n) * ((1 : ℝ) / 64) ^ n =
      Real.pi ^ n * ∑ i : Fin 60,
        c97aCert.kappa (ngFin i) * (c97aCert.t (ngFin i) / 32) ^ n *
          Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hp : (2 * Real.pi * c97aCert.t (ngFin i)) ^ n * ((1 : ℝ) / 64) ^ n =
        Real.pi ^ n * (c97aCert.t (ngFin i) / 32) ^ n := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    calc c97aCert.kappa (ngFin i) *
          Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * c97aCert.t (ngFin i)) ^ n * ((1 : ℝ) / 64) ^ n
        = c97aCert.kappa (ngFin i) *
          Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2)) *
          ((2 * Real.pi * c97aCert.t (ngFin i)) ^ n * ((1 : ℝ) / 64) ^ n) := by ring
      _ = Real.pi ^ n * (c97aCert.kappa (ngFin i) * (c97aCert.t (ngFin i) / 32) ^ n *
          Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2))) := by rw [hp]; ring
  set S1 := ∑ k ∈ Finset.Icc 64 1536,
      if h : 64 ≤ k ∧ k ≤ 1536 then
        c97aCert.kappa (gridFin k h.1 h.2) *
          Real.cos (2 * Real.pi * c * c97aCert.t (gridFin k h.1 h.2) + (n : ℝ) * (Real.pi / 2)) *
          (2 * Real.pi * c97aCert.t (gridFin k h.1 h.2)) ^ n
      else 0
  set S2 := ∑ i : Fin 60, c97aCert.kappa (ngFin i) *
      Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2)) *
      (2 * Real.pi * c97aCert.t (ngFin i)) ^ n
  have hS1_mul : S1 * ((1 : ℝ) / 64) ^ n = Real.pi ^ n * ∑ k ∈ Finset.Icc 64 1536,
      gridKapReal k * ((k : ℝ) / 2048) ^ n *
        Real.cos (2 * Real.pi * c * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)) := by
    dsimp only [S1]; rw [Finset.sum_mul]; exact hGrid
  calc 2 * (S1 + S2) / (n.factorial : ℝ) * ((1 : ℝ) / 64) ^ n
      = (2 / (n.factorial : ℝ)) * (S1 * ((1 : ℝ) / 64) ^ n + S2 * ((1 : ℝ) / 64) ^ n) := by ring
    _ = _ := by rw [hS1_mul, hNg]; ring


def ngEvalOneAsc (S : Int) (ngPow2 : Array (Array CBall)) (stride i : ℕ) :
    ℕ → ℕ → ℕ → CBall → CBall
  | 0, _, _, z => z
  | rem + 1, b, mm, z =>
    let z' := if mm % 2 = 1 then cbMulUnit S z (chunkGetCB ngPow2 (i * stride + b)) else z
    ngEvalOneAsc S ngPow2 stride i rem (b + 1) (mm / 2) z'

lemma mem_ngEvalOneAsc {S : Int} (hS : 0 < S) {ngPow2 : Array (Array CBall)} {stride i : ℕ} {α : ℝ}
    (hpow : ∀ b < stride, (chunkGetCB ngPow2 (i * stride + b)).Mem S
      (Real.cos ((2 ^ b : ℕ) * α)) (Real.sin ((2 ^ b : ℕ) * α))) :
    ∀ (rem b mm : ℕ) (z : CBall) (θ : ℝ),
      b + rem ≤ stride → mm < 2 ^ rem →
      z.Mem S (Real.cos θ) (Real.sin θ) →
      (ngEvalOneAsc S ngPow2 stride i rem b mm z).Mem S
        (Real.cos (θ + ((mm * 2 ^ b : ℕ) : ℝ) * α))
        (Real.sin (θ + ((mm * 2 ^ b : ℕ) : ℝ) * α))
  | 0, b, mm, z, θ, _, hmm, hz => by
    have hm0 : mm = 0 := by omega
    subst hm0; simpa [ngEvalOneAsc] using hz
  | rem + 1, b, mm, z, θ, hle, hmm, hz => by
    unfold ngEvalOneAsc
    split_ifs with hodd
    · have hstep : (cbMulUnit S z (chunkGetCB ngPow2 (i * stride + b))).Mem S
          (Real.cos (θ + ((2 ^ b : ℕ) : ℝ) * α)) (Real.sin (θ + ((2 ^ b : ℕ) : ℝ) * α)) := by
        have h := mem_cbMulUnit hS hz (hpow b (by omega)) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        rwa [← Real.cos_add, show Real.cos θ * Real.sin ((2 ^ b : ℕ) * α) +
          Real.sin θ * Real.cos ((2 ^ b : ℕ) * α) = Real.sin (θ + ((2 ^ b : ℕ) : ℝ) * α) by
          rw [Real.sin_add]; ring] at h
      have hih := mem_ngEvalOneAsc hS hpow rem (b + 1) (mm / 2) _ (θ + ((2 ^ b : ℕ) : ℝ) * α)
        (by omega) (by rw [pow_succ'] at hmm; omega) hstep
      have ha : θ + ((2 ^ b : ℕ) : ℝ) * α + (((mm / 2) * 2 ^ (b + 1) : ℕ) : ℝ) * α =
          θ + ((mm * 2 ^ b : ℕ) : ℝ) * α := by
        have hnat : 2 ^ b + (mm / 2) * 2 ^ (b + 1) = mm * 2 ^ b := by
          rw [pow_succ]; have : 2 * (mm / 2) + 1 = mm := by omega
          calc 2 ^ b + (mm / 2) * (2 ^ b * 2) = (2 * (mm / 2) + 1) * 2 ^ b := by ring
            _ = mm * 2 ^ b := by rw [this]
        have hR : ((2 ^ b : ℕ) : ℝ) + (((mm / 2) * 2 ^ (b + 1) : ℕ) : ℝ) = ((mm * 2 ^ b : ℕ) : ℝ) := by
          exact_mod_cast hnat
        calc θ + ((2 ^ b : ℕ) : ℝ) * α + (((mm / 2) * 2 ^ (b + 1) : ℕ) : ℝ) * α
            = θ + (((2 ^ b : ℕ) : ℝ) + (((mm / 2) * 2 ^ (b + 1) : ℕ) : ℝ)) * α := by ring
          _ = θ + ((mm * 2 ^ b : ℕ) : ℝ) * α := by rw [hR]
      rwa [ha] at hih
    · have hih := mem_ngEvalOneAsc hS hpow rem (b + 1) (mm / 2) z θ
        (by omega) (by rw [pow_succ'] at hmm; omega) hz
      have ha : (((mm / 2) * 2 ^ (b + 1) : ℕ) : ℝ) = ((mm * 2 ^ b : ℕ) : ℝ) := by
        have hnat : (mm / 2) * 2 ^ (b + 1) = mm * 2 ^ b := by
          rw [pow_succ]; have : 2 * (mm / 2) = mm := by omega
          calc (mm / 2) * (2 ^ b * 2) = (2 * (mm / 2)) * 2 ^ b := by ring
            _ = mm * 2 ^ b := by rw [this]
        exact_mod_cast hnat
      rwa [ha] at hih

def ngSumLeaf (S : Int) (ngKapLo : Array Int) (ngTNum : Array ℕ) (ngCS : Array CBall)
    (n : ℕ) (denN lo : ℕ) : Int × Int :=
  let kap := ngKapLo.getD lo 0
  let tN := ngTNum.getD lo 0
  let wMid := Int.ediv (Int.mul kap (Int.ofNat (Nat.pow tN n))) (Int.ofNat denN)
  let z := ngCS.getD lo ⟨0, 0, 0⟩
  let vr := extractMod4 n z
  forceInt (Int.mul wMid vr.1) fun acc =>
  forceInt (Int.add (Int.mul 2 S) (Int.mul (iabs wMid) vr.2)) fun err =>
    (acc, err)

def ngSumAux (S : Int) (ngKapLo : Array Int) (ngTNum : Array ℕ) (ngCS : Array CBall)
    (n : ℕ) (denN : ℕ) (lo hi : ℕ) : ℕ → Int × Int
  | 0 => if lo < hi then ngSumLeaf S ngKapLo ngTNum ngCS n denN lo else (0, 0)
  | dep + 1 =>
    if hi ≤ lo then (0, 0)
    else if lo + 1 = hi then ngSumLeaf S ngKapLo ngTNum ngCS n denN lo
    else
      let mid := (lo + hi) / 2
      match ngSumAux S ngKapLo ngTNum ngCS n denN lo mid dep,
            ngSumAux S ngKapLo ngTNum ngCS n denN mid hi dep with
      | (a1, e1), (a2, e2) =>
        forceInt (Int.add a1 a2) fun acc =>
        forceInt (Int.add e1 e2) fun err => (acc, err)

def ngSumUnscaled (S : Int) (ngKapLo : Array Int) (ngTNum : Array ℕ) (ngCS : Array CBall)
    (n : ℕ) : DIv :=
  let denN := Nat.pow 32000000000 n
  match ngSumAux S ngKapLo ngTNum ngCS n denN 0 60 6 with
  | (acc, err) =>
    forceInt (Int.ediv acc S) fun val =>
    forceInt (Int.add (Int.ediv err S) 2) fun rad =>
    forceInt (Int.sub val rad) fun lo =>
    forceInt (Int.add val rad) fun hi => ⟨lo, hi⟩

private lemma mem_ngSumLeaf {S : Int} (hS : 0 < S) {ngKapLo : Array Int} {ngTNum : Array ℕ}
    {ngCS : Array CBall} {c : ℝ}
    (hkap : ∀ i : Fin 60,
      ((ngKapLo.getD i.val 0 : Int) : ℝ) / (S : ℝ) ≤ c97aCert.kappa (ngFin i) ∧
      c97aCert.kappa (ngFin i) ≤ (((ngKapLo.getD i.val 0 + 1 : Int)) : ℝ) / (S : ℝ))
    (htN : ∀ i : Fin 60,
      c97aCert.t (ngFin i) = (ngTNum.getD i.val 0 : ℝ) / 1000000000 ∧ ngTNum.getD i.val 0 ≤ 32000000000)
    (hcs : ∀ i : Fin 60, (ngCS.getD i.val ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i)))
      (Real.sin (2 * Real.pi * c * c97aCert.t (ngFin i))))
    (n lo : ℕ) (hlt : lo < 60) :
    let res := ngSumLeaf S ngKapLo ngTNum ngCS n (Nat.pow 32000000000 n) lo
    |c97aCert.kappa (ngFin ⟨lo, hlt⟩) * (c97aCert.t (ngFin ⟨lo, hlt⟩) / 32) ^ n *
        Real.cos (2 * Real.pi * c * c97aCert.t (ngFin ⟨lo, hlt⟩) + (n : ℝ) * (Real.pi / 2)) -
      (res.1 : ℝ) / ((S : ℝ) * (S : ℝ))| ≤ (res.2 : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    unfold ngSumLeaf
    simp only [forceInt_eq]
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    set fi : Fin 60 := ⟨lo, hlt⟩
    obtain ⟨ht_eq, ht_le⟩ := htN fi
    have hkap_i := hkap fi
    have hcs_i := hcs fi
    set kap := ngKapLo.getD lo 0
    set tN := ngTNum.getD lo 0
    set ptn := Nat.pow tN n
    set pdn := Nat.pow 32000000000 n
    have hpdn_pos : 0 < pdn := Nat.pow_pos (by decide : 0 < 32000000000)
    have hpdn_I : (0 : Int) < (pdn : Int) := Int.natCast_pos.mpr hpdn_pos
    have hpdn_R : (0 : ℝ) < (pdn : ℝ) := Nat.cast_pos.mpr hpdn_pos
    set wMid : Int := Int.ediv (Int.mul kap (Int.ofNat ptn)) (Int.ofNat pdn)
    have hw_err : |c97aCert.kappa (ngFin fi) * (c97aCert.t (ngFin fi) / 32) ^ n - (wMid : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
      have ht32 : c97aCert.t (ngFin fi) / 32 = (tN : ℝ) / 32000000000 := by
        rw [ht_eq]; ring
      rw [ht32]
      have hpow_le : ((tN : ℝ) / 32000000000) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) (by
          have : (tN : ℝ) ≤ 32000000000 := by exact_mod_cast ht_le
          linarith)
      have hpow_nn : (0 : ℝ) ≤ ((tN : ℝ) / 32000000000) ^ n := by positivity
      have hpow_eq : ((tN : ℝ) / 32000000000) ^ n = (ptn : ℝ) / (pdn : ℝ) := by
        rw [div_pow]; simp [ptn, pdn]
      have hm := Int.mul_ediv_add_emod (kap * (ptn : Int)) (pdn : Int)
      have hnn := Int.emod_nonneg (kap * (ptn : Int)) (ne_of_gt hpdn_I)
      have hlt' := Int.emod_lt_of_pos (kap * (ptn : Int)) hpdn_I
      have hw_def : wMid = (kap * (ptn : Int)) / (pdn : Int) := rfl
      have hdiv_lo : (wMid : ℝ) ≤ (kap : ℝ) * (ptn : ℝ) / (pdn : ℝ) := by
        rw [le_div_iff₀ hpdn_R, hw_def]
        have : ((kap * (ptn : Int)) / (pdn : Int)) * (pdn : Int) ≤ kap * (ptn : Int) := by nlinarith
        exact_mod_cast this
      have hdiv_hi : (kap : ℝ) * (ptn : ℝ) / (pdn : ℝ) ≤ (wMid : ℝ) + 1 := by
        rw [div_le_iff₀ hpdn_R, hw_def]
        have : kap * (ptn : Int) ≤ ((kap * (ptn : Int)) / (pdn : Int) + 1) * (pdn : Int) := by nlinarith
        exact_mod_cast this
      have hkap_lo := mul_le_mul_of_nonneg_right hkap_i.1 hpow_nn
      have hkap_hi : c97aCert.kappa (ngFin fi) * ((tN : ℝ) / 32000000000) ^ n ≤
          ((kap : ℝ) + 1) / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n :=
        mul_le_mul_of_nonneg_right (by simpa using hkap_i.2) hpow_nn
      have hrew : (kap : ℝ) / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n = ((kap : ℝ) * (ptn : ℝ) / (pdn : ℝ)) / (S : ℝ) := by
        rw [hpow_eq]; ring
      have h1_le : (wMid : ℝ) / (S : ℝ) ≤ c97aCert.kappa (ngFin fi) * ((tN : ℝ) / 32000000000) ^ n := by
        calc (wMid : ℝ) / (S : ℝ) ≤ ((kap : ℝ) * (ptn : ℝ) / (pdn : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right hdiv_lo hSR.le
          _ = (kap : ℝ) / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n := hrew.symm
          _ ≤ _ := hkap_lo
      have h2_le : c97aCert.kappa (ngFin fi) * ((tN : ℝ) / 32000000000) ^ n ≤ (wMid : ℝ) / (S : ℝ) + 2 / (S : ℝ) := by
        have hinc : ((kap : ℝ) + 1) / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n ≤
            (kap : ℝ) / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n + 1 / (S : ℝ) := by
          have : ((kap : ℝ) + 1) / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n -
              (kap : ℝ) / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n = 1 / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n := by ring
          have : 1 / (S : ℝ) * ((tN : ℝ) / 32000000000) ^ n ≤ 1 / (S : ℝ) :=
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (mul_one _)
          linarith
        have hdiv_hi' : ((kap : ℝ) * (ptn : ℝ) / (pdn : ℝ)) / (S : ℝ) ≤ ((wMid : ℝ) + 1) / (S : ℝ) :=
          div_le_div_of_nonneg_right hdiv_hi hSR.le
        rw [add_div] at hdiv_hi'; rw [hrew] at hinc
        have h2a : (1 : ℝ) / (S : ℝ) + 1 / (S : ℝ) = 2 / (S : ℝ) := by ring
        linarith
      rw [abs_le]; constructor <;> linarith
    set z := ngCS.getD lo ⟨0, 0, 0⟩
    set vr := extractMod4 n z
    have hcos_mem : |Real.cos (2 * Real.pi * c * c97aCert.t (ngFin fi) + (n : ℝ) * (Real.pi / 2)) -
        (vr.1 : ℝ) / (S : ℝ)| ≤ (vr.2 : ℝ) / (S : ℝ) := by
      have hdm : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
      have harg : 2 * Real.pi * c * c97aCert.t (ngFin fi) + (n : ℝ) * (Real.pi / 2) =
          (2 * Real.pi * c * c97aCert.t (ngFin fi) + ((n % 4 : ℕ) : ℝ) * (Real.pi / 2)) +
          ((n / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
        have : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by exact_mod_cast hdm
        rw [this]; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      have hlt4 : n % 4 < 4 := Nat.mod_lt n (by decide)
      dsimp only [vr]; unfold extractMod4
      interval_cases hmod : n % 4
      · simpa using hcs_i.1
      · simp only [Nat.cast_one, one_mul, Real.cos_add_pi_div_two]
        have h1 : (Int.neg z.im : Int) = -z.im := rfl
        rw [h1]; push_cast
        rw [show -Real.sin (2 * Real.pi * c * c97aCert.t (ngFin fi)) - -(z.im : ℝ) / (S : ℝ) =
            -(Real.sin (2 * Real.pi * c * c97aCert.t (ngFin fi)) - (z.im : ℝ) / (S : ℝ)) by ring, abs_neg]
        exact hcs_i.2
      · push_cast; rw [show 2 * Real.pi * c * c97aCert.t (ngFin fi) + 2 * (Real.pi / 2) =
            2 * Real.pi * c * c97aCert.t (ngFin fi) + Real.pi by ring, Real.cos_add_pi]
        have h1 : (Int.neg z.re : Int) = -z.re := rfl
        rw [h1]; push_cast
        rw [show -Real.cos (2 * Real.pi * c * c97aCert.t (ngFin fi)) - -(z.re : ℝ) / (S : ℝ) =
            -(Real.cos (2 * Real.pi * c * c97aCert.t (ngFin fi)) - (z.re : ℝ) / (S : ℝ)) by ring, abs_neg]
        exact hcs_i.1
      · push_cast; rw [show 2 * Real.pi * c * c97aCert.t (ngFin fi) + 3 * (Real.pi / 2) =
            (2 * Real.pi * c * c97aCert.t (ngFin fi) + Real.pi) + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
        exact hcs_i.2
    have hmul_cast : ((Int.mul wMid vr.1 : Int) : ℝ) = (wMid : ℝ) * (vr.1 : ℝ) := by
      change ((wMid * vr.1 : Int) : ℝ) = _; push_cast; rfl
    have hrad_cast : ((Int.add (Int.mul 2 S) (Int.mul (iabs wMid) vr.2) : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) =
        2 / (S : ℝ) + |(wMid : ℝ)| / (S : ℝ) * ((vr.2 : ℝ) / (S : ℝ)) := by
      have h1 : Int.add (Int.mul 2 S) (Int.mul (iabs wMid) vr.2) = 2 * S + iabs wMid * vr.2 := rfl
      rw [h1]; push_cast; rw [iabs_cast_real]; field_simp [hSR.ne']
    rw [hmul_cast, hrad_cast]
    set W := c97aCert.kappa (ngFin fi) * (c97aCert.t (ngFin fi) / 32) ^ n
    set C := Real.cos (2 * Real.pi * c * c97aCert.t (ngFin fi) + (n : ℝ) * (Real.pi / 2))
    have hsp : W * C - (wMid : ℝ) * (vr.1 : ℝ) / ((S : ℝ) * (S : ℝ)) =
        (W - (wMid : ℝ) / (S : ℝ)) * C + ((wMid : ℝ) / (S : ℝ)) * (C - (vr.1 : ℝ) / (S : ℝ)) := by
      field_simp [hSR.ne']; ring
    rw [hsp]
    have hA : |(W - (wMid : ℝ) / (S : ℝ)) * C| ≤ 2 / (S : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul hw_err (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hB : |((wMid : ℝ) / (S : ℝ)) * (C - (vr.1 : ℝ) / (S : ℝ))| ≤
        |(wMid : ℝ)| / (S : ℝ) * ((vr.2 : ℝ) / (S : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos hSR]
      exact mul_le_mul_of_nonneg_left hcos_mem (div_nonneg (abs_nonneg _) hSR.le)
    exact (abs_add_le _ _).trans (add_le_add hA hB)

private lemma mem_ngSumAux {S : Int} (hS : 0 < S) {ngKapLo : Array Int} {ngTNum : Array ℕ}
    {ngCS : Array CBall} {c : ℝ}
    (hkap : ∀ i : Fin 60,
      ((ngKapLo.getD i.val 0 : Int) : ℝ) / (S : ℝ) ≤ c97aCert.kappa (ngFin i) ∧
      c97aCert.kappa (ngFin i) ≤ (((ngKapLo.getD i.val 0 + 1 : Int)) : ℝ) / (S : ℝ))
    (htN : ∀ i : Fin 60,
      c97aCert.t (ngFin i) = (ngTNum.getD i.val 0 : ℝ) / 1000000000 ∧ ngTNum.getD i.val 0 ≤ 32000000000)
    (hcs : ∀ i : Fin 60, (ngCS.getD i.val ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i)))
      (Real.sin (2 * Real.pi * c * c97aCert.t (ngFin i))))
    (n : ℕ) : ∀ (dep lo hi : ℕ), hi ≤ 60 → hi - lo ≤ 2 ^ dep →
    let res := ngSumAux S ngKapLo ngTNum ngCS n (Nat.pow 32000000000 n) lo hi dep
    |(∑ i ∈ Finset.Ico lo hi,
        if h : i < 60 then
          c97aCert.kappa (ngFin ⟨i, h⟩) * (c97aCert.t (ngFin ⟨i, h⟩) / 32) ^ n *
            Real.cos (2 * Real.pi * c * c97aCert.t (ngFin ⟨i, h⟩) + (n : ℝ) * (Real.pi / 2))
        else 0) - (res.1 : ℝ) / ((S : ℝ) * (S : ℝ))| ≤ (res.2 : ℝ) / ((S : ℝ) * (S : ℝ))
  | 0, lo, hi, hhi, hle => by
    unfold ngSumAux
    split_ifs with hlt
    · have hhi_eq : hi = lo + 1 := by omega
      subst hhi_eq
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h60 : lo < 60 := by omega
      simp only [h60, dite_true]
      exact mem_ngSumLeaf hS hkap htN hcs n lo h60
    · simp [Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hlt)]
  | dep + 1, lo, hi, hhi, hle => by
    unfold ngSumAux
    split_ifs with h1 h2
    · simp [Finset.Ico_eq_empty_of_le h1]
    · have hhi_eq : hi = lo + 1 := by omega
      subst hhi_eq
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h60 : lo < 60 := by omega
      simp only [h60, dite_true]
      exact mem_ngSumLeaf hS hkap htN hcs n lo h60
    · set mid := (lo + hi) / 2
      have hp : 2 ^ (dep + 1) = 2 * 2 ^ dep := by rw [pow_succ']
      have hL := mem_ngSumAux hS hkap htN hcs n dep lo mid (by omega) (by omega)
      have hR := mem_ngSumAux hS hkap htN hcs n dep mid hi hhi (by omega)
      set L := ngSumAux S ngKapLo ngTNum ngCS n (Nat.pow 32000000000 n) lo mid dep
      set R := ngSumAux S ngKapLo ngTNum ngCS n (Nat.pow 32000000000 n) mid hi dep
      simp only [forceInt_eq]
      have hIco : Finset.Ico lo hi = Finset.Ico lo mid ∪ Finset.Ico mid hi :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hdisj : Disjoint (Finset.Ico lo mid) (Finset.Ico mid hi) :=
        Finset.Ico_disjoint_Ico_consecutive lo mid hi
      have hadd1 : ((Int.add L.1 R.1 : Int) : ℝ) = (L.1 : ℝ) + (R.1 : ℝ) := by
        change ((L.1 + R.1 : Int) : ℝ) = _; push_cast; rfl
      have hadd2 : ((Int.add L.2 R.2 : Int) : ℝ) = (L.2 : ℝ) + (R.2 : ℝ) := by
        change ((L.2 + R.2 : Int) : ℝ) = _; push_cast; rfl
      rw [hIco, Finset.sum_union hdisj, hadd1, hadd2]
      have hsp : ∀ a b c d e : ℝ, (a + b) - (c + d) / e = (a - c / e) + (b - d / e) := by intros; ring
      rw [hsp, add_div]
      exact (abs_add_le _ _).trans (add_le_add hL hR)

private lemma div_sq_le_ediv_add_one_cc {S : Int} (hS : 0 < S) (r : Int) :
    (r : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (((Int.ediv r S + 1 : Int) : ℝ)) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hm := Int.mul_ediv_add_emod r S
  have hlt := Int.emod_lt_of_pos r hS
  have hle : r ≤ (Int.ediv r S + 1) * S := by
    have hdef : Int.ediv r S = r / S := rfl
    rw [hdef]; nlinarith
  have hleR : (r : ℝ) ≤ ((Int.ediv r S + 1 : Int) : ℝ) * (S : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ (mul_pos hSR hSR) hSR]
  nlinarith

private lemma abs_ediv_err_cc {S : Int} (hS : 0 < S) (a : Int) :
    |(a : ℝ) / ((S : ℝ) * (S : ℝ)) - ((Int.ediv a S : Int) : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hm := Int.mul_ediv_add_emod a S
  have hnn := Int.emod_nonneg a (ne_of_gt hS)
  have hlt := Int.emod_lt_of_pos a hS
  have hlo : (Int.ediv a S) * S ≤ a := by
    have hdef : Int.ediv a S = a / S := rfl; rw [hdef]; nlinarith
  have hhi : a ≤ (Int.ediv a S + 1) * S := by
    have hdef : Int.ediv a S = a / S := rfl; rw [hdef]; nlinarith
  have hloR : ((Int.ediv a S : Int) : ℝ) * (S : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlo
  have hhiR : (a : ℝ) ≤ ((Int.ediv a S : Int) : ℝ) * (S : ℝ) + (S : ℝ) := by
    have : (a : ℝ) ≤ ((Int.ediv a S + 1 : Int) : ℝ) * (S : ℝ) := by exact_mod_cast hhi
    push_cast at this; linarith
  have h1 : ((Int.ediv a S : Int) : ℝ) / (S : ℝ) ≤ (a : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    rw [div_le_div_iff₀ hSR (mul_pos hSR hSR)]; nlinarith
  have h2 : (a : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ ((Int.ediv a S : Int) : ℝ) / (S : ℝ) + 1 / (S : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (mul_pos hSR hSR) hSR]; nlinarith
  rw [abs_le]; constructor <;> linarith

lemma mem_ngSumUnscaled {S : Int} (hS : 0 < S) {ngKapLo : Array Int} {ngTNum : Array ℕ}
    {ngCS : Array CBall} {c : ℝ}
    (hkap : ∀ i : Fin 60,
      ((ngKapLo.getD i.val 0 : Int) : ℝ) / (S : ℝ) ≤ c97aCert.kappa (ngFin i) ∧
      c97aCert.kappa (ngFin i) ≤ (((ngKapLo.getD i.val 0 + 1 : Int)) : ℝ) / (S : ℝ))
    (htN : ∀ i : Fin 60,
      c97aCert.t (ngFin i) = (ngTNum.getD i.val 0 : ℝ) / 1000000000 ∧ ngTNum.getD i.val 0 ≤ 32000000000)
    (hcs : ∀ i : Fin 60, (ngCS.getD i.val ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i)))
      (Real.sin (2 * Real.pi * c * c97aCert.t (ngFin i))))
    (n : ℕ) :
    (ngSumUnscaled S ngKapLo ngTNum ngCS n).Mem S
      (∑ i : Fin 60, c97aCert.kappa (ngFin i) * (c97aCert.t (ngFin i) / 32) ^ n *
        Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2))) := by
  have haux := mem_ngSumAux hS hkap htN hcs n 6 0 60 (le_refl 60) (by decide)
  have hfin : ∑ i ∈ Finset.Ico 0 60,
      (if h : i < 60 then
        c97aCert.kappa (ngFin ⟨i, h⟩) * (c97aCert.t (ngFin ⟨i, h⟩) / 32) ^ n *
          Real.cos (2 * Real.pi * c * c97aCert.t (ngFin ⟨i, h⟩) + (n : ℝ) * (Real.pi / 2))
       else 0) =
      ∑ i : Fin 60, c97aCert.kappa (ngFin i) * (c97aCert.t (ngFin i) / 32) ^ n *
        Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2)) := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  rw [hfin] at haux
  unfold ngSumUnscaled DIv.Mem
  set res := ngSumAux S ngKapLo ngTNum ngCS n (Nat.pow 32000000000 n) 0 60 6
  simp only [forceInt_eq]
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have herr_le : (res.2 : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (((Int.ediv res.2 S + 1 : Int) : ℝ)) / (S : ℝ) :=
    div_sq_le_ediv_add_one_cc hS res.2
  have hediv : |(res.1 : ℝ) / ((S : ℝ) * (S : ℝ)) - ((Int.ediv res.1 S : Int) : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) :=
    abs_ediv_err_cc hS res.1
  have htot : |(∑ i : Fin 60, c97aCert.kappa (ngFin i) * (c97aCert.t (ngFin i) / 32) ^ n *
        Real.cos (2 * Real.pi * c * c97aCert.t (ngFin i) + (n : ℝ) * (Real.pi / 2))) -
      ((Int.ediv res.1 S : Int) : ℝ) / (S : ℝ)| ≤
      ((Int.add (Int.ediv res.2 S) 2 : Int) : ℝ) / (S : ℝ) := by
    have hsp : ∀ x a b : ℝ, x - b = (x - a) + (a - b) := by intros; ring
    rw [hsp _ ((res.1 : ℝ) / ((S : ℝ) * (S : ℝ))) (((Int.ediv res.1 S : Int) : ℝ) / (S : ℝ))]
    have hrad : ((Int.add (Int.ediv res.2 S) 2 : Int) : ℝ) / (S : ℝ) =
        (((Int.ediv res.2 S + 1 : Int) : ℝ)) / (S : ℝ) + 1 / (S : ℝ) := by
      have : Int.add (Int.ediv res.2 S) 2 = (Int.ediv res.2 S + 1) + 1 := by
        change Int.ediv res.2 S + 2 = (Int.ediv res.2 S + 1) + 1; omega
      rw [this]; push_cast; ring
    rw [hrad]
    exact (abs_add_le _ _).trans (add_le_add (haux.trans herr_le) hediv)
  rw [abs_le] at htot
  have hsub : (Int.sub (Int.ediv res.1 S) (Int.add (Int.ediv res.2 S) 2) : Int) =
      Int.ediv res.1 S - Int.add (Int.ediv res.2 S) 2 := rfl
  have hadd : (Int.add (Int.ediv res.1 S) (Int.add (Int.ediv res.2 S) 2) : Int) =
      Int.ediv res.1 S + Int.add (Int.ediv res.2 S) 2 := rfl
  rw [hsub, hadd]; push_cast; rw [sub_div, add_div]
  constructor <;> linarith


lemma abs_hTotal_sub_hCore_le_of_ge_10 {x : ℝ} (hx : 10 ≤ x)
    (hy10 : ∀ k : Fin certK, c97aCert.y k < 10) :
    |c97aCert.hTotal x - c97aCert.hCore x| ≤
      ∑ k : Fin certK, |c97aCert.a k| / (Real.pi ^ 2 * 24 * (10 - c97aCert.y k)) := by
  rw [c97aCert.hTotal_eq x]
  have hstep0 : c97aCert.hStep x = 0 := by
    unfold DualCert.hStep
    apply Finset.sum_eq_zero; intro k _
    have hnot : ¬ (|x| < c97aCert.y k) := by
      rw [abs_of_nonneg (by linarith)]; linarith [hy10 k]
    simp [hnot]
  rw [hstep0, add_zero, sub_sub_cancel_left, abs_neg]
  unfold DualCert.hSiTail
  rw [abs_mul, abs_of_pos (div_pos one_pos Real.pi_pos), c97aCert_T]
  calc (1 / Real.pi) * |∑ k : Fin certK, c97aCert.a k *
        (Si (2 * Real.pi * 24 * (c97aCert.y k + x)) + Si (2 * Real.pi * 24 * (c97aCert.y k - x)))|
      ≤ (1 / Real.pi) * ∑ k : Fin certK, |c97aCert.a k *
          (Si (2 * Real.pi * 24 * (c97aCert.y k + x)) + Si (2 * Real.pi * 24 * (c97aCert.y k - x)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ k : Fin certK, (1 / Real.pi) * (|c97aCert.a k| *
          |Si (2 * Real.pi * 24 * (c97aCert.y k + x)) + Si (2 * Real.pi * 24 * (c97aCert.y k - x))|) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [abs_mul]
    _ ≤ ∑ k : Fin certK, |c97aCert.a k| / (Real.pi ^ 2 * 24 * (10 - c97aCert.y k)) := by
        apply Finset.sum_le_sum; intro k _
        have hneg : 2 * Real.pi * 24 * (c97aCert.y k - x) = -(2 * Real.pi * 24 * (x - c97aCert.y k)) := by ring
        rw [hneg, Si_neg, ← sub_eq_add_neg]
        have hu10 : 0 < 10 - c97aCert.y k := sub_pos.mpr (hy10 k)
        have hux : 0 < x - c97aCert.y k := by linarith
        have hu2 : 0 < 2 * Real.pi * 24 * (x - c97aCert.y k) := by positivity
        have hle : 2 * Real.pi * 24 * (x - c97aCert.y k) ≤ 2 * Real.pi * 24 * (c97aCert.y k + x) := by
          nlinarith [Real.pi_pos, c97aCert.hy_pos k]
        have hsi := abs_Si_sub_le hu2 hle
        have hmon : 2 / (2 * Real.pi * 24 * (x - c97aCert.y k)) ≤ 2 / (2 * Real.pi * 24 * (10 - c97aCert.y k)) := by
          apply div_le_div_of_nonneg_left two_pos.le (by positivity)
          nlinarith [Real.pi_pos]
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsi.trans hmon) (abs_nonneg (c97aCert.a k)))
          (div_nonneg one_pos.le Real.pi_pos.le)
        refine h1.trans_eq ?_
        field_simp [Real.pi_ne_zero, hu10.ne']


@[inline] def rotP3Pi2 (cs : CIv) : CIv := (cs.2, fneg cs.1)

@[inline] def rotM3Pi2 (cs : CIv) : CIv := (fneg cs.2, cs.1)

lemma mem_rotP3Pi2 {S : Int} {v : ℝ} {cs : CIv} (h : cs.Mem S (Real.cos v) (Real.sin v)) :
    (rotP3Pi2 cs).Mem S (Real.cos (v + 3 * Real.pi / 2)) (Real.sin (v + 3 * Real.pi / 2)) := by
  unfold rotP3Pi2 CIv.Mem
  rw [fneg_eq, show v + 3 * Real.pi / 2 = (v + Real.pi) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi, neg_neg]
  exact ⟨h.2, DIv.mem_neg h.1⟩

lemma mem_rotM3Pi2 {S : Int} {v : ℝ} {cs : CIv} (h : cs.Mem S (Real.cos v) (Real.sin v)) :
    (rotM3Pi2 cs).Mem S (Real.cos (v - 3 * Real.pi / 2)) (Real.sin (v - 3 * Real.pi / 2)) := by
  unfold rotM3Pi2 CIv.Mem
  rw [fneg_eq, show v - 3 * Real.pi / 2 = (v - Real.pi) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_sub_pi, Real.cos_sub_pi, neg_neg]
  exact ⟨DIv.mem_neg h.2, h.1⟩

noncomputable def siE (v₀ : ℝ) (j : ℕ) : ℝ := (3 * Real.pi / 4) ^ j * SiDerivTaylor v₀ j

lemma siE_rec {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (j : ℕ) :
    siE v₀ j =
      (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * (3 * Real.pi / 4) ^ j / (j.factorial : ℝ) -
        if j = 0 then 0 else (3 * Real.pi / 4) * siE v₀ (j - 1)) / v₀ := by
  have h := SiDerivTaylor_rec v₀ j j (le_refl j)
  have hm := congrArg (fun x => (3 * Real.pi / 4) ^ j * x) h
  unfold siE
  have h1 : (3 * Real.pi / 4) ^ j * (if j = 0 then 0 else SiDerivTaylor v₀ (j - 1)) =
      if j = 0 then 0 else (3 * Real.pi / 4) * ((3 * Real.pi / 4) ^ (j - 1) * SiDerivTaylor v₀ (j - 1)) := by
    split_ifs with h0
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [Nat.succ_sub_one, pow_succ']; ring
  rw [mul_add, h1] at hm
  rw [eq_div_iff hv₀]
  linarith [show (3 * Real.pi / 4) ^ j * (v₀ * SiDerivTaylor v₀ j) =
      (3 * Real.pi / 4) ^ j * SiDerivTaylor v₀ j * v₀ by ring,
    show (3 * Real.pi / 4) ^ j * (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) / (j.factorial : ℝ)) =
      Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * (3 * Real.pi / 4) ^ j / (j.factorial : ℝ) by ring]

def siTaylorLoop (S : Int) (Delta v0 sv0 cv0 : DIv) (dPowFacArr : Array DIv) :
    ℕ → ℕ → DIv → List DIv → List DIv
  | 0, _, _, accRev => accRev.reverse
  | rem + 1, j, prevD, accRev =>
    let tr := match j % 4 with
      | 0 => sv0
      | 1 => cv0
      | 2 => fneg sv0
      | _ => fneg cv0
    let Sj := fmul S tr (dPowFacArr.getD j ⟨0, 0⟩)
    let num := if j = 0 then Sj else fsub Sj (fmul S Delta prevD)
    match fdivNz S num v0 with
    | ⟨dlo, dhi⟩ =>
      let Dj : DIv := ⟨dlo, dhi⟩
      match fdivNat (fmul S Delta Dj) (j + 1) with
      | ⟨clo, chi⟩ =>
        siTaylorLoop S Delta v0 sv0 cv0 dPowFacArr rem (j + 1) Dj (⟨clo, chi⟩ :: accRev)

lemma siTaylorLoop_length (S : Int) (Delta v0 sv0 cv0 : DIv) (dPowFacArr : Array DIv) :
    ∀ (rem j : ℕ) (prevD : DIv) (accRev : List DIv),
      (siTaylorLoop S Delta v0 sv0 cv0 dPowFacArr rem j prevD accRev).length = accRev.length + rem
  | 0, _, _, accRev => by simp [siTaylorLoop]
  | rem + 1, j, prevD, accRev => by
      dsimp only [siTaylorLoop]
      cases fdivNz S _ v0 with | mk dlo dhi =>
      cases fdivNat (fmul S Delta ⟨dlo, dhi⟩) (j + 1) with | mk clo chi =>
      rw [siTaylorLoop_length S Delta v0 sv0 cv0 dPowFacArr rem (j + 1)]
      simp; omega

lemma mem_siTaylorLoop {S : Int} (hS : 0 < S) {Delta v0 sv0 cv0 : DIv} {dPowFacArr : Array DIv}
    {v₀ : ℝ} (hDelta : Delta.Mem S (3 * Real.pi / 4))
    (hv0 : v0.Mem S v₀) (hv0_nz : 0 < v0.lo ∨ v0.hi < 0)
    (hsv0 : sv0.Mem S (Real.sin v₀)) (hcv0 : cv0.Mem S (Real.cos v₀))
    (hdPF : ∀ j, j < dPowFacArr.size → (dPowFacArr.getD j ⟨0, 0⟩).Mem S ((3 * Real.pi / 4) ^ j / (j.factorial : ℝ))) :
    ∀ (rem j : ℕ) (prevD : DIv) (accRev : List DIv),
      j + rem ≤ dPowFacArr.size →
      (hlen : accRev.length = j) →
      (j > 0 → prevD.Mem S (siE v₀ (j - 1))) →
      (∀ idx (hidx : idx < j),
        (accRev.reverse[idx]'(by rw [List.length_reverse, hlen]; exact hidx)).Mem S
          ((3 * Real.pi / 4) * siE v₀ idx / ((idx + 1 : ℕ) : ℝ))) →
      ∀ idx (hidx : idx < j + rem),
        ((siTaylorLoop S Delta v0 sv0 cv0 dPowFacArr rem j prevD accRev)[idx]'(by rw [siTaylorLoop_length, hlen]; exact hidx)).Mem S
          ((3 * Real.pi / 4) * siE v₀ idx / ((idx + 1 : ℕ) : ℝ))
  | 0, j, _, accRev, _, hlen, _, hacc => by
    intro idx hidx
    simpa [siTaylorLoop] using hacc idx (by omega)
  | rem + 1, j, prevD, accRev, hsz, hlen, hprev, hacc => by
    have hv₀_ne : v₀ ≠ 0 := by
      have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      rcases hv0_nz with hp | hn
      · exact (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hSR) hv0.1).ne'
      · exact (lt_of_le_of_lt hv0.2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) hSR)).ne
    set tr := match j % 4 with | 0 => sv0 | 1 => cv0 | 2 => fneg sv0 | _ => fneg cv0
    have htr : tr.Mem S (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2))) := by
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
    set Sj := fmul S tr (dPowFacArr.getD j ⟨0, 0⟩)
    have hSj : Sj.Mem S (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * ((3 * Real.pi / 4) ^ j / (j.factorial : ℝ))) := by
      dsimp only [Sj]; rw [fmul_eq]; exact DIv.mem_mul hS htr (hdPF j (by omega))
    set num := if j = 0 then Sj else fsub Sj (fmul S Delta prevD)
    have hnum : num.Mem S
        (Real.cos (v₀ - Real.pi / 2 + (j : ℝ) * (Real.pi / 2)) * (3 * Real.pi / 4) ^ j / (j.factorial : ℝ) -
          if j = 0 then 0 else (3 * Real.pi / 4) * siE v₀ (j - 1)) := by
      dsimp only [num]
      split_ifs with h0
      · simpa [mul_div_assoc] using hSj
      · rw [fsub_eq, fmul_eq]
        have hsub := DIv.mem_sub hSj (DIv.mem_mul hS hDelta (hprev (by omega)))
        simpa [mul_div_assoc] using hsub
    set Dj := fdivNz S num v0
    have hDj : Dj.Mem S (siE v₀ j) := by
      rw [siE_rec hv₀_ne j]; dsimp only [Dj]; rw [fdivNz_eq]
      exact DIv.mem_divNz hS hnum hv0 hv0_nz
    set Cnext := fdivNat (fmul S Delta Dj) (j + 1)
    have hCnext : Cnext.Mem S ((3 * Real.pi / 4) * siE v₀ j / ((j + 1 : ℕ) : ℝ)) := by
      dsimp only [Cnext]; rw [fdivNat_eq, fmul_eq]
      exact DIv.mem_divNat hS (DIv.mem_mul hS hDelta hDj) (Nat.succ_pos j)
    have hacc' : ∀ idx (hidx : idx < j + 1),
        ((Cnext :: accRev).reverse[idx]'(by rw [List.length_reverse]; simp [hlen]; omega)).Mem S
          ((3 * Real.pi / 4) * siE v₀ idx / ((idx + 1 : ℕ) : ℝ)) := by
      intro idx hidx
      simp only [List.reverse_cons]
      by_cases hlt : idx < j
      · have hget : (accRev.reverse ++ [Cnext])[idx]'(by simp [hlen]; omega) =
            accRev.reverse[idx]'(by simp [hlen]; omega) :=
          List.getElem_append_left (by simp [hlen]; omega)
        rw [hget]; exact hacc idx hlt
      · have heq : idx = j := by omega
        subst heq
        have hget : (accRev.reverse ++ [Cnext])[idx]'(by simp [hlen]) = Cnext := by
          rw [List.getElem_append_right (by simp [hlen])]
          simp [hlen]
        rw [hget]; exact hCnext
    have hih := mem_siTaylorLoop hS hDelta hv0 hv0_nz hsv0 hcv0 hdPF rem (j + 1) Dj (Cnext :: accRev)
      (by omega) (by simp [hlen]) (fun _ => by simpa using hDj) hacc'
    intro idx hidx
    dsimp only [siTaylorLoop]
    exact hih idx (by omega)

lemma mem_siMaclaurinLoop {S : Int} (hS : 0 < S) {v : ℝ} {V2 : DIv} (hV2 : V2.Mem S (v * v)) :
    ∀ (rem j : ℕ) (term acc : DIv), 1 ≤ j →
      term.Mem S ((-1 : ℝ) ^ (j - 1) * v ^ (2 * j - 1) / ((2 * j - 1).factorial : ℝ)) →
      acc.Mem S (∑ k ∈ Finset.range j, (-1 : ℝ) ^ k * v ^ (2 * k + 1) /
        (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ))) →
      let res := DIv.siMaclaurinLoop S V2 j rem term acc
      res.1.Mem S ((-1 : ℝ) ^ (j + rem - 1) * v ^ (2 * (j + rem) - 1) / ((2 * (j + rem) - 1).factorial : ℝ)) ∧
      res.2.Mem S (∑ k ∈ Finset.range (j + rem), (-1 : ℝ) ^ k * v ^ (2 * k + 1) /
        (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ)))
  | 0, j, term, acc, _, ht, ha => by
    simp only [DIv.siMaclaurinLoop, Nat.add_zero]
    exact ⟨ht, ha⟩
  | rem + 1, j, term, acc, hj, ht, ha => by
    unfold DIv.siMaclaurinLoop
    have hq : 0 < (2 * j) * (2 * j + 1) := by positivity
    have hnext : -((-1 : ℝ) ^ (j - 1) * v ^ (2 * j - 1) / ((2 * j - 1).factorial : ℝ) * (v * v)) /
        (((2 * j) * (2 * j + 1) : ℕ) : ℝ) =
        (-1 : ℝ) ^ j * v ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
      have hfac : ((2 * j + 1).factorial : ℝ) =
          (((2 * j) * (2 * j + 1) : ℕ) : ℝ) * ((2 * j - 1).factorial : ℝ) := by
        have h1 : 2 * j = (2 * j - 1) + 1 := by omega
        rw [Nat.factorial_succ, h1, Nat.factorial_succ, ← h1]; push_cast; ring
      have hp : v ^ (2 * j + 1) = v ^ (2 * j - 1) * (v * v) := by
        rw [show 2 * j + 1 = (2 * j - 1) + 2 by omega, pow_add, _root_.sq]
      have hsig : -((-1 : ℝ) ^ (j - 1)) = (-1 : ℝ) ^ j := by
        have : j = (j - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]; ring
      have hf1 : ((2 * j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hqR : (((2 * j) * (2 * j + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [hfac, hp, ← hsig]; field_simp
    have hterm' : ((DIv.mul S term V2).neg.divNat ((2 * j) * (2 * j + 1))).Mem S
        ((-1 : ℝ) ^ j * v ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
      rw [← hnext]; exact DIv.mem_divNat hS (DIv.mem_neg (DIv.mem_mul hS ht hV2)) hq
    have hdiv : (((DIv.mul S term V2).neg.divNat ((2 * j) * (2 * j + 1))).divNat (2 * j + 1)).Mem S
        ((-1 : ℝ) ^ j * v ^ (2 * j + 1) / (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ))) := by
      have h := DIv.mem_divNat hS hterm' (q := 2 * j + 1) (Nat.succ_pos (2 * j))
      simpa [div_div, mul_comm] using h
    have hacc' : (acc.add (((DIv.mul S term V2).neg.divNat ((2 * j) * (2 * j + 1))).divNat (2 * j + 1))).Mem S
        (∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * v ^ (2 * k + 1) /
          (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ))) := by
      rw [Finset.sum_range_succ]; exact DIv.mem_add ha hdiv
    have hih := mem_siMaclaurinLoop hS hV2 rem (j + 1) _ _ (by omega)
      (by simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hterm') hacc'
    rwa [show j + 1 + rem = j + (rem + 1) by omega] at hih

lemma mem_siMaclaurin {S : Int} (hS : 0 < S) {terms : ℕ} (ht : 1 ≤ terms) {v : ℝ} {V : DIv}
    (hV : V.Mem S v) :
    (DIv.siMaclaurin S terms V).Mem S (Si v) := by
  unfold DIv.siMaclaurin
  have hV2 := DIv.mem_sq hS hV
  have h1t : V.Mem S ((-1 : ℝ) ^ (1 - 1) * v ^ (2 * 1 - 1) / ((2 * 1 - 1).factorial : ℝ)) := by simpa using hV
  have h1a : V.Mem S (∑ k ∈ Finset.range 1, (-1 : ℝ) ^ k * v ^ (2 * k + 1) /
      (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ))) := by simpa using hV
  have hloop := mem_siMaclaurinLoop hS hV2 (terms - 1) 1 V V (le_refl 1) h1t h1a
  rw [show 1 + (terms - 1) = terms by omega] at hloop
  set res := DIv.siMaclaurinLoop S (DIv.sq S V) 1 (terms - 1) V V
  have hlt_abs : |(-1 : ℝ) ^ (terms - 1) * v ^ (2 * terms - 1) / ((2 * terms - 1).factorial : ℝ)| ≤
      (res.1.absHi : ℝ) / (S : ℝ) := DIv.abs_le_absHi hS hloop.1
  have hterm_abs : |v| ^ (2 * terms - 1) / ((2 * terms - 1).factorial : ℝ) ≤ (res.1.absHi : ℝ) / (S : ℝ) := by
    rwa [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
         Nat.abs_cast] at hlt_abs
  have hv2_abs : |v| ^ 2 ≤ ((DIv.sq S V).hi : ℝ) / (S : ℝ) := by
    rw [sq_abs, _root_.sq]; exact hV2.2
  have hmem_t : (⟨0, res.1.absHi⟩ : DIv).Mem S (|v| ^ (2 * terms - 1) / ((2 * terms - 1).factorial : ℝ)) :=
    ⟨by simp; positivity, hterm_abs⟩
  have hmem_v2 : (⟨0, (DIv.sq S V).hi⟩ : DIv).Mem S (|v| ^ 2) :=
    ⟨by simp; positivity, hv2_abs⟩
  have hq : 0 < (2 * terms) * (2 * terms + 1) * (2 * terms + 1) := by positivity
  have hrem_mem := DIv.mem_divNat hS (DIv.mem_mul hS hmem_t hmem_v2) hq
  have hrem_eq : |v| ^ (2 * terms - 1) / ((2 * terms - 1).factorial : ℝ) * |v| ^ 2 /
      (((2 * terms) * (2 * terms + 1) * (2 * terms + 1) : ℕ) : ℝ) =
      |v| ^ (2 * terms + 1) / (((2 * terms + 1).factorial : ℝ) * ((2 * terms + 1 : ℕ) : ℝ)) := by
    have hfac : ((2 * terms + 1).factorial : ℝ) =
        (((2 * terms) * (2 * terms + 1) : ℕ) : ℝ) * ((2 * terms - 1).factorial : ℝ) := by
      have h1 : 2 * terms = (2 * terms - 1) + 1 := by omega
      rw [Nat.factorial_succ, h1, Nat.factorial_succ, ← h1]; push_cast; ring
    have hp : |v| ^ (2 * terms + 1) = |v| ^ (2 * terms - 1) * |v| ^ 2 := by
      rw [← pow_add, show 2 * terms - 1 + 2 = 2 * terms + 1 by omega]
    have hf1 : ((2 * terms - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1n : ((2 * terms : ℕ) : ℝ) ≠ 0 := by positivity
    have h2n : ((2 * terms + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, hp]; push_cast; field_simp
  rw [hrem_eq] at hrem_mem
  exact DIv.mem_widen hloop.2 ((abs_Si_sub_maclaurin_le terms v).trans hrem_mem.2)

def polyMulQuad (S : Int) (q0 q1 q2 : DIv) (P : List DIv) : List DIv :=
  let z0 : DIv := ⟨0, 0⟩
  let a0 := P.map (fun c => fmul S c q0) ++ [z0, z0]
  let a1 := [z0] ++ P.map (fun c => fmul S c q1) ++ [z0]
  let a2 := [z0, z0] ++ P.map (fun c => fmul S c q2)
  List.zipWith fadd (List.zipWith fadd a0 a1) a2

def polyAddPad (A B : List DIv) : List DIv :=
  match A, B with
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => fadd a b :: polyAddPad as bs

def siMaclaurinPolyLoop (S : Int) (q0 q1 q2 : DIv) : ℕ → ℕ → List DIv → List DIv → List DIv
  | 0, _, _, acc => acc
  | rem + 1, j, tPoly, acc =>
    let denom := (2 * j) * (2 * j + 1)
    let tPoly' := (polyMulQuad S q0 q1 q2 tPoly).map (fun c => fdivNat (fneg c) denom)
    let acc' := polyAddPad acc (tPoly'.map (fun c => fdivNat c (2 * j + 1)))
    siMaclaurinPolyLoop S q0 q1 q2 rem (j + 1) tPoly' acc'

def siMaclaurinPolyU (S : Int) (Delta vMk : DIv) (terms : ℕ) : List DIv :=
  let q0 := fsq S vMk
  let q1 := fneg (fscale 2 (fmul S vMk Delta))
  let q2 := fsq S Delta
  let init := [vMk, fneg Delta]
  siMaclaurinPolyLoop S q0 q1 q2 (terms - 1) 1 init init

private lemma poly_eval_quad {S : Int} (hS : 0 < S) {q0r q1r q2r : ℝ} {q0 q1 q2 : DIv}
    (hq0 : q0.Mem S q0r) (hq1 : q1.Mem S q1r) (hq2 : q2.Mem S q2r)
    (P : List DIv) (Pr : List ℝ) (hlen : P.length = Pr.length)
    (hP : ∀ i (hi : i < P.length), (P[i]).Mem S (Pr[i]'(hlen ▸ hi))) :
    ∃ Qr : List ℝ, ∃ hlenQ : (polyMulQuad S q0 q1 q2 P).length = Qr.length,
      (∀ i (hi : i < (polyMulQuad S q0 q1 q2 P).length),
        ((polyMulQuad S q0 q1 q2 P)[i]).Mem S (Qr[i]'(hlenQ ▸ hi))) ∧
      (∀ u : ℝ, (∑ i ∈ Finset.range Qr.length, Qr.getD i 0 * u ^ i) =
        (∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) * (q0r + q1r * u + q2r * u ^ 2)) := by
  let r0 : List ℝ := Pr.map (· * q0r) ++ [0, 0]
  let r1 : List ℝ := [0] ++ Pr.map (· * q1r) ++ [0]
  let r2 : List ℝ := [0, 0] ++ Pr.map (· * q2r)
  let Qr : List ℝ := List.zipWith (· + ·) (List.zipWith (· + ·) r0 r1) r2
  have hQlen : Qr.length = Pr.length + 2 := by simp [Qr, r0, r1, r2]
  have hPlen : (polyMulQuad S q0 q1 q2 P).length = P.length + 2 := by simp [polyMulQuad]
  refine ⟨Qr, by omega, ?_, fun u => ?_⟩
  · intro i hi
    have hiP : i < P.length + 2 := by omega
    have hz0 : (⟨0, 0⟩ : DIv).Mem S 0 := by simp [DIv.Mem]
    have hget0 : ((P.map (fun c => fmul S c q0) ++ [⟨0, 0⟩, ⟨0, 0⟩])[i]'(by simp; omega)).Mem S
        (r0[i]'(by simp [r0]; omega)) := by
      by_cases hlt : i < P.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_map, List.getElem_map, fmul_eq]
        exact DIv.mem_mul hS (hP i hlt) hq0
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        have hcase : i - P.length = 0 ∨ i - P.length = 1 := by omega
        rcases hcase with h0 | h1
        · simp [h0, hz0, ← hlen]
        · simp [h1, hz0, ← hlen]
    have hget1 : (([⟨0, 0⟩] ++ P.map (fun c => fmul S c q1) ++ [⟨0, 0⟩])[i]'(by simp; omega)).Mem S
        (r1[i]'(by simp [r1]; omega)) := by
      by_cases h0 : i = 0
      · subst h0; simp [r1, hz0]
      · by_cases hlt : i < P.length + 1
        · have h1 : i - 1 < P.length := by omega
          have hL : ([⟨0, 0⟩] ++ P.map (fun c => fmul S c q1) ++ [⟨0, 0⟩])[i]'(by simp; omega) =
              fmul S (P[i - 1]'h1) q1 := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp [List.getElem_map]
          have hR : r1[i]'(by simp [r1]; omega) = Pr[i - 1]'(hlen ▸ h1) * q1r := by
            dsimp only [r1]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp [List.getElem_map]
          rw [hL, hR, fmul_eq]; exact DIv.mem_mul hS (hP (i - 1) h1) hq1
        · have heq : i = P.length + 1 := by omega
          subst heq
          have hL : ([⟨0, 0⟩] ++ P.map (fun c => fmul S c q1) ++ [⟨0, 0⟩])[P.length + 1]'(by simp) = ⟨0, 0⟩ := by
            rw [List.getElem_append_right (by simp)]; simp
          have hR : r1[P.length + 1]'(by simp [r1]; omega) = 0 := by
            dsimp only [r1]; rw [List.getElem_append_right (by simp [hlen])]; simp [hlen]
          rw [hL, hR]; exact hz0
    have hget2 : (([⟨0, 0⟩, ⟨0, 0⟩] ++ P.map (fun c => fmul S c q2))[i]'(by simp; omega)).Mem S
        (r2[i]'(by simp [r2]; omega)) := by
      by_cases h2 : i < 2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        interval_cases i <;> exact hz0
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.getElem_map, fmul_eq]
        exact DIv.mem_mul hS (hP (i - 2) (by omega)) hq2
    have hz : (polyMulQuad S q0 q1 q2 P)[i]'hi =
        fadd (fadd ((P.map (fun c => fmul S c q0) ++ [⟨0, 0⟩, ⟨0, 0⟩])[i]'(by simp; omega))
                   (([⟨0, 0⟩] ++ P.map (fun c => fmul S c q1) ++ [⟨0, 0⟩])[i]'(by simp; omega)))
             (([⟨0, 0⟩, ⟨0, 0⟩] ++ P.map (fun c => fmul S c q2))[i]'(by simp; omega)) := by
      simp only [polyMulQuad, List.getElem_zipWith]
    rw [hz, fadd_eq, fadd_eq]
    simp only [Qr, List.getElem_zipWith]
    exact DIv.mem_add (DIv.mem_add hget0 hget1) hget2
  · rw [hQlen]
    have hterm : ∀ i ∈ Finset.range (Pr.length + 2),
        Qr.getD i 0 * u ^ i = r0.getD i 0 * u ^ i + r1.getD i 0 * u ^ i + r2.getD i 0 * u ^ i := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have h1 : Qr.getD i 0 = r0.getD i 0 + r1.getD i 0 + r2.getD i 0 := by
        simp only [List.getD_eq_getElem?_getD, Qr, List.getElem?_zipWith]
        have hr0 : i < r0.length := by simp [r0]; omega
        have hr1 : i < r1.length := by simp [r1]; omega
        have hr2 : i < r2.length := by simp [r2]; omega
        simp [List.getElem?_eq_getElem hr0, List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2]
      rw [h1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hS0 : ∑ i ∈ Finset.range (Pr.length + 2), r0.getD i 0 * u ^ i =
        (∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) * q0r := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_mul]
      have hz1 : r0.getD Pr.length 0 = 0 := by
        simp [r0, List.getD_eq_getElem?_getD]
      have hz2 : r0.getD (Pr.length + 1) 0 = 0 := by
        simp [r0, List.getD_eq_getElem?_getD]
      rw [hz1, hz2, zero_mul, zero_mul, add_zero, add_zero]
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_range] at hi
      have hg : r0.getD i 0 = Pr.getD i 0 * q0r := by
        dsimp only [r0]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hi),
            List.getElem?_map, List.getElem?_eq_getElem hi]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hg]; ring
    have hS1 : ∑ i ∈ Finset.range (Pr.length + 2), r1.getD i 0 * u ^ i =
        (∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) * (q1r * u) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_mul]
      have hz0 : r1.getD 0 0 = 0 := by simp [r1]
      have hz2 : r1.getD (Pr.length + 1) 0 = 0 := by
        simp [r1, List.getD_eq_getElem?_getD]
      rw [hz0, hz2, zero_mul, zero_mul, add_zero, add_zero]
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_range] at hi
      have hg : r1.getD (i + 1) 0 = Pr.getD i 0 * q1r := by
        dsimp only [r1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel,
            List.getElem?_map, List.getElem?_eq_getElem hi]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hg, pow_succ]; ring
    have hS2 : ∑ i ∈ Finset.range (Pr.length + 2), r2.getD i 0 * u ^ i =
        (∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) * (q2r * u ^ 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_mul]
      have hz0 : r2.getD 0 0 = 0 := by simp [r2]
      have hz1 : r2.getD 1 0 = 0 := by simp [r2]
      rw [hz0, hz1, zero_mul, zero_mul, add_zero, add_zero]
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_range] at hi
      have hg : r2.getD (i + 1 + 1) 0 = Pr.getD i 0 * q2r := by
        dsimp only [r2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp only [List.length_cons, List.length_nil]
        rw [show i + 1 + 1 - (0 + 1 + 1) = i by omega, List.getElem?_map, List.getElem?_eq_getElem hi]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hg, show i + 1 + 1 = i + 2 by omega, pow_add]; ring
    rw [hS0, hS1, hS2]; ring

private lemma poly_eval_addPad {S : Int} :
    ∀ (A B : List DIv) (Ar Br : List ℝ)
      (hA : A.length = Ar.length) (hB : B.length = Br.length),
      (∀ i (hi : i < A.length), (A[i]).Mem S (Ar[i]'(hA ▸ hi))) →
      (∀ i (hi : i < B.length), (B[i]).Mem S (Br[i]'(hB ▸ hi))) →
      ∃ Cr : List ℝ, ∃ hC : (polyAddPad A B).length = Cr.length,
        (∀ i (hi : i < (polyAddPad A B).length), ((polyAddPad A B)[i]).Mem S (Cr[i]'(hC ▸ hi))) ∧
        (∀ u : ℝ, (∑ i ∈ Finset.range Cr.length, Cr.getD i 0 * u ^ i) =
          (∑ i ∈ Finset.range Ar.length, Ar.getD i 0 * u ^ i) +
          (∑ i ∈ Finset.range Br.length, Br.getD i 0 * u ^ i))
  | [], B, [], Br, _, hB, _, hBm =>
    ⟨Br, hB, fun i hi => hBm i hi, fun _ => by simp⟩
  | A, [], Ar, [], hA, _, hAm, _ =>
    ⟨Ar, by cases A <;> simp [polyAddPad, hA], fun i hi => by
      cases A with
      | nil => simp [polyAddPad] at hi
      | cons a as => exact hAm i hi, fun _ => by simp⟩
  | a :: as, b :: bs, ar :: ars, br :: brs, hA, hB, hAm, hBm => by
    simp only [List.length_cons, Nat.succ.injEq] at hA hB
    obtain ⟨Crs, hClen, hCm, hCsum⟩ := poly_eval_addPad as bs ars brs hA hB
      (fun i hi => hAm (i + 1) (by simpa using hi))
      (fun i hi => hBm (i + 1) (by simpa using hi))
    refine ⟨(ar + br) :: Crs, by simp [polyAddPad, hClen], ?_, fun u => ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [polyAddPad, List.getElem_cons_zero, fadd_eq]
        exact DIv.mem_add (hAm 0 (by simp)) (hBm 0 (by simp))
      | succ k =>
        simp only [polyAddPad, List.getElem_cons_succ]
        exact hCm k (by simpa [polyAddPad] using hi)
    · simp only [List.length_cons]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      have hshift : ∀ L : List ℝ, ∑ k ∈ Finset.range L.length, L.getD k 0 * u ^ (k + 1) =
          u * ∑ k ∈ Finset.range L.length, L.getD k 0 * u ^ k := fun L => by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
      rw [hshift Crs, hshift ars, hshift brs, hCsum u]; ring
  | [], _, _ :: _, _, hA, _, _, _ => by simp at hA
  | _ :: _, _, [], _, hA, _, _, _ => by simp at hA
  | _, [], _, _ :: _, _, hB, _, _ => by simp at hB
  | _, _ :: _, _, [], _, hB, _, _ => by simp at hB

lemma mem_siMaclaurinPolyU {S : Int} (hS : 0 < S) {Delta vMk : DIv} {v₀ : ℝ}
    (hDelta : Delta.Mem S (3 * Real.pi / 4)) (hvMk : vMk.Mem S v₀)
    {terms : ℕ} (ht : 1 ≤ terms) :
    ∃ Pr : List ℝ, ∃ hlenP : (siMaclaurinPolyU S Delta vMk terms).length = Pr.length,
      (∀ i (hi : i < (siMaclaurinPolyU S Delta vMk terms).length),
        ((siMaclaurinPolyU S Delta vMk terms)[i]).Mem S (Pr[i]'(hlenP ▸ hi))) ∧
      (∀ u : ℝ,
        |Si (v₀ - (3 * Real.pi / 4) * u) - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i| ≤
          |v₀ - (3 * Real.pi / 4) * u| ^ (2 * terms + 1) /
            (((2 * terms + 1).factorial : ℝ) * ((2 * terms + 1 : ℕ) : ℝ))) := by
  set q0 := fsq S vMk
  set q1 := fneg (fscale 2 (fmul S vMk Delta))
  set q2 := fsq S Delta
  have hq0 : q0.Mem S (v₀ * v₀) := by dsimp only [q0]; rw [fsq_eq]; exact DIv.mem_sq hS hvMk
  have hq1 : q1.Mem S (-(2 * (v₀ * (3 * Real.pi / 4)))) := by
    dsimp only [q1]; rw [fneg_eq, fscale_eq, fmul_eq]
    simpa using DIv.mem_neg (DIv.mem_scale 2 (DIv.mem_mul hS hvMk hDelta))
  have hq2 : q2.Mem S ((3 * Real.pi / 4) * (3 * Real.pi / 4)) := by
    dsimp only [q2]; rw [fsq_eq]; exact DIv.mem_sq hS hDelta
  have hloop : ∀ (rem j : ℕ) (tPoly acc : List DIv) (tPr aPr : List ℝ),
      1 ≤ j →
      ∀ (hlenT : tPoly.length = tPr.length) (hlenA : acc.length = aPr.length),
      (∀ i (hi : i < tPoly.length), (tPoly[i]).Mem S (tPr[i]'(hlenT ▸ hi))) →
      (∀ i (hi : i < acc.length), (acc[i]).Mem S (aPr[i]'(hlenA ▸ hi))) →
      (∀ u : ℝ, ∑ i ∈ Finset.range tPr.length, tPr.getD i 0 * u ^ i =
        (-1 : ℝ) ^ (j - 1) * (v₀ - (3 * Real.pi / 4) * u) ^ (2 * j - 1) / ((2 * j - 1).factorial : ℝ)) →
      (∀ u : ℝ, ∑ i ∈ Finset.range aPr.length, aPr.getD i 0 * u ^ i =
        ∑ k ∈ Finset.range j, (-1 : ℝ) ^ k * (v₀ - (3 * Real.pi / 4) * u) ^ (2 * k + 1) /
          (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ))) →
      ∃ Pr : List ℝ, ∃ hlenL : (siMaclaurinPolyLoop S q0 q1 q2 rem j tPoly acc).length = Pr.length,
        (∀ i (hi : i < (siMaclaurinPolyLoop S q0 q1 q2 rem j tPoly acc).length),
          ((siMaclaurinPolyLoop S q0 q1 q2 rem j tPoly acc)[i]).Mem S (Pr[i]'(hlenL ▸ hi))) ∧
        (∀ u : ℝ, ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i =
          ∑ k ∈ Finset.range (j + rem), (-1 : ℝ) ^ k * (v₀ - (3 * Real.pi / 4) * u) ^ (2 * k + 1) /
            (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ))) := by
    intro rem
    induction rem with
    | zero =>
      intro j _ acc _ aPr _ _ hlenA _ hAm _ hAsum
      exact ⟨aPr, hlenA, hAm, fun u => by simpa [siMaclaurinPolyLoop] using hAsum u⟩
    | succ rem ih =>
      intro j tPoly acc tPr aPr hj hlenT hlenA hTm hAm hTsum hAsum
      obtain ⟨Qr, hQlen, hQm, hQsum⟩ := poly_eval_quad hS hq0 hq1 hq2 tPoly tPr hlenT hTm
      set denom := (2 * j) * (2 * j + 1)
      have hden_pos : 0 < denom := by dsimp only [denom]; positivity
      let tPr' : List ℝ := Qr.map (fun x => -x / (denom : ℝ))
      set tPoly' := (polyMulQuad S q0 q1 q2 tPoly).map (fun c => fdivNat (fneg c) denom)
      have hTlen' : tPoly'.length = tPr'.length := by simp [tPoly', tPr', hQlen]
      have hTm' : ∀ i (hi : i < tPoly'.length), (tPoly'[i]).Mem S (tPr'[i]'(hTlen' ▸ hi)) := by
        intro i hi
        simp only [tPoly', tPr', List.getElem_map, fdivNat_eq, fneg_eq]
        exact DIv.mem_divNat hS (DIv.mem_neg (hQm i (by simpa [tPoly'] using hi))) hden_pos
      have hTsum' : ∀ u : ℝ, ∑ i ∈ Finset.range tPr'.length, tPr'.getD i 0 * u ^ i =
          (-1 : ℝ) ^ j * (v₀ - (3 * Real.pi / 4) * u) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
        intro u
        have hlin : ∑ i ∈ Finset.range tPr'.length, tPr'.getD i 0 * u ^ i =
            -(∑ i ∈ Finset.range Qr.length, Qr.getD i 0 * u ^ i) / (denom : ℝ) := by
          simp only [tPr', List.length_map]
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i hi
          simp only [Finset.mem_range] at hi
          have hg : (Qr.map (fun x => -x / (denom : ℝ))).getD i 0 = -(Qr.getD i 0) / (denom : ℝ) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rw [hg]; ring
        rw [hlin, hQsum u, hTsum u]
        have hsq : v₀ * v₀ + -(2 * (v₀ * (3 * Real.pi / 4))) * u +
            ((3 * Real.pi / 4) * (3 * Real.pi / 4)) * u ^ 2 = (v₀ - (3 * Real.pi / 4) * u) ^ 2 := by ring
        rw [hsq]
        have hfac : ((2 * j + 1).factorial : ℝ) = (denom : ℝ) * ((2 * j - 1).factorial : ℝ) := by
          have h1 : 2 * j = (2 * j - 1) + 1 := by omega
          dsimp only [denom]; rw [Nat.factorial_succ, h1, Nat.factorial_succ, ← h1]; push_cast; ring
        have hp : (v₀ - (3 * Real.pi / 4) * u) ^ (2 * j + 1) =
            (v₀ - (3 * Real.pi / 4) * u) ^ (2 * j - 1) * (v₀ - (3 * Real.pi / 4) * u) ^ 2 := by
          rw [← pow_add, show 2 * j - 1 + 2 = 2 * j + 1 by omega]
        have hsig : -((-1 : ℝ) ^ (j - 1)) = (-1 : ℝ) ^ j := by
          have : j = (j - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]; ring
        have hf1 : ((2 * j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hdenR : (denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
        rw [hfac, hp, ← hsig]; field_simp
      let dPr : List ℝ := tPr'.map (fun x => x / ((2 * j + 1 : ℕ) : ℝ))
      set dPoly := tPoly'.map (fun c => fdivNat c (2 * j + 1))
      have hdLen : dPoly.length = dPr.length := by simp [dPoly, dPr, hTlen']
      have hdM : ∀ i (hi : i < dPoly.length), (dPoly[i]).Mem S (dPr[i]'(hdLen ▸ hi)) := by
        intro i hi
        simp only [dPoly, dPr, List.getElem_map, fdivNat_eq]
        exact DIv.mem_divNat hS (hTm' i (by simpa [dPoly] using hi)) (Nat.succ_pos _)
      have hdSum : ∀ u : ℝ, ∑ i ∈ Finset.range dPr.length, dPr.getD i 0 * u ^ i =
          (-1 : ℝ) ^ j * (v₀ - (3 * Real.pi / 4) * u) ^ (2 * j + 1) /
            (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ)) := by
        intro u
        have hlin : ∑ i ∈ Finset.range dPr.length, dPr.getD i 0 * u ^ i =
            (∑ i ∈ Finset.range tPr'.length, tPr'.getD i 0 * u ^ i) / ((2 * j + 1 : ℕ) : ℝ) := by
          simp only [dPr, List.length_map, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i hi
          simp only [Finset.mem_range] at hi
          have hg : (tPr'.map (fun x => x / ((2 * j + 1 : ℕ) : ℝ))).getD i 0 =
              tPr'.getD i 0 / ((2 * j + 1 : ℕ) : ℝ) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rw [hg]; ring
        rw [hlin, hTsum' u, div_div, mul_comm ((2 * j + 1).factorial : ℝ)]
      obtain ⟨aPr', hAlen', hAm', hAsum'⟩ := poly_eval_addPad acc dPoly aPr dPr hlenA hdLen hAm hdM
      have hAsum_next : ∀ u : ℝ, ∑ i ∈ Finset.range aPr'.length, aPr'.getD i 0 * u ^ i =
          ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * (v₀ - (3 * Real.pi / 4) * u) ^ (2 * k + 1) /
            (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
        intro u; rw [hAsum' u, hAsum u, hdSum u, Finset.sum_range_succ]
      obtain ⟨Pr, hPlen, hPm, hPsum⟩ := ih (j + 1) tPoly' (polyAddPad acc dPoly) tPr' aPr'
        (by omega) hTlen' hAlen' hTm' hAm'
        (fun u => by simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hTsum' u)
        hAsum_next
      exact ⟨Pr, hPlen, hPm, fun u => by simpa [show j + 1 + rem = j + (rem + 1) by omega] using hPsum u⟩
  have hinit_m : ∀ i (hi : i < ([vMk, fneg Delta] : List DIv).length),
      (([vMk, fneg Delta] : List DIv)[i]).Mem S (([v₀, -(3 * Real.pi / 4)] : List ℝ)[i]'(by simpa using hi)) := by
    intro i hi
    have hlt : i < 2 := by simpa using hi
    interval_cases i
    · exact hvMk
    · simpa [fneg_eq] using DIv.mem_neg hDelta
  have hinit_s : ∀ u : ℝ,
      ∑ i ∈ Finset.range ([v₀, -(3 * Real.pi / 4)] : List ℝ).length,
        ([v₀, -(3 * Real.pi / 4)] : List ℝ).getD i 0 * u ^ i = v₀ - (3 * Real.pi / 4) * u := by
    intro u; simp [Finset.sum_range_succ]; ring
  obtain ⟨Pr, hlen, hPm, hPsum⟩ := hloop (terms - 1) 1 [vMk, fneg Delta] [vMk, fneg Delta]
    [v₀, -(3 * Real.pi / 4)] [v₀, -(3 * Real.pi / 4)] (le_refl 1) rfl rfl hinit_m hinit_m
    (fun u => by simpa using hinit_s u) (fun u => by simpa [Finset.sum_range_one] using hinit_s u)
  rw [show 1 + (terms - 1) = terms by omega] at hPsum
  refine ⟨Pr, hlen, hPm, fun u => ?_⟩
  rw [hPsum u]
  exact abs_Si_sub_maclaurin_le terms (v₀ - (3 * Real.pi / 4) * u)

end ErdosC97a
