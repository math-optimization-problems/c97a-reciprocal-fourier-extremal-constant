module

public import C97a.DyadicFFT


@[expose] public section

open Real Finset

namespace ErdosC97a


@[inline] def forceInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

@[inline] def ile (a b : Int) : Bool :=
  match Int.sub b a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

@[inline] def iabs (x : Int) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (Nat.succ n)

lemma forceInt_eq {α : Type} (x : Int) (k : Int → α) : forceInt x k = k x := by
  cases x <;> rfl

lemma ile_eq_true_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  unfold ile
  have hdef : Int.sub b a = b - a := rfl
  rw [hdef]
  cases h : b - a with
  | ofNat n =>
    simp only [true_iff]
    have hnn : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    have hneg : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    omega

lemma iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact Int.natCast_nonneg (Nat.succ n)

lemma iabs_cast_real (x : Int) : (iabs x : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n =>
    simp [iabs]
  | negSucc n =>
    change ((Int.ofNat (Nat.succ n) : Int) : ℝ) = |((Int.negSucc n : Int) : ℝ)|
    rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rfl

@[inline] def chunkGetInt (arr : Array (Array Int)) (i : ℕ) : Int :=
  (arr.getD (i / 64) #[]).getD (i % 64) 0

@[inline] def chunkGetNat (arr : Array (Array ℕ)) (i : ℕ) : ℕ :=
  (arr.getD (i / 64) #[]).getD (i % 64) 0


structure CBall where
  re : Int
  im : Int
  rad : Int
  deriving Repr, DecidableEq

@[inline] def chunkGetCB (arr : Array (Array CBall)) (i : ℕ) : CBall :=
  (arr.getD (i / 64) #[]).getD (i % 64) ⟨0, 0, 0⟩

def CBall.Mem (S : Int) (x y : ℝ) (z : CBall) : Prop :=
  |x - (z.re : ℝ) / (S : ℝ)| ≤ (z.rad : ℝ) / (S : ℝ) ∧
  |y - (z.im : ℝ) / (S : ℝ)| ≤ (z.rad : ℝ) / (S : ℝ)

@[inline] def cbAdd (a b : CBall) : CBall :=
  forceInt (Int.add a.re b.re) fun re =>
  forceInt (Int.add a.im b.im) fun im =>
  forceInt (Int.add a.rad b.rad) fun rad => ⟨re, im, rad⟩

@[inline] def cbSub (a b : CBall) : CBall :=
  forceInt (Int.sub a.re b.re) fun re =>
  forceInt (Int.sub a.im b.im) fun im =>
  forceInt (Int.add a.rad b.rad) fun rad => ⟨re, im, rad⟩

@[inline] def cbMulUnit (S : Int) (z tw : CBall) : CBall :=
  forceInt (Int.ediv (Int.sub (Int.mul z.re tw.re) (Int.mul z.im tw.im)) S) fun re =>
  forceInt (Int.ediv (Int.add (Int.mul z.re tw.im) (Int.mul z.im tw.re)) S) fun im =>
  forceInt (Int.add (Int.add (Int.mul 2 z.rad)
    (Int.ediv (Int.mul (Int.add (iabs z.re) (iabs z.im)) tw.rad) S)) 2) fun rad =>
    ⟨re, im, rad⟩

lemma mem_cbAdd {S : Int} {x₁ y₁ x₂ y₂ : ℝ} {a b : CBall}
    (h1 : a.Mem S x₁ y₁) (h2 : b.Mem S x₂ y₂) :
    (cbAdd a b).Mem S (x₁ + x₂) (y₁ + y₂) := by
  unfold CBall.Mem cbAdd at *
  simp only [forceInt_eq]
  have hre : (Int.add a.re b.re : Int) = a.re + b.re := rfl
  have him : (Int.add a.im b.im : Int) = a.im + b.im := rfl
  have hrad : (Int.add a.rad b.rad : Int) = a.rad + b.rad := rfl
  rw [hre, him, hrad]; push_cast
  constructor
  · have hEq : x₁ + x₂ - ((a.re : ℝ) + (b.re : ℝ)) / (S : ℝ) =
        (x₁ - (a.re : ℝ) / (S : ℝ)) + (x₂ - (b.re : ℝ) / (S : ℝ)) := by ring
    rw [hEq, add_div]
    exact (abs_add_le _ _).trans (add_le_add h1.1 h2.1)
  · have hEq : y₁ + y₂ - ((a.im : ℝ) + (b.im : ℝ)) / (S : ℝ) =
        (y₁ - (a.im : ℝ) / (S : ℝ)) + (y₂ - (b.im : ℝ) / (S : ℝ)) := by ring
    rw [hEq, add_div]
    exact (abs_add_le _ _).trans (add_le_add h1.2 h2.2)

lemma mem_cbSub {S : Int} {x₁ y₁ x₂ y₂ : ℝ} {a b : CBall}
    (h1 : a.Mem S x₁ y₁) (h2 : b.Mem S x₂ y₂) :
    (cbSub a b).Mem S (x₁ - x₂) (y₁ - y₂) := by
  unfold CBall.Mem cbSub at *
  simp only [forceInt_eq]
  have hre : (Int.sub a.re b.re : Int) = a.re - b.re := rfl
  have him : (Int.sub a.im b.im : Int) = a.im - b.im := rfl
  have hrad : (Int.add a.rad b.rad : Int) = a.rad + b.rad := rfl
  rw [hre, him, hrad]; push_cast
  constructor
  · have hEq : x₁ - x₂ - ((a.re : ℝ) - (b.re : ℝ)) / (S : ℝ) =
        (x₁ - (a.re : ℝ) / (S : ℝ)) - (x₂ - (b.re : ℝ) / (S : ℝ)) := by ring
    rw [hEq, add_div]
    exact (abs_sub _ _).trans (add_le_add h1.1 h2.1)
  · have hEq : y₁ - y₂ - ((a.im : ℝ) - (b.im : ℝ)) / (S : ℝ) =
        (y₁ - (a.im : ℝ) / (S : ℝ)) - (y₂ - (b.im : ℝ) / (S : ℝ)) := by ring
    rw [hEq, add_div]
    exact (abs_sub _ _).trans (add_le_add h1.2 h2.2)

private lemma abs_ediv_err {S : Int} (hS : 0 < S) (n : Int) :
    |(n : ℝ) / ((S : ℝ) * (S : ℝ)) - ((Int.ediv n S : Int) : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hm := Int.mul_ediv_add_emod n S
  have hnn := Int.emod_nonneg n (ne_of_gt hS)
  have hlt := Int.emod_lt_of_pos n hS
  have hdef : Int.ediv n S = n / S := rfl
  rw [hdef]
  have hEq : (n : ℝ) / ((S : ℝ) * (S : ℝ)) - ((n / S : Int) : ℝ) / (S : ℝ) =
      ((n % S : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    have hmR : (S : ℝ) * ((n / S : Int) : ℝ) + ((n % S : Int) : ℝ) = (n : ℝ) := by exact_mod_cast hm
    field_simp [hSR.ne']; linarith
  rw [hEq, abs_of_nonneg (div_nonneg (by exact_mod_cast hnn) (mul_nonneg hSR.le hSR.le))]
  rw [div_le_div_iff₀ (mul_pos hSR hSR) hSR]
  have hltR : ((n % S : Int) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlt.le
  nlinarith

private lemma div_sq_le_ediv_add_one {S : Int} (hS : 0 < S) (n : Int) :
    (n : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (((Int.ediv n S + 1 : Int) : ℝ)) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hm := Int.mul_ediv_add_emod n S
  have hlt := Int.emod_lt_of_pos n hS
  have hdef : Int.ediv n S = n / S := rfl
  rw [hdef]
  have hle : n ≤ (n / S + 1) * S := by nlinarith
  have hleR : (n : ℝ) ≤ ((n / S + 1 : Int) : ℝ) * (S : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ (mul_pos hSR hSR) hSR]
  nlinarith

lemma mem_cbMulUnit {S : Int} (hS : 0 < S) {x y c s : ℝ} {z tw : CBall}
    (hz : z.Mem S x y) (htw : tw.Mem S c s) (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    (cbMulUnit S z tw).Mem S (x * c - y * s) (x * s + y * c) := by
  unfold CBall.Mem cbMulUnit at *
  simp only [forceInt_eq]
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos hSR hSR
  have hrad_z : (0 : ℝ) ≤ (z.rad : ℝ) / (S : ℝ) := le_trans (abs_nonneg _) hz.1
  have hrad_tw : (0 : ℝ) ≤ (tw.rad : ℝ) / (S : ℝ) := le_trans (abs_nonneg _) htw.1
  set N : Int := Int.mul (Int.add (iabs z.re) (iabs z.im)) tw.rad
  have hN_cast : (N : ℝ) = (|(z.re : ℝ)| + |(z.im : ℝ)|) * (tw.rad : ℝ) := by
    change ((Int.add (iabs z.re) (iabs z.im) * tw.rad : Int) : ℝ) = _
    have hadd : (Int.add (iabs z.re) (iabs z.im) : Int) = iabs z.re + iabs z.im := rfl
    rw [hadd]; push_cast; rw [iabs_cast_real, iabs_cast_real]
  have hN_bound : (|(z.re : ℝ)| + |(z.im : ℝ)|) * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) ≤
      (((Int.ediv N S + 1 : Int) : ℝ)) / (S : ℝ) := by
    rw [← hN_cast]; exact div_sq_le_ediv_add_one hS N
  have hrad_eq : ((Int.add (Int.add (Int.mul 2 z.rad) (Int.ediv N S)) 2 : Int) : ℝ) / (S : ℝ) =
      2 * ((z.rad : ℝ) / (S : ℝ)) + (((Int.ediv N S + 1 : Int) : ℝ)) / (S : ℝ) + 1 / (S : ℝ) := by
    have h1 : Int.add (Int.add (Int.mul 2 z.rad) (Int.ediv N S)) 2 =
        2 * z.rad + (Int.ediv N S + 1) + 1 := by
      change 2 * z.rad + Int.ediv N S + 2 = 2 * z.rad + (Int.ediv N S + 1) + 1; omega
    rw [h1]; push_cast; ring
  rw [hrad_eq]
  constructor
  · set P : Int := Int.sub (Int.mul z.re tw.re) (Int.mul z.im tw.im)
    have hP_cast : (P : ℝ) = (z.re : ℝ) * (tw.re : ℝ) - (z.im : ℝ) * (tw.im : ℝ) := by
      change (((z.re * tw.re - z.im * tw.im : Int)) : ℝ) = _; push_cast; rfl
    have hsplit : x * c - y * s - ((Int.ediv P S : Int) : ℝ) / (S : ℝ) =
        ((x - (z.re : ℝ) / (S : ℝ)) * c + ((z.re : ℝ) / (S : ℝ)) * (c - (tw.re : ℝ) / (S : ℝ)) -
         (y - (z.im : ℝ) / (S : ℝ)) * s - ((z.im : ℝ) / (S : ℝ)) * (s - (tw.im : ℝ) / (S : ℝ))) +
        ((P : ℝ) / ((S : ℝ) * (S : ℝ)) - ((Int.ediv P S : Int) : ℝ) / (S : ℝ)) := by
      rw [hP_cast]; field_simp [hSR.ne']; ring
    rw [hsplit]
    have hA : |(x - (z.re : ℝ) / (S : ℝ)) * c| ≤ (z.rad : ℝ) / (S : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul hz.1 hc (abs_nonneg _) hrad_z).trans_eq (mul_one _)
    have hB : |((z.re : ℝ) / (S : ℝ)) * (c - (tw.re : ℝ) / (S : ℝ))| ≤
        |(z.re : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos hSR]
      calc |(z.re : ℝ)| / (S : ℝ) * |c - (tw.re : ℝ) / (S : ℝ)|
          ≤ |(z.re : ℝ)| / (S : ℝ) * ((tw.rad : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left htw.1 (div_nonneg (abs_nonneg _) hSR.le)
        _ = |(z.re : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
    have hC : |(y - (z.im : ℝ) / (S : ℝ)) * s| ≤ (z.rad : ℝ) / (S : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul hz.2 hs (abs_nonneg _) hrad_z).trans_eq (mul_one _)
    have hD : |((z.im : ℝ) / (S : ℝ)) * (s - (tw.im : ℝ) / (S : ℝ))| ≤
        |(z.im : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos hSR]
      calc |(z.im : ℝ)| / (S : ℝ) * |s - (tw.im : ℝ) / (S : ℝ)|
          ≤ |(z.im : ℝ)| / (S : ℝ) * ((tw.rad : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left htw.2 (div_nonneg (abs_nonneg _) hSR.le)
        _ = |(z.im : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
    have hE := abs_ediv_err hS P
    have htri : ∀ a b c d e : ℝ, |a + b - c - d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a + b - c - d + e| ≤ |a + b - c - d| + |e| := abs_add_le _ _
        _ ≤ |a + b - c| + |d| + |e| := by linarith [abs_sub (a + b - c) d]
        _ ≤ |a + b| + |c| + |d| + |e| := by linarith [abs_sub (a + b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_add_le a b]
    have hsum : |(z.re : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) +
        |(z.im : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) =
        (|(z.re : ℝ)| + |(z.im : ℝ)|) * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
    linarith [htri ((x - (z.re : ℝ) / (S : ℝ)) * c)
      (((z.re : ℝ) / (S : ℝ)) * (c - (tw.re : ℝ) / (S : ℝ)))
      ((y - (z.im : ℝ) / (S : ℝ)) * s)
      (((z.im : ℝ) / (S : ℝ)) * (s - (tw.im : ℝ) / (S : ℝ)))
      ((P : ℝ) / ((S : ℝ) * (S : ℝ)) - ((Int.ediv P S : Int) : ℝ) / (S : ℝ))]
  · set Q : Int := Int.add (Int.mul z.re tw.im) (Int.mul z.im tw.re)
    have hQ_cast : (Q : ℝ) = (z.re : ℝ) * (tw.im : ℝ) + (z.im : ℝ) * (tw.re : ℝ) := by
      change (((z.re * tw.im + z.im * tw.re : Int)) : ℝ) = _; push_cast; rfl
    have hsplit : x * s + y * c - ((Int.ediv Q S : Int) : ℝ) / (S : ℝ) =
        ((x - (z.re : ℝ) / (S : ℝ)) * s + ((z.re : ℝ) / (S : ℝ)) * (s - (tw.im : ℝ) / (S : ℝ)) +
         (y - (z.im : ℝ) / (S : ℝ)) * c + ((z.im : ℝ) / (S : ℝ)) * (c - (tw.re : ℝ) / (S : ℝ))) +
        ((Q : ℝ) / ((S : ℝ) * (S : ℝ)) - ((Int.ediv Q S : Int) : ℝ) / (S : ℝ)) := by
      rw [hQ_cast]; field_simp [hSR.ne']; ring
    rw [hsplit]
    have hA : |(x - (z.re : ℝ) / (S : ℝ)) * s| ≤ (z.rad : ℝ) / (S : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul hz.1 hs (abs_nonneg _) hrad_z).trans_eq (mul_one _)
    have hB : |((z.re : ℝ) / (S : ℝ)) * (s - (tw.im : ℝ) / (S : ℝ))| ≤
        |(z.re : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos hSR]
      calc |(z.re : ℝ)| / (S : ℝ) * |s - (tw.im : ℝ) / (S : ℝ)|
          ≤ |(z.re : ℝ)| / (S : ℝ) * ((tw.rad : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left htw.2 (div_nonneg (abs_nonneg _) hSR.le)
        _ = |(z.re : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
    have hC : |(y - (z.im : ℝ) / (S : ℝ)) * c| ≤ (z.rad : ℝ) / (S : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul hz.2 hc (abs_nonneg _) hrad_z).trans_eq (mul_one _)
    have hD : |((z.im : ℝ) / (S : ℝ)) * (c - (tw.re : ℝ) / (S : ℝ))| ≤
        |(z.im : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos hSR]
      calc |(z.im : ℝ)| / (S : ℝ) * |c - (tw.re : ℝ) / (S : ℝ)|
          ≤ |(z.im : ℝ)| / (S : ℝ) * ((tw.rad : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left htw.1 (div_nonneg (abs_nonneg _) hSR.le)
        _ = |(z.im : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
    have hE := abs_ediv_err hS Q
    have htri : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a + b + c + d + e| ≤ |a + b + c + d| + |e| := abs_add_le _ _
        _ ≤ |a + b + c| + |d| + |e| := by linarith [abs_add_le (a + b + c) d]
        _ ≤ |a + b| + |c| + |d| + |e| := by linarith [abs_add_le (a + b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_add_le a b]
    have hsum : |(z.re : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) +
        |(z.im : ℝ)| * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) =
        (|(z.re : ℝ)| + |(z.im : ℝ)|) * (tw.rad : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
    linarith [htri ((x - (z.re : ℝ) / (S : ℝ)) * s)
      (((z.re : ℝ) / (S : ℝ)) * (s - (tw.im : ℝ) / (S : ℝ)))
      ((y - (z.im : ℝ) / (S : ℝ)) * c)
      (((z.im : ℝ) / (S : ℝ)) * (c - (tw.re : ℝ) / (S : ℝ)))
      ((Q : ℝ) / ((S : ℝ) * (S : ℝ)) - ((Int.ediv Q S : Int) : ℝ) / (S : ℝ))]

@[inline] def checkCBallContainsCIv (z : CBall) (w : CIv) : Bool :=
  ile (Int.sub z.re z.rad) w.1.lo && ile w.1.hi (Int.add z.re z.rad) &&
  ile (Int.sub z.im z.rad) w.2.lo && ile w.2.hi (Int.add z.im z.rad)

lemma mem_of_checkCBallContainsCIv {S : Int} (hS : 0 < S) {x y : ℝ} {z : CBall} {w : CIv}
    (hw : w.Mem S x y) (hchk : checkCBallContainsCIv z w = true) :
    z.Mem S x y := by
  unfold checkCBallContainsCIv at hchk
  simp only [Bool.and_eq_true, ile_eq_true_iff] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1' : ((z.re : ℝ) - (z.rad : ℝ)) / (S : ℝ) ≤ (w.1.lo : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h1) hSR.le
  have h2' : (w.1.hi : ℝ) / (S : ℝ) ≤ ((z.re : ℝ) + (z.rad : ℝ)) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) hSR.le
  have h3' : ((z.im : ℝ) - (z.rad : ℝ)) / (S : ℝ) ≤ (w.2.lo : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h3) hSR.le
  have h4' : (w.2.hi : ℝ) / (S : ℝ) ≤ ((z.im : ℝ) + (z.rad : ℝ)) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h4) hSR.le
  constructor
  · rw [abs_le, sub_div] at *; rw [add_div] at h2'
    constructor <;> linarith [hw.1.1, hw.1.2]
  · rw [abs_le, sub_div] at *; rw [add_div] at h4'
    constructor <;> linarith [hw.2.1, hw.2.2]


def CBallStack : ℕ → Type
  | 0 => PUnit
  | n + 1 => DyadicVec CBall n × CBallStack n

def mkCBallStack (eArr : Array CBall) (N0 : ℕ) : (n : ℕ) → CBallStack n
  | 0 => PUnit.unit
  | n + 1 =>
    let stride := N0 / (2 ^ (n + 1))
    (DyadicVec.ofFnMSB n (fun m => eArr.getD (m * stride) ⟨0, 0, 0⟩), mkCBallStack eArr N0 n)

def butterflyCBall (S : Int) :
    (n : ℕ) → DyadicVec CBall n → DyadicVec CBall n → DyadicVec CBall n → DyadicVec CBall n × DyadicVec CBall n
  | 0, e, o, w =>
    match e, cbMulUnit S o w with
    | ⟨ere, eim, erad⟩, ⟨tre, tim, trad⟩ =>
      (cbAdd ⟨ere, eim, erad⟩ ⟨tre, tim, trad⟩,
       cbSub ⟨ere, eim, erad⟩ ⟨tre, tim, trad⟩)
  | n + 1, (el, er), (ol, or_), (wl, wr) =>
    match butterflyCBall S n el ol wl, butterflyCBall S n er or_ wr with
    | (lol, hil), (lor, hir) => ((lol, lor), (hil, hir))

lemma getMSB_butterflyCBall (S : Int) :
    ∀ (n : ℕ) (E O W : DyadicVec CBall n) (m : ℕ),
      DyadicVec.getMSB n (butterflyCBall S n E O W).1 m =
        cbAdd (DyadicVec.getMSB n E m) (cbMulUnit S (DyadicVec.getMSB n O m) (DyadicVec.getMSB n W m)) ∧
      DyadicVec.getMSB n (butterflyCBall S n E O W).2 m =
        cbSub (DyadicVec.getMSB n E m) (cbMulUnit S (DyadicVec.getMSB n O m) (DyadicVec.getMSB n W m))
  | 0, e, o, w, _ => by
    unfold butterflyCBall DyadicVec.getMSB
    cases e; cases cbMulUnit S o w; exact ⟨rfl, rfl⟩
  | n + 1, (el, er), (ol, or_), (wl, wr), m => by
    simp only [butterflyCBall, DyadicVec.getMSB]
    split_ifs with hlt
    · exact getMSB_butterflyCBall S n el ol wl m
    · exact getMSB_butterflyCBall S n er or_ wr (m - 2 ^ n)

def fftCBall (S : Int) : (n : ℕ) → DyadicVec CBall n → CBallStack n → DyadicVec CBall n
  | 0, z, _ => z
  | n + 1, (even, odd), (tw, prev) =>
    match butterflyCBall S n (fftCBall S n even prev) (fftCBall S n odd prev) tw with
    | (lo, hi) => (lo, hi)

theorem mem_fftCBall {S : Int} (hS : 0 < S) {eArr : Array CBall} {N0 : ℕ}
    (heArr : ∀ j < N0, (eArr.getD j ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * (j : ℝ) / (N0 : ℝ)))
      (Real.sin (2 * Real.pi * (j : ℝ) / (N0 : ℝ)))) :
    ∀ (n : ℕ), 2 ^ n ∣ N0 → (0 < N0) →
      ∀ (inp : DyadicVec CBall n) (re im : ℕ → ℝ),
      (∀ k < 2 ^ n, (DyadicVec.getLSB n inp k).Mem S (re k) (im k)) →
      ∀ m < 2 ^ n,
        (DyadicVec.getMSB n (fftCBall S n inp (mkCBallStack eArr N0 n)) m).Mem S
          (∑ k ∈ Finset.range (2 ^ n),
            (re k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
             im k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))
          (∑ k ∈ Finset.range (2 ^ n),
            (re k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
             im k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))
  | 0, _, _, z, re, im, hinp, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [fftCBall, mkCBallStack, DyadicVec.getMSB, DyadicVec.getLSB] using hinp 0 (by omega)
  | n + 1, hdvd, hN0, (even, odd), re, im, hinp, m, hm => by
    have hdvd_n : 2 ^ n ∣ N0 := dvd_trans ⟨2, by rw [pow_succ]⟩ hdvd
    have hE_inp : ∀ k < 2 ^ n, (DyadicVec.getLSB n even k).Mem S (re (2 * k)) (im (2 * k)) := by
      intro k hk
      have h := hinp (2 * k) (by omega)
      simpa [DyadicVec.getLSB, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)] using h
    have hO_inp : ∀ k < 2 ^ n, (DyadicVec.getLSB n odd k).Mem S (re (2 * k + 1)) (im (2 * k + 1)) := by
      intro k hk
      have h := hinp (2 * k + 1) (by omega)
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simpa [DyadicVec.getLSB, hmod, hdiv] using h
    have htw_mem : ∀ idx < 2 ^ n,
        (eArr.getD (idx * (N0 / 2 ^ (n + 1))) ⟨0, 0, 0⟩).Mem S
          (Real.cos (2 * Real.pi * (idx : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)))
          (Real.sin (2 * Real.pi * (idx : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
      intro idx hidx
      obtain ⟨q, hq⟩ := hdvd
      have hstr : N0 / 2 ^ (n + 1) = q := by
        rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
      have hjlt : idx * (N0 / 2 ^ (n + 1)) < N0 := by
        rw [hstr, hq]
        have h1 : idx < 2 ^ (n + 1) := by have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n); omega
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hq; omega
          · exact hqp
        exact Nat.mul_lt_mul_of_pos_right h1 hqpos
      have h := heArr (idx * (N0 / 2 ^ (n + 1))) hjlt
      have hang : 2 * Real.pi * ((idx * (N0 / 2 ^ (n + 1)) : ℕ) : ℝ) / (N0 : ℝ) =
          2 * Real.pi * (idx : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
        rw [hstr, hq]
        have hqne : (q : ℝ) ≠ 0 := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hq; omega
          · exact_mod_cast hqp.ne'
        have h2ne : ((2 ^ (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rwa [hang] at h
    have hsplit : ∀ (f : ℕ → ℝ),
        ∑ j ∈ Finset.range (2 ^ (n + 1)), f j =
          (∑ k ∈ Finset.range (2 ^ n), f (2 * k)) + (∑ k ∈ Finset.range (2 ^ n), f (2 * k + 1)) := by
      intro f
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      rw [h2]
      clear hinp hE_inp hO_inp hm htw_mem
      induction (2 ^ n) with
      | zero => simp
      | succ p ih =>
        rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    simp only [fftCBall, mkCBallStack, DyadicVec.getMSB]
    have hN2 : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by push_cast [pow_succ']; ring
    have h2n_ne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    split_ifs with hlt
    · rw [(getMSB_butterflyCBall S n _ _ _ m).1, DyadicVec.getMSB_ofFnMSB n _ m hlt]
      have hE := mem_fftCBall hS heArr n hdvd_n hN0 even (fun k => re (2 * k)) (fun k => im (2 * k)) hE_inp m hlt
      have hO := mem_fftCBall hS heArr n hdvd_n hN0 odd (fun k => re (2 * k + 1)) (fun k => im (2 * k + 1)) hO_inp m hlt
      have hW := htw_mem m hlt
      have hcomb := mem_cbAdd hE (mem_cbMulUnit hS hO hW (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
      have hre_eq :
          (∑ k ∈ Finset.range (2 ^ n),
            (re (2 * k) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
             im (2 * k) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) +
          ((∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.cos (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) -
           (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.sin (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) -
             im k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro k _
          have ha : 2 * Real.pi * (m : ℝ) * ((2 * k : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) =
              2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
            rw [hN2]; push_cast; field_simp
          rw [ha]
        · apply Finset.sum_congr rfl; intro k _
          have ha : 2 * Real.pi * (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) =
              2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) +
              2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
            rw [hN2]; push_cast; field_simp; ring
          rw [ha, Real.cos_add, Real.sin_add]; ring
      have him_eq :
          (∑ k ∈ Finset.range (2 ^ n),
            (re (2 * k) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
             im (2 * k) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) +
          ((∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.sin (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) +
           (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.cos (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) +
             im k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro k _
          have ha : 2 * Real.pi * (m : ℝ) * ((2 * k : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) =
              2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
            rw [hN2]; push_cast; field_simp
          rw [ha]
        · apply Finset.sum_congr rfl; intro k _
          have ha : 2 * Real.pi * (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) =
              2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) +
              2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
            rw [hN2]; push_cast; field_simp; ring
          rw [ha, Real.cos_add, Real.sin_add]; ring
      exact ⟨hre_eq ▸ hcomb.1, him_eq ▸ hcomb.2⟩
    · have hm' : m - 2 ^ n < 2 ^ n := by omega
      have hmeq : (m : ℝ) = ((m - 2 ^ n : ℕ) : ℝ) + ((2 ^ n : ℕ) : ℝ) := by
        have : m = (m - 2 ^ n) + 2 ^ n := by omega
        exact_mod_cast this
      rw [(getMSB_butterflyCBall S n _ _ _ (m - 2 ^ n)).2, DyadicVec.getMSB_ofFnMSB n _ (m - 2 ^ n) hm']
      have hE := mem_fftCBall hS heArr n hdvd_n hN0 even (fun k => re (2 * k)) (fun k => im (2 * k)) hE_inp (m - 2 ^ n) hm'
      have hO := mem_fftCBall hS heArr n hdvd_n hN0 odd (fun k => re (2 * k + 1)) (fun k => im (2 * k + 1)) hO_inp (m - 2 ^ n) hm'
      have hW := htw_mem (m - 2 ^ n) hm'
      have hcomb := mem_cbSub hE (mem_cbMulUnit hS hO hW (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
      have hev_trig : ∀ k : ℕ,
          Real.cos (2 * Real.pi * (m : ℝ) * ((2 * k : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) =
            Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧
          Real.sin (2 * Real.pi * (m : ℝ) * ((2 * k : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) =
            Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
        intro k
        have ha : 2 * Real.pi * (m : ℝ) * ((2 * k : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) =
            2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ) + (k : ℝ) * (2 * Real.pi) := by
          rw [hmeq, hN2]; push_cast; field_simp
        rw [ha]
        exact ⟨Real.cos_add_nat_mul_two_pi _ k, Real.sin_add_nat_mul_two_pi _ k⟩
      have hodd_trig : ∀ k : ℕ,
          Real.cos (2 * Real.pi * (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) =
            -Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) +
              2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧
          Real.sin (2 * Real.pi * (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) =
            -Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) +
              2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
        intro k
        have ha : 2 * Real.pi * (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) =
            (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) +
              2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ) + Real.pi) +
              (k : ℝ) * (2 * Real.pi) := by
          rw [hmeq, hN2]; push_cast; field_simp; ring
        rw [ha, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
        exact ⟨rfl, rfl⟩
      have hre_eq :
          (∑ k ∈ Finset.range (2 ^ n),
            (re (2 * k) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
             im (2 * k) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) -
          ((∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) -
           (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) -
             im k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro k _; rw [(hev_trig k).1, (hev_trig k).2]
        · apply Finset.sum_congr rfl; intro k _
          rw [(hodd_trig k).1, (hodd_trig k).2, Real.cos_add, Real.sin_add]; ring
      have him_eq :
          (∑ k ∈ Finset.range (2 ^ n),
            (re (2 * k) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
             im (2 * k) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) -
          ((∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) +
           (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) *
            Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) +
             im k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro k _; rw [(hev_trig k).1, (hev_trig k).2]
        · apply Finset.sum_congr rfl; intro k _
          rw [(hodd_trig k).1, (hodd_trig k).2, Real.cos_add, Real.sin_add]; ring
      exact ⟨hre_eq ▸ hcomb.1, him_eq ▸ hcomb.2⟩

def powVecAux (S : Int) (acc : CBall) : List CBall → (d : ℕ) → DyadicVec CBall d
  | _, 0 => acc
  | [], d + 1 => (powVecAux S acc [] d, powVecAux S acc [] d)
  | p :: ps, d + 1 =>
    match acc with
    | ⟨re, im, rad⟩ =>
      (powVecAux S ⟨re, im, rad⟩ ps d,
       powVecAux S (cbMulUnit S ⟨re, im, rad⟩ p) ps d)

lemma mem_powVecAux {S : Int} (hS : 0 < S) :
    ∀ (d : ℕ) (ps : List CBall) (acc : CBall) (θ α : ℝ) (hlen : ps.length = d),
      acc.Mem S (Real.cos θ) (Real.sin θ) →
      (∀ j (hj : j < d), (ps[j]'(hlen ▸ hj)).Mem S
        (Real.cos ((2 ^ j : ℕ) * α)) (Real.sin ((2 ^ j : ℕ) * α))) →
      ∀ r < 2 ^ d,
        (DyadicVec.getLSB d (powVecAux S acc ps d) r).Mem S
          (Real.cos (θ + (r : ℝ) * α)) (Real.sin (θ + (r : ℝ) * α))
  | 0, [], acc, θ, α, _, hacc, _, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [powVecAux, DyadicVec.getLSB] using hacc
  | d + 1, p :: ps, acc, θ, α, hlen, hacc, hps, r, hr => by
    have hps_len : ps.length = d := by simpa using hlen
    have hp0 : p.Mem S (Real.cos α) (Real.sin α) := by
      have h := hps 0 (Nat.zero_lt_succ d)
      simpa using h
    have hps_tail : ∀ j (hj : j < d), (ps[j]'(hps_len ▸ hj)).Mem S
        (Real.cos ((2 ^ j : ℕ) * (2 * α))) (Real.sin ((2 ^ j : ℕ) * (2 * α))) := by
      intro j hj
      have h := hps (j + 1) (Nat.succ_lt_succ hj)
      have ha : ((2 ^ (j + 1) : ℕ) : ℝ) * α = ((2 ^ j : ℕ) : ℝ) * (2 * α) := by
        rw [pow_succ]; push_cast; ring
      exact ha ▸ h
    have hstep : (cbMulUnit S acc p).Mem S (Real.cos (θ + α)) (Real.sin (θ + α)) := by
      have h := mem_cbMulUnit hS hacc hp0 (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
      rwa [← Real.cos_add, show Real.cos θ * Real.sin α + Real.sin θ * Real.cos α = Real.sin (θ + α) by
        rw [Real.sin_add]; ring] at h
    cases acc with
    | mk re im rad =>
      simp only [powVecAux, DyadicVec.getLSB]
      split_ifs with hmod
      · have hih := mem_powVecAux hS d ps ⟨re, im, rad⟩ θ (2 * α) hps_len hacc hps_tail (r / 2) (by omega)
        have ha : θ + ((r / 2 : ℕ) : ℝ) * (2 * α) = θ + (r : ℝ) * α := by
          have hr2 : 2 * (r / 2) = r := by omega
          have hr2R : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hr2
          calc θ + ((r / 2 : ℕ) : ℝ) * (2 * α) = θ + (2 * ((r / 2 : ℕ) : ℝ)) * α := by ring
            _ = θ + (r : ℝ) * α := by rw [hr2R]
        rwa [ha] at hih
      · have hih := mem_powVecAux hS d ps (cbMulUnit S ⟨re, im, rad⟩ p) (θ + α) (2 * α)
          hps_len hstep hps_tail (r / 2) (by omega)
        have ha : (θ + α) + ((r / 2 : ℕ) : ℝ) * (2 * α) = θ + (r : ℝ) * α := by
          have hr2 : 2 * (r / 2) + 1 = r := by omega
          have hr2R : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr2
          calc (θ + α) + ((r / 2 : ℕ) : ℝ) * (2 * α) = θ + (2 * ((r / 2 : ℕ) : ℝ) + 1) * α := by ring
            _ = θ + (r : ℝ) * α := by rw [hr2R]
        rwa [ha] at hih

def zip2CBall (g : CBall → CBall → CBall) :
    (n : ℕ) → DyadicVec CBall n → DyadicVec CBall n → DyadicVec CBall n
  | 0, a, b => g a b
  | n + 1, (l1, r1), (l2, r2) => (zip2CBall g n l1 l2, zip2CBall g n r1 r2)

lemma getLSB_zip2CBall (g : CBall → CBall → CBall) :
    ∀ (n : ℕ) (t1 t2 : DyadicVec CBall n) (k : ℕ),
      DyadicVec.getLSB n (zip2CBall g n t1 t2) k = g (DyadicVec.getLSB n t1 k) (DyadicVec.getLSB n t2 k)
  | 0, _, _, _ => rfl
  | n + 1, (l1, r1), (l2, r2), k => by
    simp only [zip2CBall, DyadicVec.getLSB]
    split_ifs <;> exact getLSB_zip2CBall g n _ _ _


def sumQLeaf (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (s n pow2048n r lo : ℕ) : Int × Int × Int :=
  let k := 64 * lo + r
  let kap := chunkGetInt kapLoArr (k - 64)
  let wMid := Int.ediv (Int.mul kap (Int.ofNat (Nat.pow k n))) (Int.ofNat pow2048n)
  let tw := e64Arr.getD (((2 * s + 1) * lo) % 64) ⟨0, 0, 0⟩
  forceInt (Int.mul wMid tw.re) fun re =>
  forceInt (Int.mul wMid tw.im) fun im =>
  forceInt (Int.add (Int.mul 2 S) (Int.mul (iabs wMid) tw.rad)) fun err =>
    (re, im, err)

def sumQAux (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (s n pow2048n r lo hi : ℕ) : ℕ → Int × Int × Int
  | 0 => if lo < hi then sumQLeaf S kapLoArr e64Arr s n pow2048n r lo else (0, 0, 0)
  | dep + 1 =>
    if hi ≤ lo then (0, 0, 0)
    else if lo + 1 = hi then sumQLeaf S kapLoArr e64Arr s n pow2048n r lo
    else
      let mid := (lo + hi) / 2
      match sumQAux S kapLoArr e64Arr s n pow2048n r lo mid dep,
            sumQAux S kapLoArr e64Arr s n pow2048n r mid hi dep with
      | (re1, im1, e1), (re2, im2, e2) =>
        forceInt (Int.add re1 re2) fun re =>
        forceInt (Int.add im1 im2) fun im =>
        forceInt (Int.add e1 e2) fun err => (re, im, err)

def evalR (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (s n pow2048n r : ℕ) : CBall :=
  match sumQAux S kapLoArr e64Arr s n pow2048n r 1 (if r = 0 then 25 else 24) 5 with
  | (reAcc, imAcc, errAcc) =>
    forceInt (Int.ediv reAcc S) fun re =>
    forceInt (Int.ediv imAcc S) fun im =>
    forceInt (Int.add (Int.ediv errAcc S) 2) fun rad => ⟨re, im, rad⟩

def evalStripe64 (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (p2Arr : Array (Array CBall)) (s n : ℕ) : DyadicVec CBall 6 :=
  let pow2048n := Nat.pow 2048 n
  let p0 := chunkGetCB p2Arr (6 * s)
  let p1 := chunkGetCB p2Arr (6 * s + 1)
  let p2 := chunkGetCB p2Arr (6 * s + 2)
  let p3 := chunkGetCB p2Arr (6 * s + 3)
  let p4 := chunkGetCB p2Arr (6 * s + 4)
  let p5 := chunkGetCB p2Arr (6 * s + 5)
  let e4096 := powVecAux S ⟨S, 0, 0⟩ [p0, p1, p2, p3, p4, p5] 6
  let qVec := DyadicVec.ofFnLSB 6 (fun r => evalR S kapLoArr e64Arr s n pow2048n r)
  let inp := zip2CBall (cbMulUnit S) 6 qVec e4096
  fftCBall S 6 inp (mkCBallStack e64Arr 64 6)

@[inline] def extractMod4 (n : ℕ) (z : CBall) : Int × Int :=
  match n % 4 with
  | 0 => (z.re, z.rad)
  | 1 => (Int.neg z.im, z.rad)
  | 2 => (Int.neg z.re, z.rad)
  | _ => (z.im, z.rad)

def checkStripeRangeAux (out : DyadicVec CBall 6) (n M_lo : ℕ) (mids : Array Int) (rad : Int)
    (lo hi : ℕ) : ℕ → Bool
  | 0 => false
  | dep + 1 =>
    if hi ≤ lo then true
    else if lo + 1 = hi then
      let z := DyadicVec.getMSB 6 out (M_lo + lo)
      let vr := extractMod4 n z
      let m := mids.getD lo 0
      ile (Int.sub m rad) (Int.sub vr.1 vr.2) && ile (Int.add vr.1 vr.2) (Int.add m rad)
    else
      let mid := (lo + hi) / 2
      checkStripeRangeAux out n M_lo mids rad lo mid dep &&
      checkStripeRangeAux out n M_lo mids rad mid hi dep

def checkStripeRange (out : DyadicVec CBall 6) (n M_lo : ℕ) (mids : Array Int) (rad : Int)
    (lo hi : ℕ) : Bool :=
  checkStripeRangeAux out n M_lo mids rad lo hi 7

def checkStripe (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (p2Arr : Array (Array CBall)) (s n M_lo count : ℕ) (mids : Array Int) (rad : Int) : Bool :=
  let out := evalStripe64 S kapLoArr e64Arr p2Arr s n
  checkStripeRange out n M_lo mids rad 0 count

private lemma checkStripeRangeAux_spec (out : DyadicVec CBall 6) (n M_lo : ℕ) (mids : Array Int) (rad : Int) :
    ∀ (dep lo hi : ℕ), checkStripeRangeAux out n M_lo mids rad lo hi dep = true →
    ∀ idx, lo ≤ idx → idx < hi →
      let vr := extractMod4 n (DyadicVec.getMSB 6 out (M_lo + idx))
      let m := mids.getD idx 0
      m - rad ≤ vr.1 - vr.2 ∧ vr.1 + vr.2 ≤ m + rad
  | 0, _, _, h, _, _, _ => by simp [checkStripeRangeAux] at h
  | dep + 1, lo, hi, h, idx, hlo, hhi => by
    unfold checkStripeRangeAux at h
    split_ifs at h with h1 h2
    · omega
    · have heq : idx = lo := by omega
      subst heq
      have h' : Int.sub (mids.getD idx 0) rad ≤ Int.sub (extractMod4 n (DyadicVec.getMSB 6 out (M_lo + idx))).1 (extractMod4 n (DyadicVec.getMSB 6 out (M_lo + idx))).2 ∧
          Int.add (extractMod4 n (DyadicVec.getMSB 6 out (M_lo + idx))).1 (extractMod4 n (DyadicVec.getMSB 6 out (M_lo + idx))).2 ≤ Int.add (mids.getD idx 0) rad := by
        simpa only [Bool.and_eq_true, ile_eq_true_iff] using h
      exact h'
    · simp only [Bool.and_eq_true] at h
      by_cases him : idx < (lo + hi) / 2
      · exact checkStripeRangeAux_spec out n M_lo mids rad dep lo ((lo + hi) / 2) h.1 idx hlo him
      · exact checkStripeRangeAux_spec out n M_lo mids rad dep ((lo + hi) / 2) hi h.2 idx (by omega) hhi

private lemma checkStripeRange_spec (out : DyadicVec CBall 6) (n M_lo : ℕ) (mids : Array Int) (rad : Int)
    (lo hi : ℕ) (h : checkStripeRange out n M_lo mids rad lo hi = true) :
    ∀ idx, lo ≤ idx → idx < hi →
      let vr := extractMod4 n (DyadicVec.getMSB 6 out (M_lo + idx))
      let m := mids.getD idx 0
      m - rad ≤ vr.1 - vr.2 ∧ vr.1 + vr.2 ≤ m + rad :=
  checkStripeRangeAux_spec out n M_lo mids rad 7 lo hi h

private lemma mem_sumQLeaf {S : Int} (hS : 0 < S) {kapLoArr : Array (Array Int)} {e64Arr : Array CBall}
    {kapReal : ℕ → ℝ}
    (hkap : ∀ k, 64 ≤ k → k ≤ 1536 →
      ((chunkGetInt kapLoArr (k - 64) : Int) : ℝ) / (S : ℝ) ≤ kapReal k ∧
      kapReal k ≤ (((chunkGetInt kapLoArr (k - 64) + 1 : Int)) : ℝ) / (S : ℝ))
    (he64 : ∀ j < 64, (e64Arr.getD j ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * (j : ℝ) / 64))
      (Real.sin (2 * Real.pi * (j : ℝ) / 64)))
    (s n r : ℕ) (hr : r < 64) (lo : ℕ) (hlo : 1 ≤ lo) (hhi : lo < (if r = 0 then 25 else 24)) :
      let res := sumQLeaf S kapLoArr e64Arr s n (Nat.pow 2048 n) r lo
      |kapReal (64 * lo + r) * (((64 * lo + r : ℕ) : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (lo : ℝ) / 64) -
        (res.1 : ℝ) / ((S : ℝ) * (S : ℝ))| ≤ (res.2.2 : ℝ) / ((S : ℝ) * (S : ℝ)) ∧
      |kapReal (64 * lo + r) * (((64 * lo + r : ℕ) : ℝ) / 2048) ^ n *
          Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (lo : ℝ) / 64) -
        (res.2.1 : ℝ) / ((S : ℝ) * (S : ℝ))| ≤ (res.2.2 : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    unfold sumQLeaf
    simp only [forceInt_eq]
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos hSR hSR
    set k := 64 * lo + r
    have hk_ge : 64 ≤ k := by omega
    have hk_le : k ≤ 1536 := by split_ifs at hhi <;> omega
    have hkap_k := hkap k hk_ge hk_le
    set kap := chunkGetInt kapLoArr (k - 64)
    set pkn : ℕ := Nat.pow k n
    set p2n : ℕ := Nat.pow 2048 n
    have hp2n_pos : 0 < p2n := Nat.pow_pos (by decide : 0 < 2048)
    have hp2n_I : (0 : Int) < (p2n : Int) := Int.natCast_pos.mpr hp2n_pos
    have hp2n_R : (0 : ℝ) < (p2n : ℝ) := Nat.cast_pos.mpr hp2n_pos
    set wMid : Int := Int.ediv (Int.mul kap (Int.ofNat pkn)) (Int.ofNat p2n)
    have hw_err : |kapReal k * ((k : ℝ) / 2048) ^ n - (wMid : ℝ) / (S : ℝ)| ≤ 2 / (S : ℝ) := by
      have hpow_le : ((k : ℝ) / 2048) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) (by
          have : (k : ℝ) ≤ 1536 := by exact_mod_cast hk_le
          linarith)
      have hpow_nn : (0 : ℝ) ≤ ((k : ℝ) / 2048) ^ n := by positivity
      have hpow_eq : ((k : ℝ) / 2048) ^ n = (pkn : ℝ) / (p2n : ℝ) := by
        rw [div_pow]; simp [pkn, p2n]
      have hm := Int.mul_ediv_add_emod (kap * (pkn : Int)) (p2n : Int)
      have hnn := Int.emod_nonneg (kap * (pkn : Int)) (ne_of_gt hp2n_I)
      have hlt := Int.emod_lt_of_pos (kap * (pkn : Int)) hp2n_I
      have hw_def : wMid = (kap * (pkn : Int)) / (p2n : Int) := rfl
      have hdiv_lo : (wMid : ℝ) ≤ (kap : ℝ) * (pkn : ℝ) / (p2n : ℝ) := by
        rw [le_div_iff₀ hp2n_R, hw_def]
        have : ((kap * (pkn : Int)) / (p2n : Int)) * (p2n : Int) ≤ kap * (pkn : Int) := by nlinarith
        exact_mod_cast this
      have hdiv_hi : (kap : ℝ) * (pkn : ℝ) / (p2n : ℝ) ≤ (wMid : ℝ) + 1 := by
        rw [div_le_iff₀ hp2n_R, hw_def]
        have : kap * (pkn : Int) ≤ ((kap * (pkn : Int)) / (p2n : Int) + 1) * (p2n : Int) := by nlinarith
        exact_mod_cast this
      have hkap_lo : (kap : ℝ) / (S : ℝ) * ((k : ℝ) / 2048) ^ n ≤ kapReal k * ((k : ℝ) / 2048) ^ n :=
        mul_le_mul_of_nonneg_right hkap_k.1 hpow_nn
      have hkap_hi : kapReal k * ((k : ℝ) / 2048) ^ n ≤ ((kap : ℝ) + 1) / (S : ℝ) * ((k : ℝ) / 2048) ^ n := by
        have h2 : kapReal k ≤ ((kap : ℝ) + 1) / (S : ℝ) := by simpa using hkap_k.2
        exact mul_le_mul_of_nonneg_right h2 hpow_nn
      have hrew : (kap : ℝ) / (S : ℝ) * ((k : ℝ) / 2048) ^ n = ((kap : ℝ) * (pkn : ℝ) / (p2n : ℝ)) / (S : ℝ) := by
        rw [hpow_eq]; ring
      have h1_le : (wMid : ℝ) / (S : ℝ) ≤ kapReal k * ((k : ℝ) / 2048) ^ n := by
        calc (wMid : ℝ) / (S : ℝ) ≤ ((kap : ℝ) * (pkn : ℝ) / (p2n : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right hdiv_lo hSR.le
          _ = (kap : ℝ) / (S : ℝ) * ((k : ℝ) / 2048) ^ n := hrew.symm
          _ ≤ kapReal k * ((k : ℝ) / 2048) ^ n := hkap_lo
      have h2_le : kapReal k * ((k : ℝ) / 2048) ^ n ≤ (wMid : ℝ) / (S : ℝ) + 2 / (S : ℝ) := by
        have hinc : ((kap : ℝ) + 1) / (S : ℝ) * ((k : ℝ) / 2048) ^ n ≤
            (kap : ℝ) / (S : ℝ) * ((k : ℝ) / 2048) ^ n + 1 / (S : ℝ) := by
          have : ((kap : ℝ) + 1) / (S : ℝ) * ((k : ℝ) / 2048) ^ n -
              (kap : ℝ) / (S : ℝ) * ((k : ℝ) / 2048) ^ n = 1 / (S : ℝ) * ((k : ℝ) / 2048) ^ n := by ring
          have : 1 / (S : ℝ) * ((k : ℝ) / 2048) ^ n ≤ 1 / (S : ℝ) :=
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (mul_one _)
          linarith
        have hdiv_hi' : ((kap : ℝ) * (pkn : ℝ) / (p2n : ℝ)) / (S : ℝ) ≤ ((wMid : ℝ) + 1) / (S : ℝ) :=
          div_le_div_of_nonneg_right hdiv_hi hSR.le
        rw [add_div] at hdiv_hi'
        rw [hrew] at hinc
        have h2a : (1 : ℝ) / (S : ℝ) + 1 / (S : ℝ) = 2 / (S : ℝ) := by ring
        linarith
      rw [abs_le]; constructor <;> linarith
    set idx := ((2 * s + 1) * lo) % 64
    have hidx : idx < 64 := Nat.mod_lt _ (by decide)
    have htw := he64 idx hidx
    have hangle : 2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (lo : ℝ) / 64 =
        2 * Real.pi * (idx : ℝ) / 64 + ((((2 * s + 1) * lo) / 64 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hdm : ((2 * s + 1) * lo) = idx + 64 * (((2 * s + 1) * lo) / 64) := by
        have := Nat.div_add_mod ((2 * s + 1) * lo) 64
        dsimp only [idx]; omega
      have hdmR : (((2 * s + 1 : ℕ) : ℝ) * (lo : ℝ)) =
          (idx : ℝ) + 64 * ((((2 * s + 1) * lo) / 64 : ℕ) : ℝ) := by exact_mod_cast hdm
      rw [mul_assoc (2 * Real.pi), hdmR]; ring
    rw [hangle, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    set tw := e64Arr.getD idx ⟨0, 0, 0⟩
    have hrad_cast : ((Int.add (Int.mul 2 S) (Int.mul (iabs wMid) tw.rad) : Int) : ℝ) / ((S : ℝ) * (S : ℝ)) =
        2 / (S : ℝ) + |(wMid : ℝ)| / (S : ℝ) * ((tw.rad : ℝ) / (S : ℝ)) := by
      have h1 : Int.add (Int.mul 2 S) (Int.mul (iabs wMid) tw.rad) = 2 * S + iabs wMid * tw.rad := rfl
      rw [h1]; push_cast; rw [iabs_cast_real]; field_simp [hSR.ne']
    rw [hrad_cast]
    constructor
    · have hmul_cast : ((Int.mul wMid tw.re : Int) : ℝ) = (wMid : ℝ) * (tw.re : ℝ) := by
        change ((wMid * tw.re : Int) : ℝ) = _; push_cast; rfl
      rw [hmul_cast]
      have hsp : kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * (idx : ℝ) / 64) -
          (wMid : ℝ) * (tw.re : ℝ) / ((S : ℝ) * (S : ℝ)) =
          (kapReal k * ((k : ℝ) / 2048) ^ n - (wMid : ℝ) / (S : ℝ)) * Real.cos (2 * Real.pi * (idx : ℝ) / 64) +
          ((wMid : ℝ) / (S : ℝ)) * (Real.cos (2 * Real.pi * (idx : ℝ) / 64) - (tw.re : ℝ) / (S : ℝ)) := by
        field_simp [hSR.ne']; ring
      rw [hsp]
      have h1' : |(kapReal k * ((k : ℝ) / 2048) ^ n - (wMid : ℝ) / (S : ℝ)) * Real.cos (2 * Real.pi * (idx : ℝ) / 64)| ≤
          2 / (S : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hw_err (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have h2' : |((wMid : ℝ) / (S : ℝ)) * (Real.cos (2 * Real.pi * (idx : ℝ) / 64) - (tw.re : ℝ) / (S : ℝ))| ≤
          |(wMid : ℝ)| / (S : ℝ) * ((tw.rad : ℝ) / (S : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos hSR]
        exact mul_le_mul_of_nonneg_left htw.1 (div_nonneg (abs_nonneg _) hSR.le)
      exact (abs_add_le _ _).trans (add_le_add h1' h2')
    · have hmul_cast : ((Int.mul wMid tw.im : Int) : ℝ) = (wMid : ℝ) * (tw.im : ℝ) := by
        change ((wMid * tw.im : Int) : ℝ) = _; push_cast; rfl
      rw [hmul_cast]
      have hsp : kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * (idx : ℝ) / 64) -
          (wMid : ℝ) * (tw.im : ℝ) / ((S : ℝ) * (S : ℝ)) =
          (kapReal k * ((k : ℝ) / 2048) ^ n - (wMid : ℝ) / (S : ℝ)) * Real.sin (2 * Real.pi * (idx : ℝ) / 64) +
          ((wMid : ℝ) / (S : ℝ)) * (Real.sin (2 * Real.pi * (idx : ℝ) / 64) - (tw.im : ℝ) / (S : ℝ)) := by
        field_simp [hSR.ne']; ring
      rw [hsp]
      have h1' : |(kapReal k * ((k : ℝ) / 2048) ^ n - (wMid : ℝ) / (S : ℝ)) * Real.sin (2 * Real.pi * (idx : ℝ) / 64)| ≤
          2 / (S : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hw_err (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have h2' : |((wMid : ℝ) / (S : ℝ)) * (Real.sin (2 * Real.pi * (idx : ℝ) / 64) - (tw.im : ℝ) / (S : ℝ))| ≤
          |(wMid : ℝ)| / (S : ℝ) * ((tw.rad : ℝ) / (S : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos hSR]
        exact mul_le_mul_of_nonneg_left htw.2 (div_nonneg (abs_nonneg _) hSR.le)
      exact (abs_add_le _ _).trans (add_le_add h1' h2')

private lemma mem_sumQAux {S : Int} (hS : 0 < S) {kapLoArr : Array (Array Int)} {e64Arr : Array CBall}
    {kapReal : ℕ → ℝ}
    (hkap : ∀ k, 64 ≤ k → k ≤ 1536 →
      ((chunkGetInt kapLoArr (k - 64) : Int) : ℝ) / (S : ℝ) ≤ kapReal k ∧
      kapReal k ≤ (((chunkGetInt kapLoArr (k - 64) + 1 : Int)) : ℝ) / (S : ℝ))
    (he64 : ∀ j < 64, (e64Arr.getD j ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * (j : ℝ) / 64))
      (Real.sin (2 * Real.pi * (j : ℝ) / 64)))
    (s n r : ℕ) (hr : r < 64) :
    ∀ (dep lo hi : ℕ), 1 ≤ lo → hi ≤ (if r = 0 then 25 else 24) → hi - lo ≤ 2 ^ dep →
      let res := sumQAux S kapLoArr e64Arr s n (Nat.pow 2048 n) r lo hi dep
      |(∑ q ∈ Finset.Ico lo hi,
          kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
            Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64)) -
        (res.1 : ℝ) / ((S : ℝ) * (S : ℝ))| ≤ (res.2.2 : ℝ) / ((S : ℝ) * (S : ℝ)) ∧
      |(∑ q ∈ Finset.Ico lo hi,
          kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
            Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64)) -
        (res.2.1 : ℝ) / ((S : ℝ) * (S : ℝ))| ≤ (res.2.2 : ℝ) / ((S : ℝ) * (S : ℝ))
  | 0, lo, hi, hlo, hhi, hle => by
    unfold sumQAux
    split_ifs with hlt
    · have hhi_eq : hi = lo + 1 := by omega
      subst hhi_eq
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
      exact mem_sumQLeaf hS hkap he64 s n r hr lo hlo (by omega)
    · simp [Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hlt)]
  | dep + 1, lo, hi, hlo, hhi, hle => by
    unfold sumQAux
    split_ifs with h1 h2
    · simp [Finset.Ico_eq_empty_of_le h1]
    · have hhi_eq : hi = lo + 1 := by omega
      subst hhi_eq
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
      exact mem_sumQLeaf hS hkap he64 s n r hr lo hlo (by omega)
    · set mid := (lo + hi) / 2
      have hp : 2 ^ (dep + 1) = 2 * 2 ^ dep := by rw [pow_succ']
      have hL := mem_sumQAux hS hkap he64 s n r hr dep lo mid hlo (by omega) (by omega)
      have hR := mem_sumQAux hS hkap he64 s n r hr dep mid hi (by omega) hhi (by omega)
      set L := sumQAux S kapLoArr e64Arr s n (Nat.pow 2048 n) r lo mid dep
      set R := sumQAux S kapLoArr e64Arr s n (Nat.pow 2048 n) r mid hi dep
      simp only [forceInt_eq]
      have hIco : Finset.Ico lo hi = Finset.Ico lo mid ∪ Finset.Ico mid hi :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hdisj : Disjoint (Finset.Ico lo mid) (Finset.Ico mid hi) :=
        Finset.Ico_disjoint_Ico_consecutive lo mid hi
      have hre_add : ((Int.add L.1 R.1 : Int) : ℝ) = (L.1 : ℝ) + (R.1 : ℝ) := by
        change ((L.1 + R.1 : Int) : ℝ) = _; push_cast; rfl
      have him_add : ((Int.add L.2.1 R.2.1 : Int) : ℝ) = (L.2.1 : ℝ) + (R.2.1 : ℝ) := by
        change ((L.2.1 + R.2.1 : Int) : ℝ) = _; push_cast; rfl
      have herr_add : ((Int.add L.2.2 R.2.2 : Int) : ℝ) = (L.2.2 : ℝ) + (R.2.2 : ℝ) := by
        change ((L.2.2 + R.2.2 : Int) : ℝ) = _; push_cast; rfl
      rw [hIco, Finset.sum_union hdisj, Finset.sum_union hdisj, hre_add, him_add, herr_add]
      constructor
      · have hsp : ∀ a b c d e : ℝ, (a + b) - (c + d) / e = (a - c / e) + (b - d / e) := by intros; ring
        rw [hsp, add_div]
        exact (abs_add_le _ _).trans (add_le_add hL.1 hR.1)
      · have hsp : ∀ a b c d e : ℝ, (a + b) - (c + d) / e = (a - c / e) + (b - d / e) := by intros; ring
        rw [hsp, add_div]
        exact (abs_add_le _ _).trans (add_le_add hL.2 hR.2)

private lemma mem_evalR {S : Int} (hS : 0 < S) {kapLoArr : Array (Array Int)} {e64Arr : Array CBall}
    {kapReal : ℕ → ℝ}
    (hkap : ∀ k, 64 ≤ k → k ≤ 1536 →
      ((chunkGetInt kapLoArr (k - 64) : Int) : ℝ) / (S : ℝ) ≤ kapReal k ∧
      kapReal k ≤ (((chunkGetInt kapLoArr (k - 64) + 1 : Int)) : ℝ) / (S : ℝ))
    (he64 : ∀ j < 64, (e64Arr.getD j ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * (j : ℝ) / 64))
      (Real.sin (2 * Real.pi * (j : ℝ) / 64)))
    (s n r : ℕ) (hr : r < 64) :
    (evalR S kapLoArr e64Arr s n (Nat.pow 2048 n) r).Mem S
      (∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
        kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64))
      (∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
        kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
          Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64)) := by
  have hsum := mem_sumQAux hS hkap he64 s n r hr 5 1 (if r = 0 then 25 else 24) (le_refl 1) (le_refl _) (by split_ifs <;> decide)
  unfold evalR CBall.Mem
  set res := sumQAux S kapLoArr e64Arr s n (Nat.pow 2048 n) r 1 (if r = 0 then 25 else 24) 5
  simp only [forceInt_eq]
  have hrad_eq : ((Int.add (Int.ediv res.2.2 S) 2 : Int) : ℝ) / (S : ℝ) =
      (((Int.ediv res.2.2 S + 1 : Int) : ℝ)) / (S : ℝ) + 1 / (S : ℝ) := by
    have h1 : Int.add (Int.ediv res.2.2 S) 2 = (Int.ediv res.2.2 S + 1) + 1 := by
      change Int.ediv res.2.2 S + 2 = (Int.ediv res.2.2 S + 1) + 1; omega
    rw [h1]; push_cast; ring
  rw [hrad_eq]
  have herr_le := div_sq_le_ediv_add_one hS res.2.2
  constructor
  · have hsp : ∀ x a b : ℝ, x - b = (x - a) + (a - b) := by intros; ring
    rw [hsp _ ((res.1 : ℝ) / ((S : ℝ) * (S : ℝ))) (((Int.ediv res.1 S : Int) : ℝ) / (S : ℝ))]
    exact (abs_add_le _ _).trans (add_le_add (hsum.1.trans herr_le) (abs_ediv_err hS res.1))
  · have hsp : ∀ x a b : ℝ, x - b = (x - a) + (a - b) := by intros; ring
    rw [hsp _ ((res.2.1 : ℝ) / ((S : ℝ) * (S : ℝ))) (((Int.ediv res.2.1 S : Int) : ℝ) / (S : ℝ))]
    exact (abs_add_le _ _).trans (add_le_add (hsum.2.trans herr_le) (abs_ediv_err hS res.2.1))

private lemma sum_Icc_64_mul_split (f : ℕ → ℝ) :
    ∀ Q : ℕ, 1 ≤ Q →
      ∑ r ∈ Finset.range 64, ∑ q ∈ Finset.Ico 1 (if r = 0 then Q + 1 else Q), f (64 * q + r) =
        ∑ k ∈ Finset.Icc 64 (64 * Q), f k
  | 0, hQ => by omega
  | 1, _ => by
    rw [mul_one, Finset.Icc_self, Finset.sum_singleton]
    rw [Finset.sum_range_succ']
    have hz : ∑ x ∈ Finset.range 63, ∑ q ∈ Finset.Ico 1 (if x + 1 = 0 then 2 else 1), f (64 * q + (x + 1)) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      simp
    rw [hz, zero_add]
    simp
  | Q + 2, _ => by
    have ih := sum_Icc_64_mul_split f (Q + 1) (by omega)
    have hsplit : ∑ r ∈ Finset.range 64, ∑ q ∈ Finset.Ico 1 (if r = 0 then Q + 3 else Q + 2), f (64 * q + r) =
        (∑ r ∈ Finset.range 64, ∑ q ∈ Finset.Ico 1 (if r = 0 then Q + 2 else Q + 1), f (64 * q + r)) +
        (f (64 * (Q + 2)) + ∑ r ∈ Finset.Ico 1 64, f (64 * (Q + 1) + r)) := by
      have hterm : ∀ r ∈ Finset.range 64,
          ∑ q ∈ Finset.Ico 1 (if r = 0 then Q + 3 else Q + 2), f (64 * q + r) =
          (∑ q ∈ Finset.Ico 1 (if r = 0 then Q + 2 else Q + 1), f (64 * q + r)) +
          (if r = 0 then f (64 * (Q + 2)) else f (64 * (Q + 1) + r)) := by
        intro r _
        by_cases hr0 : r = 0
        · subst hr0; simp only [ite_true, add_zero]
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ Q + 2)]
        · simp only [hr0, ite_false]
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ Q + 1)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      apply congrArg ((∑ r ∈ Finset.range 64, ∑ q ∈ Finset.Ico 1 (if r = 0 then Q + 2 else Q + 1), f (64 * q + r)) + ·)
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.succ_ne_zero, ite_false, ite_true]
      apply congrArg (f (64 * (Q + 2)) + ·)
      rw [Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl; intro x _
      rw [show 1 + x = x + 1 by omega]
    rw [hsplit, ih]
    have hIcc : Finset.Icc 64 (64 * (Q + 2)) =
        Finset.Icc 64 (64 * (Q + 1)) ∪ Finset.Ioc (64 * (Q + 1)) (64 * (Q + 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 64 (64 * (Q + 1))) (Finset.Ioc (64 * (Q + 1)) (64 * (Q + 2))) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj]
    congr 1
    have hIoc : Finset.Ioc (64 * (Q + 1)) (64 * (Q + 2)) =
        Finset.Ico (64 * (Q + 1) + 1) (64 * (Q + 2)) ∪ {64 * (Q + 2)} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
    have hdisj2 : Disjoint (Finset.Ico (64 * (Q + 1) + 1) (64 * (Q + 2))) {64 * (Q + 2)} := by
      rw [Finset.disjoint_singleton_right]; simp
    rw [hIoc, Finset.sum_union hdisj2, Finset.sum_singleton, add_comm]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hlen : 64 * (Q + 2) - (64 * (Q + 1) + 1) = 64 - 1 := by omega
    rw [hlen]
    apply Finset.sum_congr rfl; intro x _
    congr 1; omega

private lemma sum_Icc_64_1536_split (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range 64, ∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24), f (64 * q + r) =
      ∑ k ∈ Finset.Icc 64 1536, f k :=
  sum_Icc_64_mul_split f 24 (by omega)

private lemma stripe_re_im_eq (kapReal : ℕ → ℝ) (s n M : ℕ) :
    let c_m : ℝ := ((2 * (32 * M + s) + 1 : ℕ) : ℝ) / 64
    let reIn : ℕ → ℝ := fun r =>
      ∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
        kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64 +
                    2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096)
    let imIn : ℕ → ℝ := fun r =>
      ∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
        kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
          Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64 +
                    2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096)
    (∑ r ∈ Finset.range (2 ^ 6),
      (reIn r * Real.cos (2 * Real.pi * (M : ℝ) * (r : ℝ) / ((2 ^ 6 : ℕ) : ℝ)) -
       imIn r * Real.sin (2 * Real.pi * (M : ℝ) * (r : ℝ) / ((2 ^ 6 : ℕ) : ℝ)))) =
      (∑ k ∈ Finset.Icc 64 1536,
        kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64))) ∧
    (∑ r ∈ Finset.range (2 ^ 6),
      (reIn r * Real.sin (2 * Real.pi * (M : ℝ) * (r : ℝ) / ((2 ^ 6 : ℕ) : ℝ)) +
       imIn r * Real.cos (2 * Real.pi * (M : ℝ) * (r : ℝ) / ((2 ^ 6 : ℕ) : ℝ)))) =
      (∑ k ∈ Finset.Icc 64 1536,
        kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64))) := by
  intro c_m reIn imIn
  have hfact_angle : ∀ q r : ℕ,
      2 * Real.pi * c_m * (((64 * q + r : ℕ) : ℝ) / 64) =
        (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64 +
         2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096 +
         2 * Real.pi * (M : ℝ) * (r : ℝ) / 64) + ((M * q : ℕ) : ℝ) * (2 * Real.pi) := by
    intro q r; dsimp only [c_m]; push_cast; ring
  have h64 : ((2 ^ 6 : ℕ) : ℝ) = 64 := by norm_num
  constructor
  · rw [← sum_Icc_64_1536_split (fun k => kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64)))]
    change ∑ r ∈ Finset.range 64, _ = _
    apply Finset.sum_congr rfl; intro r _
    dsimp only [reIn, imIn]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [h64, hfact_angle q r, Real.cos_add_nat_mul_two_pi,
        Real.cos_add (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64 +
                      2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096)]
    ring
  · rw [← sum_Icc_64_1536_split (fun k => kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64)))]
    change ∑ r ∈ Finset.range 64, _ = _
    apply Finset.sum_congr rfl; intro r _
    dsimp only [reIn, imIn]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [h64, hfact_angle q r, Real.sin_add_nat_mul_two_pi,
        Real.sin_add (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64 +
                      2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096)]
    ring

private lemma stripe_extract_mem {S : Int} (hS : 0 < S) {kapReal : ℕ → ℝ} {c_m : ℝ} {n : ℕ}
    {z : CBall} {mid rad : Int}
    (hout : z.Mem S
      (∑ k ∈ Finset.Icc 64 1536,
        kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64)))
      (∑ k ∈ Finset.Icc 64 1536,
        kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64))))
    (hchk_idx : mid - rad ≤ (extractMod4 n z).1 - (extractMod4 n z).2 ∧
                (extractMod4 n z).1 + (extractMod4 n z).2 ≤ mid + rad) :
    DIv.Mem S
      (∑ k ∈ Finset.Icc 64 1536,
        kapReal k * ((k : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)))
      ⟨mid - rad, mid + rad⟩ := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hcos_shift : ∀ θ : ℝ, Real.cos (θ + (n : ℝ) * (Real.pi / 2)) =
      match n % 4 with
      | 0 => Real.cos θ
      | 1 => -Real.sin θ
      | 2 => -Real.cos θ
      | _ => Real.sin θ := by
    intro θ
    have hdm : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have harg : θ + (n : ℝ) * (Real.pi / 2) =
        (θ + ((n % 4 : ℕ) : ℝ) * (Real.pi / 2)) + ((n / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
      have : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by exact_mod_cast hdm
      rw [this]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    interval_cases hmod : n % 4
    · simp
    · simp [Real.cos_add_pi_div_two]
    · push_cast; rw [show θ + 2 * (Real.pi / 2) = θ + Real.pi by ring, Real.cos_add_pi]
    · push_cast; rw [show θ + 3 * (Real.pi / 2) = (θ + Real.pi) + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
  have hval_ball :
      |(∑ k ∈ Finset.Icc 64 1536,
          kapReal k * ((k : ℝ) / 2048) ^ n *
            Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2))) -
        ((extractMod4 n z).1 : ℝ) / (S : ℝ)| ≤ ((extractMod4 n z).2 : ℝ) / (S : ℝ) := by
    simp_rw [hcos_shift]
    unfold extractMod4
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    interval_cases hmod : n % 4
    · exact hout.1
    · simp only
      have hneg : ∑ k ∈ Finset.Icc 64 1536,
          kapReal k * ((k : ℝ) / 2048) ^ n * -Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64)) =
          -(∑ k ∈ Finset.Icc 64 1536,
          kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64))) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hneg]
      have h1 : (Int.neg z.im : Int) = -z.im := rfl
      rw [h1]; push_cast
      rw [show -(∑ k ∈ Finset.Icc 64 1536,
            kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64))) -
          -(z.im : ℝ) / (S : ℝ) =
          -((∑ k ∈ Finset.Icc 64 1536,
            kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64))) -
            (z.im : ℝ) / (S : ℝ)) by ring, abs_neg]
      exact hout.2
    · simp only
      have hneg : ∑ k ∈ Finset.Icc 64 1536,
          kapReal k * ((k : ℝ) / 2048) ^ n * -Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64)) =
          -(∑ k ∈ Finset.Icc 64 1536,
          kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64))) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hneg]
      have h1 : (Int.neg z.re : Int) = -z.re := rfl
      rw [h1]; push_cast
      rw [show -(∑ k ∈ Finset.Icc 64 1536,
            kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64))) -
          -(z.re : ℝ) / (S : ℝ) =
          -((∑ k ∈ Finset.Icc 64 1536,
            kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64))) -
            (z.re : ℝ) / (S : ℝ)) by ring, abs_neg]
      exact hout.1
    · exact hout.2
  unfold DIv.Mem
  rw [abs_le] at hval_ball
  have hloR : (((mid - rad : Int) : ℝ)) / (S : ℝ) ≤
      (((extractMod4 n z).1 - (extractMod4 n z).2 : Int) : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk_idx.1) hSR.le
  have hhiR : (((extractMod4 n z).1 + (extractMod4 n z).2 : Int) : ℝ) / (S : ℝ) ≤
      (((mid + rad : Int) : ℝ)) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk_idx.2) hSR.le
  push_cast at hloR hhiR ⊢
  rw [sub_div, sub_div] at hloR
  rw [add_div, add_div] at hhiR
  rw [sub_div, add_div]
  constructor <;> linarith

theorem mem_of_checkStripe {S : Int} (hS : 0 < S)
    {kapLoArr : Array (Array Int)} {e64Arr : Array CBall} {p2Arr : Array (Array CBall)}
    {kapReal : ℕ → ℝ}
    (hkap : ∀ k, 64 ≤ k → k ≤ 1536 →
      ((chunkGetInt kapLoArr (k - 64) : Int) : ℝ) / (S : ℝ) ≤ kapReal k ∧
      kapReal k ≤ (((chunkGetInt kapLoArr (k - 64) + 1 : Int)) : ℝ) / (S : ℝ))
    (he64 : ∀ j < 64, (e64Arr.getD j ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * (j : ℝ) / 64))
      (Real.sin (2 * Real.pi * (j : ℝ) / 64)))
    (s n M_lo count : ℕ) (hM_hi : M_lo + count ≤ 64)
    (hp2 : ∀ b < 6, (chunkGetCB p2Arr (6 * s + b)).Mem S
      (Real.cos ((2 ^ b : ℕ) * (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096)))
      (Real.sin ((2 ^ b : ℕ) * (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096))))
    {mids : Array Int} {rad : Int}
    (hchk : checkStripe S kapLoArr e64Arr p2Arr s n M_lo count mids rad = true) :
    ∀ idx < count,
      let M := M_lo + idx
      let c_m : ℝ := ((2 * (32 * M + s) + 1 : ℕ) : ℝ) / 64
      DIv.Mem S
        (∑ k ∈ Finset.Icc 64 1536,
          kapReal k * ((k : ℝ) / 2048) ^ n *
            Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)))
        ⟨mids.getD idx 0 - rad, mids.getD idx 0 + rad⟩ := by
  intro idx hidx M c_m
  have hM_lt : M < 64 := by omega
  set ps : List CBall :=
    [chunkGetCB p2Arr (6 * s), chunkGetCB p2Arr (6 * s + 1),
     chunkGetCB p2Arr (6 * s + 2), chunkGetCB p2Arr (6 * s + 3),
     chunkGetCB p2Arr (6 * s + 4), chunkGetCB p2Arr (6 * s + 5)]
  have hps_len : ps.length = 6 := rfl
  have hacc0 : (⟨S, 0, 0⟩ : CBall).Mem S (Real.cos 0) (Real.sin 0) := by
    have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
    simp [CBall.Mem, div_self hSR]
  have hps_mem : ∀ j (hj : j < 6), (ps[j]'(hps_len ▸ hj)).Mem S
      (Real.cos ((2 ^ j : ℕ) * (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096)))
      (Real.sin ((2 ^ j : ℕ) * (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096))) := by
    intro j hj
    match j with
    | 0 => exact hp2 0 (by decide)
    | 1 => exact hp2 1 (by decide)
    | 2 => exact hp2 2 (by decide)
    | 3 => exact hp2 3 (by decide)
    | 4 => exact hp2 4 (by decide)
    | 5 => exact hp2 5 (by decide)
    | j + 6 => omega
  have he4096 : ∀ r < 64,
      (DyadicVec.getLSB 6 (powVecAux S ⟨S, 0, 0⟩ ps 6) r).Mem S
        (Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096))
        (Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096)) := by
    intro r hr
    have h := mem_powVecAux hS 6 ps ⟨S, 0, 0⟩ 0 (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096)
      hps_len hacc0 hps_mem r (by norm_num; exact hr)
    have ha : 0 + (r : ℝ) * (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096) =
        2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096 := by ring
    rwa [ha] at h
  let reIn : ℕ → ℝ := fun r =>
    ∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
      kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
        Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64 +
                  2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096)
  let imIn : ℕ → ℝ := fun r =>
    ∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
      kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
        Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64 +
                  2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096)
  have hinp : ∀ r < 2 ^ 6,
      (DyadicVec.getLSB 6 (zip2CBall (cbMulUnit S) 6
        (DyadicVec.ofFnLSB 6 (fun r => evalR S kapLoArr e64Arr s n (Nat.pow 2048 n) r))
        (powVecAux S ⟨S, 0, 0⟩ ps 6)) r).Mem S (reIn r) (imIn r) := by
    intro r hr
    rw [getLSB_zip2CBall, DyadicVec.getLSB_ofFnLSB 6 _ r hr]
    have hq := mem_evalR hS hkap he64 s n r (by omega)
    have he := he4096 r (by omega)
    have hm := mem_cbMulUnit hS hq he (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    have hre_eq : (∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
          kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
            Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64)) *
          Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096) -
        (∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
          kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
            Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64)) *
          Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096) = reIn r := by
      dsimp only [reIn]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro q _; rw [Real.cos_add]; ring
    have him_eq : (∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
          kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
            Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64)) *
          Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096) +
        (∑ q ∈ Finset.Ico 1 (if r = 0 then 25 else 24),
          kapReal (64 * q + r) * (((64 * q + r : ℕ) : ℝ) / 2048) ^ n *
            Real.sin (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (q : ℝ) / 64)) *
          Real.cos (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) * (r : ℝ) / 4096) = imIn r := by
      dsimp only [imIn]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _; rw [Real.sin_add]; ring
    exact ⟨hre_eq ▸ hm.1, him_eq ▸ hm.2⟩
  have hfft := mem_fftCBall hS he64 6 (by decide) (by decide) _ reIn imIn hinp M (by omega)
  have ⟨hre_tot, him_tot⟩ := stripe_re_im_eq kapReal s n M
  have hout : (DyadicVec.getMSB 6 (evalStripe64 S kapLoArr e64Arr p2Arr s n) M).Mem S
      (∑ k ∈ Finset.Icc 64 1536,
        kapReal k * ((k : ℝ) / 2048) ^ n * Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64)))
      (∑ k ∈ Finset.Icc 64 1536,
        kapReal k * ((k : ℝ) / 2048) ^ n * Real.sin (2 * Real.pi * c_m * ((k : ℝ) / 64))) := by
    unfold evalStripe64
    exact ⟨hre_tot ▸ hfft.1, him_tot ▸ hfft.2⟩
  have hchk_idx := checkStripeRange_spec (evalStripe64 S kapLoArr e64Arr p2Arr s n) n M_lo mids rad 0 count
    hchk idx (Nat.zero_le _) hidx
  exact stripe_extract_mem hS hout hchk_idx

end ErdosC97a
