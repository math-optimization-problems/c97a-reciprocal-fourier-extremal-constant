module

public import C97a.MachinPi
public import C97a.FourierForm
public import C97a.SiTaylor


@[expose] public section

open Real Finset

namespace ErdosC97a

structure DIv where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

abbrev CIv := DIv × DIv

def S48 : Int := 281474976710656
def S108 : Int := scale108

lemma S48_pos : (0 : Int) < S48 := by decide
lemma S108_pos : (0 : Int) < S108 := by decide

def DIv.Mem (S : Int) (x : ℝ) (A : DIv) : Prop :=
  (A.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (A.hi : ℝ) / (S : ℝ)

def CIv.Mem (S : Int) (re im : ℝ) (Z : CIv) : Prop :=
  Z.1.Mem S re ∧ Z.2.Mem S im

namespace DIv

def fdiv (S n : Int) : Int := n / S
def cdiv (S n : Int) : Int := -((-n) / S)

def ofInt (S n : Int) : DIv := ⟨n * S, n * S⟩

def ofRat (S p : Int) (q : Nat) : DIv :=
  let n := p * S
  let qI : Int := (q : Int)
  let lo := n / qI
  let hi := if n % qI = 0 then lo else lo + 1
  ⟨lo, hi⟩

def add (A B : DIv) : DIv := ⟨A.lo + B.lo, A.hi + B.hi⟩
def sub (A B : DIv) : DIv := ⟨A.lo - B.hi, A.hi - B.lo⟩
def neg (A : DIv) : DIv := ⟨-A.hi, -A.lo⟩

def scale (c : Int) (A : DIv) : DIv :=
  if 0 ≤ c then ⟨c * A.lo, c * A.hi⟩ else ⟨c * A.hi, c * A.lo⟩

def divNat (A : DIv) (q : Nat) : DIv :=
  let qI : Int := (q : Int)
  ⟨A.lo / qI, -((-A.hi) / qI)⟩

def mul (S : Int) (A B : DIv) : DIv :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  ⟨fdiv S (min (min p1 p2) (min p3 p4)), cdiv S (max (max p1 p2) (max p3 p4))⟩

def sq (S : Int) (A : DIv) : DIv :=
  if 0 ≤ A.lo then ⟨fdiv S (A.lo * A.lo), cdiv S (A.hi * A.hi)⟩
  else if A.hi ≤ 0 then ⟨fdiv S (A.hi * A.hi), cdiv S (A.lo * A.lo)⟩
  else ⟨0, cdiv S (max (A.lo * A.lo) (A.hi * A.hi))⟩

def divPos (S : Int) (A B : DIv) : DIv :=
  let p1 := A.lo * S
  let p2 := A.hi * S
  let lo := if 0 ≤ A.lo then p1 / B.hi else p1 / B.lo
  let hi := if 0 ≤ A.hi then -((-p2) / B.lo) else -((-p2) / B.hi)
  ⟨lo, hi⟩

def divNz (S : Int) (A B : DIv) : DIv :=
  if 0 < B.lo then divPos S A B else divPos S A.neg B.neg

def clampUnit (S : Int) (A : DIv) : DIv :=
  ⟨max (-S) A.lo, min S A.hi⟩

def absHi (A : DIv) : Int := max (max A.lo (-A.lo)) (max A.hi (-A.hi))

def widen (A : DIv) (r : Int) : DIv := ⟨A.lo - r, A.hi + r⟩

private lemma fdiv_mul_le {S : Int} (hS : 0 < S) (n : Int) : (fdiv S n) * S ≤ n := by
  unfold fdiv
  have hm := Int.mul_ediv_add_emod n S
  have hnn := Int.emod_nonneg n (ne_of_gt hS)
  nlinarith

private lemma le_cdiv_mul {S : Int} (hS : 0 < S) (n : Int) : n ≤ (cdiv S n) * S := by
  unfold cdiv
  have hm := Int.mul_ediv_add_emod (-n) S
  have hnn := Int.emod_nonneg (-n) (ne_of_gt hS)
  nlinarith

lemma mem_ofInt {S : Int} (hS : 0 < S) (n : Int) : (ofInt S n).Mem S (n : ℝ) := by
  unfold Mem ofInt
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
  constructor <;> (push_cast; rw [mul_div_cancel_right₀ _ hSR])

lemma mem_ofRat {S : Int} (hS : 0 < S) (p : Int) {q : Nat} (hq : 0 < q) :
    (ofRat S p q).Mem S ((p : ℝ) / (q : ℝ)) := by
  unfold Mem ofRat; dsimp only
  have hqI : (0 : Int) < (q : Int) := Int.natCast_pos.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hm := Int.mul_ediv_add_emod (p * S) (q : Int)
  have hnn := Int.emod_nonneg (p * S) (ne_of_gt hqI)
  have hlt := Int.emod_lt_of_pos (p * S) hqI
  constructor
  · rw [div_le_div_iff₀ hSR hqR]
    have hlo : (p * S / (q : Int)) * (q : Int) ≤ p * S := by nlinarith
    exact_mod_cast hlo
  · split_ifs with hrem
    · have heq : (p * S / (q : Int)) * (q : Int) = p * S := by nlinarith
      rw [div_le_div_iff₀ hqR hSR]
      have heqR : (p : ℝ) * (S : ℝ) = ((p * S / (q : Int) : Int) : ℝ) * (q : ℝ) := by exact_mod_cast heq.symm
      linarith
    · have hhi : p * S ≤ ((p * S / (q : Int)) + 1) * (q : Int) := by nlinarith
      rw [div_le_div_iff₀ hqR hSR]
      exact_mod_cast hhi

lemma mem_add {S : Int} {x y : ℝ} {A B : DIv} (hx : A.Mem S x) (hy : B.Mem S y) :
    (A.add B).Mem S (x + y) := by
  unfold Mem add at *; push_cast; rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma mem_sub {S : Int} {x y : ℝ} {A B : DIv} (hx : A.Mem S x) (hy : B.Mem S y) :
    (A.sub B).Mem S (x - y) := by
  unfold Mem sub at *; push_cast; rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma mem_neg {S : Int} {x : ℝ} {A : DIv} (hx : A.Mem S x) :
    A.neg.Mem S (-x) := by
  unfold Mem neg at *; push_cast; rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma mem_scale {S : Int} (c : Int) {x : ℝ} {A : DIv} (hx : A.Mem S x) :
    (A.scale c).Mem S ((c : ℝ) * x) := by
  unfold Mem scale at *
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hcR, mul_le_mul_of_nonneg_left hx.2 hcR⟩
  · have hcR : (c : ℝ) ≤ 0 := by
      have hle : c ≤ 0 := by omega
      exact_mod_cast hle
    push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hcR, mul_le_mul_of_nonpos_left hx.1 hcR⟩

lemma mem_divNat {S : Int} (hS : 0 < S) {x : ℝ} {A : DIv} (hx : A.Mem S x) {q : Nat} (hq : 0 < q) :
    (A.divNat q).Mem S (x / (q : ℝ)) := by
  unfold Mem divNat at *; dsimp only
  have hqI : (0 : Int) < (q : Int) := Int.natCast_pos.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hloI : (A.lo / (q : Int)) * (q : Int) ≤ A.lo := by
    have hm := Int.mul_ediv_add_emod A.lo (q : Int)
    have hnn := Int.emod_nonneg A.lo (ne_of_gt hqI); nlinarith
  have hhiI : A.hi ≤ (-((-A.hi) / (q : Int))) * (q : Int) := by
    have hm := Int.mul_ediv_add_emod (-A.hi) (q : Int)
    have hnn := Int.emod_nonneg (-A.hi) (ne_of_gt hqI); nlinarith
  have hloR : ((A.lo / (q : Int) : Int) : ℝ) / (S : ℝ) ≤ ((A.lo : ℝ) / (S : ℝ)) / (q : ℝ) := by
    rw [div_div, div_le_div_iff₀ hSR (mul_pos hSR hqR)]
    have h1 : ((A.lo / (q : Int) : Int) : ℝ) * (q : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hloI
    nlinarith
  have hhiR : ((A.hi : ℝ) / (S : ℝ)) / (q : ℝ) ≤ ((-((-A.hi) / (q : Int)) : Int) : ℝ) / (S : ℝ) := by
    rw [div_div, div_le_div_iff₀ (mul_pos hSR hqR) hSR]
    have h1 : (A.hi : ℝ) ≤ ((-((-A.hi) / (q : Int)) : Int) : ℝ) * (q : ℝ) := by exact_mod_cast hhiI
    nlinarith
  exact ⟨hloR.trans (div_le_div_of_nonneg_right hx.1 hqR.le),
         (div_le_div_of_nonneg_right hx.2 hqR.le).trans hhiR⟩

private lemma prod_bounds {a₁ a₂ b₁ b₂ x y : ℝ}
    (hx : a₁ ≤ x ∧ x ≤ a₂) (hy : b₁ ≤ y ∧ y ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ x * y ∧
    x * y ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  have hlin : ∀ c u v t : ℝ, u ≤ t → t ≤ v → min (c * u) (c * v) ≤ c * t ∧ c * t ≤ max (c * u) (c * v) := by
    intro c u v t hu hv
    rcases le_total 0 c with hc | hc
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hu hc),
             (mul_le_mul_of_nonneg_left hv hc).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv hc),
             (mul_le_mul_of_nonpos_left hu hc).trans (le_max_left _ _)⟩
  have h1 := hlin x b₁ b₂ y hy.1 hy.2
  have h2 := hlin b₁ a₁ a₂ x hx.1 hx.2
  have h3 := hlin b₂ a₁ a₂ x hx.1 hx.2
  rw [mul_comm b₁, mul_comm b₁, mul_comm b₁] at h2
  rw [mul_comm b₂, mul_comm b₂, mul_comm b₂] at h3
  constructor
  · have hmin : min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤
        min (min (a₁ * b₁) (a₂ * b₁)) (min (a₁ * b₂) (a₂ * b₂)) := by
      apply le_min <;> apply le_min
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    exact hmin.trans ((min_le_min h2.1 h3.1).trans h1.1)
  · have hmax : max (max (a₁ * b₁) (a₂ * b₁)) (max (a₁ * b₂) (a₂ * b₂)) ≤
        max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
      apply max_le <;> apply max_le
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact h1.2.trans ((max_le_max h2.2 h3.2).trans hmax)

lemma mem_mul {S : Int} (hS : 0 < S) {x y : ℝ} {A B : DIv} (hx : A.Mem S x) (hy : B.Mem S y) :
    (mul S A B).Mem S (x * y) := by
  unfold Mem mul at *; dsimp only
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hxS : (A.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hx.1, (le_div_iff₀ hSR).mp hx.2⟩
  have hyS : (B.lo : ℝ) ≤ y * (S : ℝ) ∧ y * (S : ℝ) ≤ (B.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hy.1, (le_div_iff₀ hSR).mp hy.2⟩
  have hpb := prod_bounds hxS hyS
  set mn : Int := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
  set mx : Int := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))
  have hmnR : (mn : ℝ) ≤ x * y * ((S : ℝ) * (S : ℝ)) := by
    have : (mn : ℝ) = min (min ((A.lo : ℝ) * B.lo) ((A.lo : ℝ) * B.hi))
        (min ((A.hi : ℝ) * B.lo) ((A.hi : ℝ) * B.hi)) := by
      simp only [mn, Int.cast_min, Int.cast_mul]
    rw [this]; linarith [hpb.1]
  have hmxR : x * y * ((S : ℝ) * (S : ℝ)) ≤ (mx : ℝ) := by
    have : (mx : ℝ) = max (max ((A.lo : ℝ) * B.lo) ((A.lo : ℝ) * B.hi))
        (max ((A.hi : ℝ) * B.lo) ((A.hi : ℝ) * B.hi)) := by
      simp only [mx, Int.cast_max, Int.cast_mul]
    rw [this]; linarith [hpb.2]
  have hfR : ((fdiv S mn : Int) : ℝ) * (S : ℝ) ≤ (mn : ℝ) := by exact_mod_cast fdiv_mul_le hS mn
  have hcR : (mx : ℝ) ≤ ((cdiv S mx : Int) : ℝ) * (S : ℝ) := by exact_mod_cast le_cdiv_mul hS mx
  constructor
  · rw [div_le_iff₀ hSR]
    have hmul : ((fdiv S mn : Int) : ℝ) * (S : ℝ) ≤ (x * y * (S : ℝ)) * (S : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hSR
  · rw [le_div_iff₀ hSR]
    have hmul : (x * y * (S : ℝ)) * (S : ℝ) ≤ ((cdiv S mx : Int) : ℝ) * (S : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hSR

lemma mem_sq {S : Int} (hS : 0 < S) {x : ℝ} {A : DIv} (hx : A.Mem S x) :
    (sq S A).Mem S (x * x) := by
  unfold Mem sq at *
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hxS : (A.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hx.1, (le_div_iff₀ hSR).mp hx.2⟩
  split_ifs with h1 h2
  · have hlo : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast h1
    have hsq1 : (A.lo : ℝ) * (A.lo : ℝ) ≤ x * x * ((S : ℝ) * (S : ℝ)) := by nlinarith
    have hsq2 : x * x * ((S : ℝ) * (S : ℝ)) ≤ (A.hi : ℝ) * (A.hi : ℝ) := by nlinarith
    have hf : ((fdiv S (A.lo * A.lo) : Int) : ℝ) * (S : ℝ) ≤ (A.lo : ℝ) * (A.lo : ℝ) := by
      have := fdiv_mul_le hS (A.lo * A.lo); exact_mod_cast this
    have hc : (A.hi : ℝ) * (A.hi : ℝ) ≤ ((cdiv S (A.hi * A.hi) : Int) : ℝ) * (S : ℝ) := by
      have := le_cdiv_mul hS (A.hi * A.hi); exact_mod_cast this
    constructor
    · rw [div_le_iff₀ hSR]; exact le_of_mul_le_mul_right (by linarith) hSR
    · rw [le_div_iff₀ hSR]; exact le_of_mul_le_mul_right (by linarith) hSR
  · have hhi : (A.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    have hsq1 : (A.hi : ℝ) * (A.hi : ℝ) ≤ x * x * ((S : ℝ) * (S : ℝ)) := by nlinarith
    have hsq2 : x * x * ((S : ℝ) * (S : ℝ)) ≤ (A.lo : ℝ) * (A.lo : ℝ) := by nlinarith
    have hf : ((fdiv S (A.hi * A.hi) : Int) : ℝ) * (S : ℝ) ≤ (A.hi : ℝ) * (A.hi : ℝ) := by
      have := fdiv_mul_le hS (A.hi * A.hi); exact_mod_cast this
    have hc : (A.lo : ℝ) * (A.lo : ℝ) ≤ ((cdiv S (A.lo * A.lo) : Int) : ℝ) * (S : ℝ) := by
      have := le_cdiv_mul hS (A.lo * A.lo); exact_mod_cast this
    constructor
    · rw [div_le_iff₀ hSR]; exact le_of_mul_le_mul_right (by linarith) hSR
    · rw [le_div_iff₀ hSR]; exact le_of_mul_le_mul_right (by linarith) hSR
  · have hmx : x * x * ((S : ℝ) * (S : ℝ)) ≤ ((max (A.lo * A.lo) (A.hi * A.hi) : Int) : ℝ) := by
      rw [Int.cast_max]; push_cast
      rcases le_total 0 (x * (S : ℝ)) with hx0 | hx0
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
    have hc : ((max (A.lo * A.lo) (A.hi * A.hi) : Int) : ℝ) ≤
        ((cdiv S (max (A.lo * A.lo) (A.hi * A.hi)) : Int) : ℝ) * (S : ℝ) := by
      exact_mod_cast le_cdiv_mul hS (max (A.lo * A.lo) (A.hi * A.hi))
    constructor
    · simp; exact mul_self_nonneg x
    · rw [le_div_iff₀ hSR]; exact le_of_mul_le_mul_right (by linarith) hSR

lemma mem_divPos {S : Int} (hS : 0 < S) {x y : ℝ} {A B : DIv}
    (hx : A.Mem S x) (hy : B.Mem S y) (hB : 0 < B.lo) :
    (divPos S A B).Mem S (x / y) := by
  unfold Mem divPos at *; dsimp only
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hBlo : (0 : ℝ) < (B.lo : ℝ) := by exact_mod_cast hB
  have hBhi_le : (B.lo : ℝ) ≤ (B.hi : ℝ) := (div_le_div_iff_of_pos_right hSR).mp (hy.1.trans hy.2)
  have hBhi_I : 0 < B.hi := by have : B.lo ≤ B.hi := Int.cast_le.mp hBhi_le; omega
  have hBhi : (0 : ℝ) < (B.hi : ℝ) := by exact_mod_cast hBhi_I
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hBlo hSR) hy.1
  have hf_div : ∀ (p q : Int), 0 < q → ((p / q : Int) : ℝ) * (q : ℝ) ≤ (p : ℝ) := by
    intro p q hq; have hm := Int.mul_ediv_add_emod p q; have hnn := Int.emod_nonneg p (ne_of_gt hq)
    exact_mod_cast (by nlinarith : (p / q) * q ≤ p)
  have hc_div : ∀ (p q : Int), 0 < q → (p : ℝ) ≤ ((-((-p) / q) : Int) : ℝ) * (q : ℝ) := by
    intro p q hq; have hm := Int.mul_ediv_add_emod (-p) q; have hnn := Int.emod_nonneg (-p) (ne_of_gt hq)
    exact_mod_cast (by nlinarith : p ≤ (-((-p) / q)) * q)
  constructor
  · split_ifs with hA0
    · have hAlo : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hA0
      have h1 := hf_div (A.lo * S) B.hi hBhi_I
      have h1' : ((A.lo * S / B.hi : Int) : ℝ) / (S : ℝ) ≤ (A.lo : ℝ) / (B.hi : ℝ) := by
        rw [div_le_div_iff₀ hSR hBhi]; push_cast at h1; linarith
      have h2 : (A.lo : ℝ) / (B.hi : ℝ) ≤ x / y := by
        rw [div_le_div_iff₀ hBhi hy_pos]
        have h1a := (div_le_iff₀ hSR).mp hx.1; have h2a := (le_div_iff₀ hSR).mp hy.2
        nlinarith [div_nonneg hAlo hSR.le]
      exact h1'.trans h2
    · have hAlo : (A.lo : ℝ) ≤ 0 := by
        have hle : A.lo ≤ 0 := by omega
        exact_mod_cast hle
      have h1 := hf_div (A.lo * S) B.lo hB
      have h1' : ((A.lo * S / B.lo : Int) : ℝ) / (S : ℝ) ≤ (A.lo : ℝ) / (B.lo : ℝ) := by
        rw [div_le_div_iff₀ hSR hBlo]; push_cast at h1; linarith
      have h2 : (A.lo : ℝ) / (B.lo : ℝ) ≤ x / y := by
        rw [div_le_div_iff₀ hBlo hy_pos]
        have h1a := (div_le_iff₀ hSR).mp hx.1; have h2a := (div_le_iff₀ hSR).mp hy.1
        nlinarith
      exact h1'.trans h2
  · split_ifs with hA0
    · have hAhi : (0 : ℝ) ≤ (A.hi : ℝ) := by exact_mod_cast hA0
      have h1 := hc_div (A.hi * S) B.lo hB
      have h1' : (A.hi : ℝ) / (B.lo : ℝ) ≤ ((-(-(A.hi * S) / B.lo) : Int) : ℝ) / (S : ℝ) := by
        rw [div_le_div_iff₀ hBlo hSR]; push_cast at h1 ⊢; linarith
      have h2 : x / y ≤ (A.hi : ℝ) / (B.lo : ℝ) := by
        rw [div_le_div_iff₀ hy_pos hBlo]
        have h1a := (le_div_iff₀ hSR).mp hx.2; have h2a := (div_le_iff₀ hSR).mp hy.1
        nlinarith
      exact h2.trans h1'
    · have hAhi : (A.hi : ℝ) ≤ 0 := by
        have hle : A.hi ≤ 0 := by omega
        exact_mod_cast hle
      have h1 := hc_div (A.hi * S) B.hi hBhi_I
      have h1' : (A.hi : ℝ) / (B.hi : ℝ) ≤ ((-(-(A.hi * S) / B.hi) : Int) : ℝ) / (S : ℝ) := by
        rw [div_le_div_iff₀ hBhi hSR]; push_cast at h1 ⊢; linarith
      have h2 : x / y ≤ (A.hi : ℝ) / (B.hi : ℝ) := by
        rw [div_le_div_iff₀ hy_pos hBhi]
        have h1a := (le_div_iff₀ hSR).mp hx.2; have h2a := (le_div_iff₀ hSR).mp hy.2
        nlinarith
      exact h2.trans h1'

lemma mem_divNz {S : Int} (hS : 0 < S) {x y : ℝ} {A B : DIv}
    (hx : A.Mem S x) (hy : B.Mem S y) (hB : 0 < B.lo ∨ B.hi < 0) :
    (divNz S A B).Mem S (x / y) := by
  unfold divNz
  split_ifs with hpos
  · exact mem_divPos hS hx hy hpos
  · have hneg : B.hi < 0 := hB.resolve_left hpos
    have hBneg : 0 < B.neg.lo := by dsimp [neg]; omega
    have h := mem_divPos hS (mem_neg hx) (mem_neg hy) hBneg
    rwa [neg_div_neg_eq] at h

lemma mem_clampUnit {S : Int} (hS : 0 < S) {x : ℝ} {A : DIv}
    (hx : A.Mem S x) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    (clampUnit S A).Mem S x := by
  unfold Mem clampUnit at *
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hneg1 : ((-S : Int) : ℝ) / (S : ℝ) = -1 := by push_cast; rw [neg_div, div_self hSR.ne']
  have hpos1 : (S : ℝ) / (S : ℝ) = 1 := div_self hSR.ne'
  constructor
  · rw [div_le_iff₀ hSR, Int.cast_max, max_le_iff]
    refine ⟨?_, (div_le_iff₀ hSR).mp hx.1⟩
    rw [← div_le_iff₀ hSR, hneg1]; exact hlo
  · rw [le_div_iff₀ hSR, Int.cast_min, le_min_iff]
    refine ⟨?_, (le_div_iff₀ hSR).mp hx.2⟩
    rw [← le_div_iff₀ hSR, hpos1]; exact hhi

lemma mem_widen {S : Int} {x y : ℝ} {A : DIv} {r : Int}
    (hy : A.Mem S y) (hxy : |x - y| ≤ (r : ℝ) / (S : ℝ)) :
    (A.widen r).Mem S x := by
  unfold Mem widen at *
  have h1 := abs_sub_le_iff.mp hxy
  push_cast; rw [sub_div, add_div]
  constructor <;> linarith

lemma abs_le_absHi {S : Int} (hS : 0 < S) {x : ℝ} {A : DIv} (hx : A.Mem S x) :
    |x| ≤ (A.absHi : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : A.hi ≤ A.absHi := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : -A.lo ≤ A.absHi := le_trans (le_max_right _ _) (le_max_left _ _)
  rw [abs_le]
  constructor
  · have h2' : -(A.absHi : ℝ) ≤ (A.lo : ℝ) := by
      have : -A.absHi ≤ A.lo := by omega
      exact_mod_cast this
    calc -((A.absHi : ℝ) / (S : ℝ)) = -(A.absHi : ℝ) / (S : ℝ) := by ring
      _ ≤ (A.lo : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h2' hSR.le
      _ ≤ x := hx.1
  · exact hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h1) hSR.le)

def piIv108 : DIv := ⟨pi108_lo, pi108_hi⟩

def piIv48 : DIv := ⟨884279719003555, 884279719003556⟩

lemma mem_piIv108 : piIv108.Mem S108 Real.pi :=
  ⟨pi_gt_108.le, pi_lt_108.le⟩

lemma mem_piIv48 : piIv48.Mem S48 Real.pi := by
  have hlo : (884279719003555 : ℝ) / (S48 : ℝ) ≤ (pi108_lo : ℝ) / (S108 : ℝ) := by
    unfold S48 S108 scale108 pi108_lo; norm_num
  have hhi : (pi108_hi : ℝ) / (S108 : ℝ) ≤ (884279719003556 : ℝ) / (S48 : ℝ) := by
    unfold S48 S108 scale108 pi108_hi; norm_num
  exact ⟨hlo.trans pi_gt_108.le, pi_lt_108.le.trans hhi⟩

def cosSmallLoop (S : Int) (Y2 : DIv) (k : ℕ) : ℕ → DIv → DIv → DIv
  | 0, _, acc => acc
  | rem + 1, term, acc =>
    let term' := (mul S term Y2).neg.divNat ((2 * k + 1) * (2 * k + 2))
    cosSmallLoop S Y2 (k + 1) rem term' (acc.add term')

def sinSmallLoop (S : Int) (Y2 : DIv) (k : ℕ) : ℕ → DIv → DIv → DIv
  | 0, _, acc => acc
  | rem + 1, term, acc =>
    let term' := (mul S term Y2).neg.divNat ((2 * k + 2) * (2 * k + 3))
    sinSmallLoop S Y2 (k + 1) rem term' (acc.add term')

def cosSmall (S : Int) (m : ℕ) (Y : DIv) : DIv :=
  let one := ofInt S 1
  let res := cosSmallLoop S (sq S Y) 0 m one one
  clampUnit S (res.widen 1)

def sinSmall (S : Int) (m : ℕ) (Y : DIv) : DIv :=
  let res := sinSmallLoop S (sq S Y) 0 m Y Y
  clampUnit S (res.widen 1)

def cosSin (S : Int) (piIv : DIv) (mc ms : ℕ) (A : DIv) : CIv :=
  let pih := piIv.divNat 2
  let k := (A.lo + A.hi + pih.lo) / (2 * pih.lo)
  let J := A.sub (pih.scale k)
  let bnd := (5 * S) / 4
  if -bnd ≤ J.lo && J.hi ≤ bnd then
    let c := cosSmall S mc J
    let s := sinSmall S ms J
    match k % 4 with
    | 0 => (c, s)
    | 1 => (s.neg, c)
    | 2 => (c.neg, s.neg)
    | _ => (s, c.neg)
  else
    (⟨-S, S⟩, ⟨-S, S⟩)

private lemma mem_cosSmallLoop {S : Int} (hS : 0 < S) {y : ℝ} {Y2 : DIv} (hY2 : Y2.Mem S (y * y)) :
    ∀ (rem k : ℕ) (term acc : DIv),
      term.Mem S ((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) →
      acc.Mem S (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * y ^ (2 * j) / ((2 * j).factorial : ℝ)) →
      (cosSmallLoop S Y2 k rem term acc).Mem S
        (∑ j ∈ Finset.range (k + rem + 1), (-1 : ℝ) ^ j * y ^ (2 * j) / ((2 * j).factorial : ℝ))
  | 0, k, term, acc, _, hacc => by simpa [cosSmallLoop] using hacc
  | rem + 1, k, term, acc, hterm, hacc => by
    unfold cosSmallLoop
    have hq : 0 < (2 * k + 1) * (2 * k + 2) := by positivity
    have hnext_val : -((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ) * (y * y)) /
        (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) =
        (-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
      have hfac : ((2 * (k + 1)).factorial : ℝ) =
          (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hp : y ^ (2 * (k + 1)) = y ^ (2 * k) * (y * y) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, _root_.sq]
      have hne1 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [hfac, hp, pow_succ]; field_simp
    have hterm' : ((mul S term Y2).neg.divNat ((2 * k + 1) * (2 * k + 2))).Mem S
        ((-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) := by
      rw [← hnext_val]
      exact mem_divNat hS (mem_neg (mem_mul hS hterm hY2)) hq
    have hacc' : (acc.add ((mul S term Y2).neg.divNat ((2 * k + 1) * (2 * k + 2)))).Mem S
        (∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * y ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact mem_add hacc hterm'
    have hih := mem_cosSmallLoop hS hY2 rem (k + 1) _ _ hterm' hacc'
    rwa [show k + 1 + rem + 1 = k + (rem + 1) + 1 by omega] at hih

private lemma mem_sinSmallLoop {S : Int} (hS : 0 < S) {y : ℝ} {Y2 : DIv} (hY2 : Y2.Mem S (y * y)) :
    ∀ (rem k : ℕ) (term acc : DIv),
      term.Mem S ((-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) →
      acc.Mem S (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) →
      (sinSmallLoop S Y2 k rem term acc).Mem S
        (∑ j ∈ Finset.range (k + rem + 1), (-1 : ℝ) ^ j * y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
  | 0, k, term, acc, _, hacc => by simpa [sinSmallLoop] using hacc
  | rem + 1, k, term, acc, hterm, hacc => by
    unfold sinSmallLoop
    have hq : 0 < (2 * k + 2) * (2 * k + 3) := by positivity
    have hnext_val : -((-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * (y * y)) /
        (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) =
        (-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by
      have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
          (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
        have h2 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [h2, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hp : y ^ (2 * (k + 1) + 1) = y ^ (2 * k + 1) * (y * y) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, _root_.sq]
      have hne1 : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [hfac, hp, pow_succ]; field_simp; ring
    have hterm' : ((mul S term Y2).neg.divNat ((2 * k + 2) * (2 * k + 3))).Mem S
        ((-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) := by
      rw [← hnext_val]
      exact mem_divNat hS (mem_neg (mem_mul hS hterm hY2)) hq
    have hacc' : (acc.add ((mul S term Y2).neg.divNat ((2 * k + 2) * (2 * k + 3)))).Mem S
        (∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact mem_add hacc hterm'
    have hih := mem_sinSmallLoop hS hY2 rem (k + 1) _ _ hterm' hacc'
    rwa [show k + 1 + rem + 1 = k + (rem + 1) + 1 by omega] at hih

private lemma cos_pi_half_mul_nat (n : ℕ) :
    Real.cos ((n : ℝ) * (Real.pi / 2)) =
      if n % 2 = 1 then 0 else (-1 : ℝ) ^ (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) % 2 ≠ 1 := by omega
    have h2 : (2 * k) / 2 = k := by omega
    simp only [h1, ite_false, h2]
    rw [show ((2 * k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by push_cast; ring, Real.cos_nat_mul_pi]
  · have h1 : (2 * k + 1) % 2 = 1 := by omega
    simp only [h1, ite_true]
    rw [show ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

lemma mem_cosSmall {S : Int} (hS : 0 < S) (m : ℕ) {y : ℝ} {Y : DIv}
    (hY : Y.Mem S y) (hy : |y| ≤ 5 / 4)
    (hrem : (5 / 4 : ℝ) ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) ≤ 1 / (S : ℝ)) :
    (cosSmall S m Y).Mem S (Real.cos y) := by
  have h1 : (ofInt S 1).Mem S ((-1 : ℝ) ^ 0 * y ^ (2 * 0) / ((2 * 0).factorial : ℝ)) := by
    simpa using mem_ofInt hS 1
  have h1s : (ofInt S 1).Mem S (∑ j ∈ Finset.range 1, (-1 : ℝ) ^ j * y ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    simpa using mem_ofInt hS 1
  have hloop := mem_cosSmallLoop hS (mem_sq hS hY) m 0 (ofInt S 1) (ofInt S 1) h1 h1s
  rw [zero_add] at hloop
  have htail := abs_cosTail_le (2 * m + 1) 0 y
  unfold cosTail at htail; rw [zero_add] at htail
  have hsum_eq : ∑ n ∈ Finset.range (2 * m + 2), Real.cos (0 + (n : ℝ) * (Real.pi / 2)) * y ^ n / (n.factorial : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * y ^ (2 * j) / ((2 * j).factorial : ℝ) := by
    clear htail hloop hrem
    induction m with
    | zero => simp [cos_pi_half_mul_nat, Finset.sum_range_succ]
    | succ k ih =>
      have h2 : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [zero_add, cos_pi_half_mul_nat]
      have hodd : (2 * k + 2 + 1) % 2 = 1 := by omega
      have hev : (2 * k + 2) % 2 ≠ 1 := by omega
      have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
      simp only [hodd, ite_true, zero_mul, zero_div, add_zero, hev, ite_false, hdiv]
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  rw [hsum_eq] at htail
  have herr : |y| ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) ≤ (1 : ℝ) / (S : ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (Nat.cast_nonneg _)).trans hrem
  unfold cosSmall
  exact mem_clampUnit hS (mem_widen hloop (htail.trans (by simpa using herr)))
    (Real.neg_one_le_cos y) (Real.cos_le_one y)

lemma mem_sinSmall {S : Int} (hS : 0 < S) (m : ℕ) {y : ℝ} {Y : DIv}
    (hY : Y.Mem S y) (hy : |y| ≤ 5 / 4)
    (hrem : (5 / 4 : ℝ) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) ≤ 1 / (S : ℝ)) :
    (sinSmall S m Y).Mem S (Real.sin y) := by
  have h1 : Y.Mem S ((-1 : ℝ) ^ 0 * y ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ)) := by simpa using hY
  have h1s : Y.Mem S (∑ j ∈ Finset.range 1, (-1 : ℝ) ^ j * y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
    simpa using hY
  have hloop := mem_sinSmallLoop hS (mem_sq hS hY) m 0 Y Y h1 h1s
  rw [zero_add] at hloop
  have htail := abs_cosTail_le (2 * m + 2) (-(Real.pi / 2)) y
  unfold cosTail at htail
  rw [show -(Real.pi / 2) + y = y - Real.pi / 2 by ring, Real.cos_sub_pi_div_two] at htail
  have hshift : ∀ n : ℕ, Real.cos (-(Real.pi / 2) + (n : ℝ) * (Real.pi / 2)) =
      if n = 0 then 0 else Real.cos (((n - 1 : ℕ) : ℝ) * (Real.pi / 2)) := by
    intro n; cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [show -(Real.pi / 2) + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * (Real.pi / 2) by push_cast; ring]
  have hsum_eq : ∑ n ∈ Finset.range (2 * m + 3), Real.cos (-(Real.pi / 2) + (n : ℝ) * (Real.pi / 2)) * y ^ n / (n.factorial : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * y ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
    clear htail hloop hrem
    induction m with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_zero, hshift, cos_pi_half_mul_nat]
      norm_num [Nat.factorial]
    | succ k ih =>
      have h2 : 2 * (k + 1) + 3 = (2 * k + 3) + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [hshift, Nat.succ_ne_zero, ite_false, cos_pi_half_mul_nat]
      have hodd : (2 * k + 3 + 1 - 1) % 2 = 1 := by omega
      have hev : (2 * k + 3 - 1) % 2 ≠ 1 := by omega
      have hdiv : (2 * k + 3 - 1) / 2 = k + 1 := by omega
      simp only [hodd, ite_true, zero_mul, zero_div, add_zero, hev, ite_false, hdiv]
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
  rw [hsum_eq] at htail
  have herr : |y| ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) ≤ (1 : ℝ) / (S : ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (Nat.cast_nonneg _)).trans hrem
  unfold sinSmall
  exact mem_clampUnit hS (mem_widen hloop (htail.trans (by simpa using herr)))
    (Real.neg_one_le_sin y) (Real.sin_le_one y)

private lemma cos_sin_add_int_pi_half (y : ℝ) (k : Int) :
    (Real.cos (y + (k : ℝ) * (Real.pi / 2)) =
      match k % 4 with | 0 => Real.cos y | 1 => -Real.sin y | 2 => -Real.cos y | _ => Real.sin y) ∧
    (Real.sin (y + (k : ℝ) * (Real.pi / 2)) =
      match k % 4 with | 0 => Real.sin y | 1 => Real.cos y | 2 => -Real.sin y | _ => -Real.cos y) := by
  have hk_eq : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
  have hmod_ge : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
  have hmod_lt : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
  have hper : ∀ z : ℝ, Real.cos (z + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2)) = Real.cos z ∧
      Real.sin (z + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2)) = Real.sin z := by
    intro z
    rw [show z + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2) = z + ((k / 4 : Int) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact ⟨Real.cos_add_int_mul_two_pi z (k / 4), Real.sin_add_int_mul_two_pi z (k / 4)⟩
  have hsplit : y + (k : ℝ) * (Real.pi / 2) =
      (y + ((k % 4 : Int) : ℝ) * (Real.pi / 2)) + ((4 * (k / 4) : Int) : ℝ) * (Real.pi / 2) := by
    have : (k : ℝ) = ((4 * (k / 4) : Int) : ℝ) + ((k % 4 : Int) : ℝ) := by exact_mod_cast hk_eq
    rw [this]; ring
  rw [hsplit, (hper _).1, (hper _).2]
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]; simp
  · rw [h1]; simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · rw [h2]; push_cast
    rw [show y + 2 * (Real.pi / 2) = y + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]; exact ⟨rfl, rfl⟩
  · rw [h3]; push_cast
    rw [show y + 3 * (Real.pi / 2) = (y + Real.pi) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi, neg_neg]
    exact ⟨rfl, rfl⟩

lemma mem_cosSin {S : Int} (hS : 0 < S) {piIv : DIv} (hpi : piIv.Mem S Real.pi) {mc ms : ℕ}
    (hrc : (5 / 4 : ℝ) ^ (2 * mc + 2) / ((2 * mc + 2).factorial : ℝ) ≤ 1 / (S : ℝ))
    (hrs : (5 / 4 : ℝ) ^ (2 * ms + 3) / ((2 * ms + 3).factorial : ℝ) ≤ 1 / (S : ℝ))
    {x : ℝ} {A : DIv} (hA : A.Mem S x) :
    (cosSin S piIv mc ms A).Mem S (Real.cos x) (Real.sin x) := by
  unfold CIv.Mem cosSin; dsimp only
  set pih := piIv.divNat 2
  set k := (A.lo + A.hi + pih.lo) / (2 * pih.lo)
  set J := A.sub (pih.scale k)
  set bnd := (5 * S) / 4
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  split_ifs with hcond
  · have hpih : pih.Mem S (Real.pi / 2) := by
      have := mem_divNat hS hpi (q := 2) (by decide); simpa using this
    have hJ : J.Mem S (x - (k : ℝ) * (Real.pi / 2)) := mem_sub hA (mem_scale k hpih)
    have hb : -bnd ≤ J.lo ∧ J.hi ≤ bnd := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
    have hbnd_le : (bnd : ℝ) / (S : ℝ) ≤ 5 / 4 := by
      have hm := Int.mul_ediv_add_emod (5 * S) 4
      have hnn := Int.emod_nonneg (5 * S) (by decide : (4 : Int) ≠ 0)
      have hle : bnd * 4 ≤ 5 * S := by dsimp only [bnd]; nlinarith
      rw [div_le_div_iff₀ hSR (by norm_num : (0 : ℝ) < 4)]
      exact_mod_cast hle
    have hy_abs : |x - (k : ℝ) * (Real.pi / 2)| ≤ 5 / 4 := by
      rw [abs_le]
      have h1 : -(5 / 4 : ℝ) ≤ (J.lo : ℝ) / (S : ℝ) := by
        have hlo1 : ((-bnd : Int) : ℝ) / (S : ℝ) ≤ (J.lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hSR.le
        push_cast at hlo1; rw [neg_div] at hlo1; linarith
      have h2 : (J.hi : ℝ) / (S : ℝ) ≤ 5 / 4 :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hb.2) hSR.le).trans hbnd_le
      exact ⟨h1.trans hJ.1, hJ.2.trans h2⟩
    have hc := mem_cosSmall hS mc hJ hy_abs hrc
    have hs := mem_sinSmall hS ms hJ hy_abs hrs
    have hrot := cos_sin_add_int_pi_half (x - (k : ℝ) * (Real.pi / 2)) k
    rw [show (x - (k : ℝ) * (Real.pi / 2)) + (k : ℝ) * (Real.pi / 2) = x by ring] at hrot
    have hmod_ge : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    have hmod_lt : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0] at hrot ⊢; exact ⟨hrot.1.symm ▸ hc, hrot.2.symm ▸ hs⟩
    · rw [h1] at hrot ⊢; exact ⟨hrot.1.symm ▸ mem_neg hs, hrot.2.symm ▸ hc⟩
    · rw [h2] at hrot ⊢; exact ⟨hrot.1.symm ▸ mem_neg hc, hrot.2.symm ▸ mem_neg hs⟩
    · rw [h3] at hrot ⊢; exact ⟨hrot.1.symm ▸ hs, hrot.2.symm ▸ mem_neg hc⟩
  · have hneg1 : ((-S : Int) : ℝ) / (S : ℝ) = -1 := by push_cast; rw [neg_div, div_self hSR.ne']
    have hpos1 : (S : ℝ) / (S : ℝ) = 1 := div_self hSR.ne'
    exact ⟨⟨by rw [hneg1]; exact Real.neg_one_le_cos x, by rw [hpos1]; exact Real.cos_le_one x⟩,
           ⟨by rw [hneg1]; exact Real.neg_one_le_sin x, by rw [hpos1]; exact Real.sin_le_one x⟩⟩

lemma rem_cos48 : (5 / 4 : ℝ) ^ (2 * 9 + 2) / ((2 * 9 + 2).factorial : ℝ) ≤ 1 / (S48 : ℝ) := by
  unfold S48; norm_num [Nat.factorial]
lemma rem_sin48 : (5 / 4 : ℝ) ^ (2 * 8 + 3) / ((2 * 8 + 3).factorial : ℝ) ≤ 1 / (S48 : ℝ) := by
  unfold S48; norm_num [Nat.factorial]
lemma rem_cos108 : (5 / 4 : ℝ) ^ (2 * 18 + 2) / ((2 * 18 + 2).factorial : ℝ) ≤ 1 / (S108 : ℝ) := by
  unfold S108 scale108; norm_num [Nat.factorial]
lemma rem_sin108 : (5 / 4 : ℝ) ^ (2 * 17 + 3) / ((2 * 17 + 3).factorial : ℝ) ≤ 1 / (S108 : ℝ) := by
  unfold S108 scale108; norm_num [Nat.factorial]

def cosSin48 (A : DIv) : CIv := cosSin S48 piIv48 9 8 A
def cosSin108 (A : DIv) : CIv := cosSin S108 piIv108 18 17 A

lemma mem_cosSin48 {x : ℝ} {A : DIv} (hA : A.Mem S48 x) : (cosSin48 A).Mem S48 (Real.cos x) (Real.sin x) :=
  mem_cosSin S48_pos mem_piIv48 rem_cos48 rem_sin48 hA

lemma mem_cosSin108 {x : ℝ} {A : DIv} (hA : A.Mem S108 x) : (cosSin108 A).Mem S108 (Real.cos x) (Real.sin x) :=
  mem_cosSin S108_pos mem_piIv108 rem_cos108 rem_sin108 hA

def cadd (Z₁ Z₂ : CIv) : CIv := (Z₁.1.add Z₂.1, Z₁.2.add Z₂.2)
def csub (Z₁ Z₂ : CIv) : CIv := (Z₁.1.sub Z₂.1, Z₁.2.sub Z₂.2)
def cmul (S : Int) (Z₁ Z₂ : CIv) : CIv :=
  ((mul S Z₁.1 Z₂.1).sub (mul S Z₁.2 Z₂.2), (mul S Z₁.1 Z₂.2).add (mul S Z₁.2 Z₂.1))

lemma mem_cadd {S : Int} {a₁ b₁ a₂ b₂ : ℝ} {Z₁ Z₂ : CIv}
    (h1 : Z₁.Mem S a₁ b₁) (h2 : Z₂.Mem S a₂ b₂) :
    (cadd Z₁ Z₂).Mem S (a₁ + a₂) (b₁ + b₂) :=
  ⟨mem_add h1.1 h2.1, mem_add h1.2 h2.2⟩

lemma mem_csub {S : Int} {a₁ b₁ a₂ b₂ : ℝ} {Z₁ Z₂ : CIv}
    (h1 : Z₁.Mem S a₁ b₁) (h2 : Z₂.Mem S a₂ b₂) :
    (csub Z₁ Z₂).Mem S (a₁ - a₂) (b₁ - b₂) :=
  ⟨mem_sub h1.1 h2.1, mem_sub h1.2 h2.2⟩

lemma mem_cmul {S : Int} (hS : 0 < S) {a₁ b₁ a₂ b₂ : ℝ} {Z₁ Z₂ : CIv}
    (h1 : Z₁.Mem S a₁ b₁) (h2 : Z₂.Mem S a₂ b₂) :
    (cmul S Z₁ Z₂).Mem S (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) :=
  ⟨mem_sub (mem_mul hS h1.1 h2.1) (mem_mul hS h1.2 h2.2),
   mem_add (mem_mul hS h1.1 h2.2) (mem_mul hS h1.2 h2.1)⟩

def evalPoly (S : Int) (u : DIv) : List DIv → DIv
  | [] => ofInt S 0
  | c :: cs => c.add (mul S u (evalPoly S u cs))

lemma mem_evalPoly {S : Int} (hS : 0 < S) {u : ℝ} {U : DIv} (hU : U.Mem S u) :
    ∀ (cs : List DIv) (rs : List ℝ) (hlen : cs.length = rs.length),
      (∀ i (hi : i < cs.length), (cs[i]).Mem S (rs[i]'(hlen ▸ hi))) →
      (evalPoly S U cs).Mem S (∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i)
  | [], [], _, _ => by simpa [evalPoly] using mem_ofInt hS 0
  | c :: cs, r :: rs, hlen, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hc : c.Mem S r := hmem 0 (by simp)
    have hrest := mem_evalPoly hS hU cs rs hlen (fun i hi => hmem (i + 1) (by simpa using hi))
    have hsum : ∑ i ∈ Finset.range (rs.length + 1), ((r :: rs).getD i 0) * u ^ i =
        r + u * ∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
    rw [List.length_cons, hsum]
    exact mem_add hc (mem_mul hS hU hrest)

def siMaclaurinLoop (S : Int) (V2 : DIv) (j : ℕ) : ℕ → DIv → DIv → DIv × DIv
  | 0, term, acc => (term, acc)
  | rem + 1, term, acc =>
    let term' := (mul S term V2).neg.divNat ((2 * j) * (2 * j + 1))
    siMaclaurinLoop S V2 (j + 1) rem term' (acc.add (term'.divNat (2 * j + 1)))

def siMaclaurin (S : Int) (terms : ℕ) (V : DIv) : DIv :=
  let V2 := sq S V
  let (lastTerm, acc) := siMaclaurinLoop S V2 1 (terms - 1) V V
  let remIv := (mul S ⟨0, lastTerm.absHi⟩ ⟨0, V2.hi⟩).divNat ((2 * terms) * (2 * terms + 1) * (2 * terms + 1))
  acc.widen remIv.hi

end DIv


def DyadicVec (α : Type) : ℕ → Type
  | 0 => α
  | n + 1 => DyadicVec α n × DyadicVec α n

namespace DyadicVec

def getLSB {α : Type} : (n : ℕ) → DyadicVec α n → ℕ → α
  | 0, a, _ => a
  | n + 1, (l, r), k => if k % 2 = 0 then getLSB n l (k / 2) else getLSB n r (k / 2)

def getMSB {α : Type} : (n : ℕ) → DyadicVec α n → ℕ → α
  | 0, a, _ => a
  | n + 1, (l, r), m => if m < 2 ^ n then getMSB n l m else getMSB n r (m - 2 ^ n)

def ofFnLSB {α : Type} : (n : ℕ) → (ℕ → α) → DyadicVec α n
  | 0, f => f 0
  | n + 1, f => (ofFnLSB n (fun k => f (2 * k)), ofFnLSB n (fun k => f (2 * k + 1)))

def ofFnMSB {α : Type} : (n : ℕ) → (ℕ → α) → DyadicVec α n
  | 0, f => f 0
  | n + 1, f => (ofFnMSB n f, ofFnMSB n (fun m => f (m + 2 ^ n)))

lemma getLSB_ofFnLSB {α : Type} : ∀ (n : ℕ) (f : ℕ → α) (k : ℕ), k < 2 ^ n →
    getLSB n (ofFnLSB n f) k = f k
  | 0, f, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | n + 1, f, k, hk => by
    simp only [ofFnLSB, getLSB]
    split_ifs with hmod
    · rw [getLSB_ofFnLSB n _ (k / 2) (by omega), show 2 * (k / 2) = k by omega]
    · rw [getLSB_ofFnLSB n _ (k / 2) (by omega), show 2 * (k / 2) + 1 = k by omega]

lemma getMSB_ofFnMSB {α : Type} : ∀ (n : ℕ) (f : ℕ → α) (m : ℕ), m < 2 ^ n →
    getMSB n (ofFnMSB n f) m = f m
  | 0, f, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | n + 1, f, m, hm => by
    simp only [ofFnMSB, getMSB]
    split_ifs with hlt
    · exact getMSB_ofFnMSB n f m hlt
    · rw [getMSB_ofFnMSB n _ (m - 2 ^ n) (by omega), show m - 2 ^ n + 2 ^ n = m by omega]

def zip3 {α β γ δ : Type} (g : α → β → γ → δ) :
    (n : ℕ) → DyadicVec α n → DyadicVec β n → DyadicVec γ n → DyadicVec δ n
  | 0, a, b, c => g a b c
  | n + 1, (l1, r1), (l2, r2), (l3, r3) =>
    (zip3 g n l1 l2 l3, zip3 g n r1 r2 r3)

lemma getMSB_zip3 {α β γ δ : Type} (g : α → β → γ → δ) :
    ∀ (n : ℕ) (t1 : DyadicVec α n) (t2 : DyadicVec β n) (t3 : DyadicVec γ n) (m : ℕ),
      getMSB n (zip3 g n t1 t2 t3) m = g (getMSB n t1 m) (getMSB n t2 m) (getMSB n t3 m)
  | 0, _, _, _, _ => rfl
  | n + 1, (l1, r1), (l2, r2), (l3, r3), m => by
    simp only [zip3, getMSB]
    split_ifs <;> exact getMSB_zip3 g n _ _ _ _

def TwiddleStack : ℕ → Type
  | 0 => PUnit
  | n + 1 => DyadicVec CIv n × TwiddleStack n

def mkTwiddleStack (e2pi : ℕ → ℕ → CIv) : (n : ℕ) → TwiddleStack n
  | 0 => PUnit.unit
  | n + 1 => (ofFnMSB n (fun m => e2pi m (2 ^ (n + 1))), mkTwiddleStack e2pi n)

def fft (S : Int) : (n : ℕ) → DyadicVec CIv n → TwiddleStack n → DyadicVec CIv n
  | 0, z, _ => z
  | n + 1, (even, odd), (tw, prev) =>
    let E := fft S n even prev
    let O := fft S n odd prev
    let lo := zip3 (fun e o w => DIv.cadd e (DIv.cmul S w o)) n E O tw
    let hi := zip3 (fun e o w => DIv.csub e (DIv.cmul S w o)) n E O tw
    (lo, hi)

theorem mem_fft {S : Int} (hS : 0 < S) {e2pi : ℕ → ℕ → CIv}
    (he2pi : ∀ m N, 0 < N →
      (e2pi m N).Mem S (Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)))
                       (Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)))) :
    ∀ (n : ℕ) (inp : DyadicVec CIv n) (re im : ℕ → ℝ),
      (∀ k < 2 ^ n, (getLSB n inp k).Mem S (re k) (im k)) →
      ∀ m < 2 ^ n,
        (getMSB n (fft S n inp (mkTwiddleStack e2pi n)) m).Mem S
          (∑ k ∈ Finset.range (2 ^ n),
            (re k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
             im k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))
          (∑ k ∈ Finset.range (2 ^ n),
            (re k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
             im k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))
  | 0, z, re, im, hinp, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [fft, mkTwiddleStack, getMSB, getLSB] using hinp 0 (by omega)
  | n + 1, (even, odd), re, im, hinp, m, hm => by
    have hE_inp : ∀ k < 2 ^ n, (getLSB n even k).Mem S (re (2 * k)) (im (2 * k)) := by
      intro k hk
      have h := hinp (2 * k) (by omega)
      simpa [getLSB, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)] using h
    have hO_inp : ∀ k < 2 ^ n, (getLSB n odd k).Mem S (re (2 * k + 1)) (im (2 * k + 1)) := by
      intro k hk
      have h := hinp (2 * k + 1) (by omega)
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simpa [getLSB, hmod, hdiv] using h
    have hsplit : ∀ (f : ℕ → ℝ),
        ∑ j ∈ Finset.range (2 ^ (n + 1)), f j =
          (∑ k ∈ Finset.range (2 ^ n), f (2 * k)) + (∑ k ∈ Finset.range (2 ^ n), f (2 * k + 1)) := by
      intro f
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      rw [h2]
      clear hinp hE_inp hO_inp hm
      induction (2 ^ n) with
      | zero => simp
      | succ p ih =>
        rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    simp only [fft, mkTwiddleStack, getMSB]
    have hNpos : 0 < 2 ^ (n + 1) := by positivity
    have hN2 : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by push_cast [pow_succ']; ring
    have h2n_ne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    split_ifs with hlt
    · rw [getMSB_zip3, getMSB_ofFnMSB n _ m hlt]
      have hE := mem_fft hS he2pi n even (fun k => re (2 * k)) (fun k => im (2 * k)) hE_inp m hlt
      have hO := mem_fft hS he2pi n odd (fun k => re (2 * k + 1)) (fun k => im (2 * k + 1)) hO_inp m hlt
      have hW := he2pi m (2 ^ (n + 1)) hNpos
      have hcomb := DIv.mem_cadd hE (DIv.mem_cmul hS hW hO)
      have hre_eq :
          (∑ k ∈ Finset.range (2 ^ n),
            (re (2 * k) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
             im (2 * k) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) +
          (Real.cos (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) -
           Real.sin (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) -
             im k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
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
          (Real.cos (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) +
           Real.sin (2 * Real.pi * (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) +
             im k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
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
      rw [getMSB_zip3, getMSB_ofFnMSB n _ (m - 2 ^ n) hm']
      have hE := mem_fft hS he2pi n even (fun k => re (2 * k)) (fun k => im (2 * k)) hE_inp (m - 2 ^ n) hm'
      have hO := mem_fft hS he2pi n odd (fun k => re (2 * k + 1)) (fun k => im (2 * k + 1)) hO_inp (m - 2 ^ n) hm'
      have hW := he2pi (m - 2 ^ n) (2 ^ (n + 1)) hNpos
      have hcomb := DIv.mem_csub hE (DIv.mem_cmul hS hW hO)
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
          (Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) -
           Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) -
             im k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro k _; rw [(hev_trig k).1, (hev_trig k).2]
        · apply Finset.sum_congr rfl; intro k _
          rw [(hodd_trig k).1, (hodd_trig k).2, Real.cos_add, Real.sin_add]; ring
      have him_eq :
          (∑ k ∈ Finset.range (2 ^ n),
            (re (2 * k) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
             im (2 * k) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) -
          (Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
               im (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)))) +
           Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (2 ^ n),
              (re (2 * k + 1) * Real.cos (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
               im (2 * k + 1) * Real.sin (2 * Real.pi * ((m - 2 ^ n : ℕ) : ℝ) * (k : ℝ) / ((2 ^ n : ℕ) : ℝ))))) =
          ∑ k ∈ Finset.range (2 ^ (n + 1)),
            (re k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) +
             im k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ))) := by
        rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro k _; rw [(hev_trig k).1, (hev_trig k).2]
        · apply Finset.sum_congr rfl; intro k _
          rw [(hodd_trig k).1, (hodd_trig k).2, Real.cos_add, Real.sin_add]; ring
      exact ⟨hre_eq ▸ hcomb.1, him_eq ▸ hcomb.2⟩

end DyadicVec

end ErdosC97a
