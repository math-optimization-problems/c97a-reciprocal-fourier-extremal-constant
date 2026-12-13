module

public import C97a.CertLoCore
public import C97a.CertHi
public import C97a.TailBoundA
public import C97a.CertLo0
public import C97a.CertLo1
public import C97a.CertLo2
public import C97a.CertLo3
public import C97a.CertLo4
public import C97a.CertLo5
public import C97a.CertLo6
public import C97a.CertLo7
public import C97a.CertLo8
public import C97a.CertLo9
public import C97a.CertLo10
public import C97a.CertLo11
public import C97a.CertLo12
public import C97a.CertLo13
public import C97a.CertLo14
public import C97a.CertLo15

@[expose] public section

open Real Finset MeasureTheory

namespace ErdosC97a

private abbrev LoGoal (m : ℕ) : Prop :=
  ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
    (∀ k : Fin certK, ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64 ≠ c97aCert.y k) →
    |c97aCert.hTotal (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64)| ≤ B_bound

private lemma lo_blk {b : ℕ} (hb : b < 80) (hc : checkLoBlock4 b = true)
    {m : ℕ} (h1 : 4 * b ≤ m) (h2 : m < 4 * b + 4) : LoGoal m :=
  abs_hTotal_le_B_of_checkLoBlock4 hb hc m h1 h2

private lemma lo_split (b : ℕ) {a c : ℕ}
    (hl : ∀ {m}, a ≤ m → m < b → LoGoal m)
    (hr : ∀ {m}, b ≤ m → m < c → LoGoal m)
    {m : ℕ} (h1 : a ≤ m) (h2 : m < c) : LoGoal m :=
  if hm : m < b then hl h1 hm else hr (Nat.le_of_not_lt hm) h2

private lemma loGroup_0 {m : ℕ} (h1 : 0 ≤ m) (h2 : m < 80) : LoGoal m :=
  (lo_split 40
    (lo_split 20
      (lo_split 8
        (lo_split 4
          (lo_blk (by decide) loBlock_0)
          (lo_blk (by decide) loBlock_1))
        (lo_split 12
          (lo_blk (by decide) loBlock_2)
          (lo_split 16
            (lo_blk (by decide) loBlock_3)
            (lo_blk (by decide) loBlock_4))))
      (lo_split 28
        (lo_split 24
          (lo_blk (by decide) loBlock_5)
          (lo_blk (by decide) loBlock_6))
        (lo_split 32
          (lo_blk (by decide) loBlock_7)
          (lo_split 36
            (lo_blk (by decide) loBlock_8)
            (lo_blk (by decide) loBlock_9)))))
    (lo_split 60
      (lo_split 48
        (lo_split 44
          (lo_blk (by decide) loBlock_10)
          (lo_blk (by decide) loBlock_11))
        (lo_split 52
          (lo_blk (by decide) loBlock_12)
          (lo_split 56
            (lo_blk (by decide) loBlock_13)
            (lo_blk (by decide) loBlock_14))))
      (lo_split 68
        (lo_split 64
          (lo_blk (by decide) loBlock_15)
          (lo_blk (by decide) loBlock_16))
        (lo_split 72
          (lo_blk (by decide) loBlock_17)
          (lo_split 76
            (lo_blk (by decide) loBlock_18)
            (lo_blk (by decide) loBlock_19)))))) h1 h2

private lemma loGroup_1 {m : ℕ} (h1 : 80 ≤ m) (h2 : m < 160) : LoGoal m :=
  (lo_split 120
    (lo_split 100
      (lo_split 88
        (lo_split 84
          (lo_blk (by decide) loBlock_20)
          (lo_blk (by decide) loBlock_21))
        (lo_split 92
          (lo_blk (by decide) loBlock_22)
          (lo_split 96
            (lo_blk (by decide) loBlock_23)
            (lo_blk (by decide) loBlock_24))))
      (lo_split 108
        (lo_split 104
          (lo_blk (by decide) loBlock_25)
          (lo_blk (by decide) loBlock_26))
        (lo_split 112
          (lo_blk (by decide) loBlock_27)
          (lo_split 116
            (lo_blk (by decide) loBlock_28)
            (lo_blk (by decide) loBlock_29)))))
    (lo_split 140
      (lo_split 128
        (lo_split 124
          (lo_blk (by decide) loBlock_30)
          (lo_blk (by decide) loBlock_31))
        (lo_split 132
          (lo_blk (by decide) loBlock_32)
          (lo_split 136
            (lo_blk (by decide) loBlock_33)
            (lo_blk (by decide) loBlock_34))))
      (lo_split 148
        (lo_split 144
          (lo_blk (by decide) loBlock_35)
          (lo_blk (by decide) loBlock_36))
        (lo_split 152
          (lo_blk (by decide) loBlock_37)
          (lo_split 156
            (lo_blk (by decide) loBlock_38)
            (lo_blk (by decide) loBlock_39)))))) h1 h2

private lemma loGroup_2 {m : ℕ} (h1 : 160 ≤ m) (h2 : m < 240) : LoGoal m :=
  (lo_split 200
    (lo_split 180
      (lo_split 168
        (lo_split 164
          (lo_blk (by decide) loBlock_40)
          (lo_blk (by decide) loBlock_41))
        (lo_split 172
          (lo_blk (by decide) loBlock_42)
          (lo_split 176
            (lo_blk (by decide) loBlock_43)
            (lo_blk (by decide) loBlock_44))))
      (lo_split 188
        (lo_split 184
          (lo_blk (by decide) loBlock_45)
          (lo_blk (by decide) loBlock_46))
        (lo_split 192
          (lo_blk (by decide) loBlock_47)
          (lo_split 196
            (lo_blk (by decide) loBlock_48)
            (lo_blk (by decide) loBlock_49)))))
    (lo_split 220
      (lo_split 208
        (lo_split 204
          (lo_blk (by decide) loBlock_50)
          (lo_blk (by decide) loBlock_51))
        (lo_split 212
          (lo_blk (by decide) loBlock_52)
          (lo_split 216
            (lo_blk (by decide) loBlock_53)
            (lo_blk (by decide) loBlock_54))))
      (lo_split 228
        (lo_split 224
          (lo_blk (by decide) loBlock_55)
          (lo_blk (by decide) loBlock_56))
        (lo_split 232
          (lo_blk (by decide) loBlock_57)
          (lo_split 236
            (lo_blk (by decide) loBlock_58)
            (lo_blk (by decide) loBlock_59)))))) h1 h2

private lemma loGroup_3 {m : ℕ} (h1 : 240 ≤ m) (h2 : m < 320) : LoGoal m :=
  (lo_split 280
    (lo_split 260
      (lo_split 248
        (lo_split 244
          (lo_blk (by decide) loBlock_60)
          (lo_blk (by decide) loBlock_61))
        (lo_split 252
          (lo_blk (by decide) loBlock_62)
          (lo_split 256
            (lo_blk (by decide) loBlock_63)
            (lo_blk (by decide) loBlock_64))))
      (lo_split 268
        (lo_split 264
          (lo_blk (by decide) loBlock_65)
          (lo_blk (by decide) loBlock_66))
        (lo_split 272
          (lo_blk (by decide) loBlock_67)
          (lo_split 276
            (lo_blk (by decide) loBlock_68)
            (lo_blk (by decide) loBlock_69)))))
    (lo_split 300
      (lo_split 288
        (lo_split 284
          (lo_blk (by decide) loBlock_70)
          (lo_blk (by decide) loBlock_71))
        (lo_split 292
          (lo_blk (by decide) loBlock_72)
          (lo_split 296
            (lo_blk (by decide) loBlock_73)
            (lo_blk (by decide) loBlock_74))))
      (lo_split 308
        (lo_split 304
          (lo_blk (by decide) loBlock_75)
          (lo_blk (by decide) loBlock_76))
        (lo_split 312
          (lo_blk (by decide) loBlock_77)
          (lo_split 316
            (lo_blk (by decide) loBlock_78)
            (lo_blk (by decide) loBlock_79)))))) h1 h2

private lemma loRange_all (m : ℕ) (h1 : 0 ≤ m) (h2 : m < 320) : LoGoal m :=
  (lo_split 160
    (lo_split 80 loGroup_0 loGroup_1)
    (lo_split 240 loGroup_2 loGroup_3)) h1 h2

theorem abs_hTotal_le_B_on_0_10 {x : ℝ} (hx1 : 0 ≤ x) (hx2 : x ≤ 10)
    (hne : ∀ k : Fin certK, x ≠ c97aCert.y k) :
    |c97aCert.hTotal x| ≤ B_bound := by
  let m : ℕ := min 319 (Nat.floor (32 * x))
  have hm1 : 0 ≤ m := Nat.zero_le _
  have hm2 : m < 320 := lt_of_le_of_lt (min_le_left _ _) (by decide)
  have hm_lo : (m : ℝ) ≤ 32 * x := by
    dsimp only [m]
    by_cases h : Nat.floor (32 * x) ≤ 319
    · rw [min_eq_right h]; exact Nat.floor_le (by linarith)
    · rw [min_eq_left (by omega : 319 ≤ Nat.floor (32 * x))]
      have hge : 320 ≤ Nat.floor (32 * x) := by omega
      have h1 : (320 : ℝ) ≤ 32 * x := (Nat.le_floor_iff (by linarith)).mp hge
      push_cast; linarith
  have hm_hi : 32 * x ≤ (m : ℝ) + 1 := by
    dsimp only [m]
    by_cases h : Nat.floor (32 * x) ≤ 319
    · rw [min_eq_right h]; exact (Nat.lt_floor_add_one (32 * x)).le
    · rw [min_eq_left (by omega : 319 ≤ Nat.floor (32 * x))]; push_cast; linarith
  let u : ℝ := 64 * x - ((2 * m + 1 : ℕ) : ℝ)
  have hu1 : -1 ≤ u := by dsimp only [u]; push_cast; linarith
  have hu2 : u ≤ 1 := by dsimp only [u]; push_cast; linarith
  have hx_eq : x = ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64 := by dsimp only [u]; push_cast; ring
  rw [hx_eq] at hne ⊢
  exact (loRange_all m hm1 hm2) u hu1 hu2 hne

lemma c97aCert_hTotal_even (x : ℝ) : c97aCert.hTotal (-x) = c97aCert.hTotal x := by
  unfold DualCert.hTotal DualCert.hStep
  simp only [abs_neg]
  congr 1
  apply integral_congr_ae; filter_upwards with t
  rw [show 2 * Real.pi * (-x) * t = -(2 * Real.pi * x * t) by ring, Real.cos_neg]

theorem c97a_hTotal_ae_le_B : ∀ᵐ x ∂volume, |c97aCert.hTotal x| ≤ B_bound := by
  let S : Set ℝ := (Set.range c97aCert.y) ∪ (Set.range (fun k => -c97aCert.y k))
  have hS_fin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hS_ae : Sᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact hS_fin.measure_zero volume
  filter_upwards [hS_ae] with x hx
  have hne_abs : ∀ k : Fin certK, |x| ≠ c97aCert.y k := by
    intro k heq
    apply hx
    rcases le_total 0 x with h0 | h0
    · left; refine ⟨k, ?_⟩; rw [abs_of_nonneg h0] at heq; exact heq.symm
    · right; refine ⟨k, ?_⟩; rw [abs_of_nonpos h0] at heq; linarith
  have h_abs_eq : c97aCert.hTotal x = c97aCert.hTotal |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, c97aCert_hTotal_even]
  rw [h_abs_eq]
  by_cases h10 : |x| ≤ 10
  · exact abs_hTotal_le_B_on_0_10 (abs_nonneg x) h10 hne_abs
  · by_cases h64 : |x| ≤ 64
    · exact abs_hTotal_le_B_on_10_64 (le_of_not_ge h10) h64
    · exact abs_hTotal_le_B_of_ge_64 (le_of_not_ge h64)

end ErdosC97a
