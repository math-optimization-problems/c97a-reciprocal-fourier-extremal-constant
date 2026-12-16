module

public import C97a.CellCore
import C97a.NgSiTables


@[expose] public section

open Real Finset

namespace ErdosC97a

def certDP64 : Int := 156250000000
def jumpMkArr : Array ℕ := #[21, 36, 50, 64, 78, 89, 96, 102, 111, 119, 125, 130, 136, 142]


lemma jumpMk_bounds :
    ∀ k : Fin certK,
      let mk := jumpMkArr.getD k.val 0
      mk < 320 ∧
      2 * (mk : Int) * certDP64 < yNumArr.getD k.val 0 ∧
      yNumArr.getD k.val 0 < (2 * (mk : Int) + 2) * certDP64 := by decide

lemma jumpMk_lt_320 (k : Fin certK) : jumpMkArr.getD k.val 0 < 320 := (jumpMk_bounds k).1

def Delta108 : DIv := fdivNat (fscale 3 DIv.piIv108) 4

lemma mem_Delta108 : Delta108.Mem S108 (3 * Real.pi / 4) := by
  unfold Delta108; rw [fdivNat_eq, fscale_eq]
  simpa using DIv.mem_divNat S108_pos (DIv.mem_scale 3 DIv.mem_piIv108) (by decide : 0 < 4)

def buildDPowFac108 : ℕ → ℕ → DIv → ℕ → Array DIv → Array DIv
  | 0, _, _, _, acc => acc
  | rem + 1, j, curPow, curFac, acc =>
    let curFac' := if j = 0 then 1 else curFac * j
    let curPow' := if j = 0 then ⟨S108, S108⟩ else fmul S108 curPow Delta108
    buildDPowFac108 rem (j + 1) curPow' curFac' (acc.push (fdivNat curPow' curFac'))

def dPowFac108Arr : Array DIv := buildDPowFac108 26 0 ⟨S108, S108⟩ 1 #[]

def siRemOne108 : DIv := fdivNat (dPowFac108Arr.getD 25 ⟨0, 0⟩) 25

private lemma mem_buildDPowFac108 :
    ∀ (rem j : ℕ) (curPow : DIv) (curFac : ℕ) (acc : Array DIv),
      acc.size = j →
      (j > 0 → curPow.Mem S108 ((3 * Real.pi / 4) ^ (j - 1)) ∧ curFac = (j - 1).factorial) →
      (∀ i < j, (acc.getD i ⟨0, 0⟩).Mem S108 ((3 * Real.pi / 4) ^ i / (i.factorial : ℝ))) →
      let out := buildDPowFac108 rem j curPow curFac acc
      out.size = j + rem ∧
      ∀ i < j + rem, (out.getD i ⟨0, 0⟩).Mem S108 ((3 * Real.pi / 4) ^ i / (i.factorial : ℝ))
  | 0, j, _, _, acc, hsz, _, hacc => by
    simp only [buildDPowFac108, Nat.add_zero]
    exact ⟨hsz, hacc⟩
  | rem + 1, j, curPow, curFac, acc, hsz, hcur, hacc => by
    set curFac' := if j = 0 then 1 else curFac * j
    set curPow' := if j = 0 then ⟨S108, S108⟩ else fmul S108 curPow Delta108
    have hpow' : curPow'.Mem S108 ((3 * Real.pi / 4) ^ j) := by
      dsimp only [curPow']
      split_ifs with h0
      · subst h0; simpa [DIv.ofInt] using DIv.mem_ofInt S108_pos 1
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hk := (hcur (Nat.succ_pos k)).1
        simp only [Nat.succ_sub_one] at hk
        rw [fmul_eq, pow_succ]
        exact DIv.mem_mul S108_pos hk mem_Delta108
    have hfac' : curFac' = j.factorial := by
      dsimp only [curFac']
      split_ifs with h0
      · subst h0; rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hk := (hcur (Nat.succ_pos k)).2
        simp only [Nat.succ_sub_one] at hk
        rw [hk, Nat.factorial_succ, mul_comm]
    have hnew : (fdivNat curPow' curFac').Mem S108 ((3 * Real.pi / 4) ^ j / (j.factorial : ℝ)) := by
      rw [fdivNat_eq, hfac']
      exact DIv.mem_divNat S108_pos hpow' (Nat.factorial_pos j)
    have hacc' : ∀ i < j + 1, ((acc.push (fdivNat curPow' curFac')).getD i ⟨0, 0⟩).Mem S108
        ((3 * Real.pi / 4) ^ i / (i.factorial : ℝ)) := by
      intro i hi
      have hlt : i < (acc.push (fdivNat curPow' curFac')).size := by simp [hsz]; omega
      by_cases h1 : i < acc.size
      · have hp := hacc i (by omega)
        have hne : i ≠ acc.size := by omega
        have hget : (acc.push (fdivNat curPow' curFac')).getD i ⟨0, 0⟩ = acc.getD i ⟨0, 0⟩ := by
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hne, ↓reduceIte]
        rw [hget]; exact hp
      · have heq : i = acc.size := by simp [hsz] at hlt; omega
        subst heq
        have hidx : (acc.push (fdivNat curPow' curFac')).getD acc.size ⟨0, 0⟩ = fdivNat curPow' curFac' := by
          simp [Array.getD]
        rw [hidx, hsz]; exact hnew
    have hih := mem_buildDPowFac108 rem (j + 1) curPow' curFac' (acc.push (fdivNat curPow' curFac'))
      (by simp [hsz]) (fun _ => by simpa using ⟨hpow', hfac'⟩) hacc'
    dsimp only [buildDPowFac108]
    exact ⟨by rw [hih.1]; omega, fun i hi => hih.2 i (by omega)⟩

lemma dPowFac108Arr_spec :
    dPowFac108Arr.size = 26 ∧
    ∀ j < 26, (dPowFac108Arr.getD j ⟨0, 0⟩).Mem S108 ((3 * Real.pi / 4) ^ j / (j.factorial : ℝ)) :=
  mem_buildDPowFac108 26 0 ⟨S108, S108⟩ 1 #[] rfl (fun h => by omega) (fun _ h => by omega)

lemma mem_siRemOne108 :
    siRemOne108.Mem S108 ((3 * Real.pi / 4) ^ 25 / (((25 : ℕ).factorial : ℝ) * ((25 : ℕ) : ℝ))) := by
  unfold siRemOne108; rw [fdivNat_eq]
  have h := DIv.mem_divNat S108_pos (dPowFac108Arr_spec.2 25 (by decide)) (by decide : 0 < 25)
  simpa [div_div] using h


@[inline] def rotN (cs : CIv) (r : ℕ) : CIv :=
  match r % 4 with
  | 0 => cs
  | 1 => rotP3Pi2 cs
  | 2 => (fneg cs.1, fneg cs.2)
  | _ => rotM3Pi2 cs

lemma mem_rotN {S : Int} {v : ℝ} {cs : CIv} (h : cs.Mem S (Real.cos v) (Real.sin v)) (r : ℕ) :
    (rotN cs r).Mem S (Real.cos (v + (r : ℝ) * (3 * Real.pi / 2)))
      (Real.sin (v + (r : ℝ) * (3 * Real.pi / 2))) := by
  have hdm : r = 4 * (r / 4) + r % 4 := (Nat.div_add_mod r 4).symm
  have harg : v + (r : ℝ) * (3 * Real.pi / 2) =
      (v + ((r % 4 : ℕ) : ℝ) * (3 * Real.pi / 2)) + ((3 * (r / 4) : ℕ) : ℝ) * (2 * Real.pi) := by
    have hr : (r : ℝ) = 4 * ((r / 4 : ℕ) : ℝ) + ((r % 4 : ℕ) : ℝ) := by exact_mod_cast hdm
    rw [hr]; push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hlt4 : r % 4 < 4 := Nat.mod_lt r (by decide)
  unfold rotN
  interval_cases hm : r % 4
  · simpa using h
  · simpa using mem_rotP3Pi2 h
  · push_cast
    have h3 : v + 2 * (3 * Real.pi / 2) = (v + Real.pi) + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h3, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
    unfold CIv.Mem; dsimp only
    exact ⟨by rw [fneg_eq]; exact DIv.mem_neg h.1, by rw [fneg_eq]; exact DIv.mem_neg h.2⟩
  · push_cast
    have h4 : v + 3 * (3 * Real.pi / 2) = (v - 3 * Real.pi / 2) + ((3 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h4, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    exact mem_rotM3Pi2 h

lemma mem_rotN_neg {S : Int} {v : ℝ} {cs : CIv} (h : cs.Mem S (Real.cos v) (Real.sin v)) (r : ℕ) :
    (rotN cs ((4 - r % 4) % 4)).Mem S (Real.cos (v - (r : ℝ) * (3 * Real.pi / 2)))
      (Real.sin (v - (r : ℝ) * (3 * Real.pi / 2))) := by
  have h1 := mem_rotN h ((4 - r % 4) % 4)
  have hdm : r = 4 * (r / 4) + r % 4 := (Nat.div_add_mod r 4).symm
  have hlt : r % 4 < 4 := Nat.mod_lt r (by decide)
  have hshift : ∃ q : Int, v + (((4 - r % 4) % 4 : ℕ) : ℝ) * (3 * Real.pi / 2) =
      (v - (r : ℝ) * (3 * Real.pi / 2)) + (q : ℝ) * (2 * Real.pi) := by
    set k := r / 4
    interval_cases hm : r % 4
    · refine ⟨((3 * k : ℕ) : Int), ?_⟩
      have hr : (r : ℝ) = 4 * (k : ℝ) := by exact_mod_cast (by omega : r = 4 * k)
      have h4 : (4 - 0) % 4 = 0 := rfl
      rw [h4, hr]; push_cast; ring
    · refine ⟨((3 * (k + 1) : ℕ) : Int), ?_⟩
      have hr : (r : ℝ) = 4 * (k : ℝ) + 1 := by exact_mod_cast (by omega : r = 4 * k + 1)
      have h4 : (4 - 1) % 4 = 3 := rfl
      rw [h4, hr]; push_cast; ring
    · refine ⟨((3 * (k + 1) : ℕ) : Int), ?_⟩
      have hr : (r : ℝ) = 4 * (k : ℝ) + 2 := by exact_mod_cast (by omega : r = 4 * k + 2)
      have h4 : (4 - 2) % 4 = 2 := rfl
      rw [h4, hr]; push_cast; ring
    · refine ⟨((3 * (k + 1) : ℕ) : Int), ?_⟩
      have hr : (r : ℝ) = 4 * (k : ℝ) + 3 := by exact_mod_cast (by omega : r = 4 * k + 3)
      have h4 : (4 - 3) % 4 = 1 := rfl
      rw [h4, hr]; push_cast; ring
  obtain ⟨q, hq⟩ := hshift
  rw [hq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at h1
  exact h1

def sumPm1Aux : List DIv → ℕ → DIv → DIv → DIv × DIv
  | [], _, sp, sm => (sp, sm)
  | c :: cs, idx, sp, sm =>
    match fadd sp c, fadd sm (if idx % 2 = 0 then fneg c else c) with
    | ⟨p1, p2⟩, ⟨m1, m2⟩ => sumPm1Aux cs (idx + 1) ⟨p1, p2⟩ ⟨m1, m2⟩

lemma mem_sumPm1Aux {S : Int} (v₀ : ℝ) :
    ∀ (Cs : List DIv) (idx : ℕ) (sp sm : DIv) (vp vm : ℝ),
      (∀ j (hj : j < Cs.length), (Cs[j]).Mem S ((3 * Real.pi / 4) * siE v₀ (idx + j) / (((idx + j + 1 : ℕ) : ℝ)))) →
      sp.Mem S vp → sm.Mem S vm →
      let res := sumPm1Aux Cs idx sp sm
      res.1.Mem S (vp + ∑ j ∈ Finset.range Cs.length,
        (SiDerivTaylor v₀ (idx + j) / (((idx + j + 1 : ℕ) : ℝ))) * (3 * Real.pi / 4) ^ (idx + j + 1)) ∧
      res.2.Mem S (vm + ∑ j ∈ Finset.range Cs.length,
        (SiDerivTaylor v₀ (idx + j) / (((idx + j + 1 : ℕ) : ℝ))) * (-(3 * Real.pi / 4)) ^ (idx + j + 1))
  | [], _, sp, sm, vp, vm, _, hsp, hsm => by simpa [sumPm1Aux] using ⟨hsp, hsm⟩
  | c :: cs, idx, sp, sm, vp, vm, hCs, hsp, hsm => by
    have hc0 : c.Mem S ((3 * Real.pi / 4) * siE v₀ idx / (((idx + 1 : ℕ) : ℝ))) := by
      have h := hCs 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h
      exact h
    have hp_eq : (3 * Real.pi / 4) * siE v₀ idx / (((idx + 1 : ℕ) : ℝ)) =
        (SiDerivTaylor v₀ idx / (((idx + 1 : ℕ) : ℝ))) * (3 * Real.pi / 4) ^ (idx + 1) := by
      unfold siE; rw [pow_succ']; ring
    have hm_eq : (if idx % 2 = 0 then -((3 * Real.pi / 4) * siE v₀ idx / (((idx + 1 : ℕ) : ℝ)))
        else (3 * Real.pi / 4) * siE v₀ idx / (((idx + 1 : ℕ) : ℝ))) =
        (SiDerivTaylor v₀ idx / (((idx + 1 : ℕ) : ℝ))) * (-(3 * Real.pi / 4)) ^ (idx + 1) := by
      rw [hp_eq, neg_pow]
      rcases Nat.even_or_odd' idx with ⟨q, rfl | rfl⟩
      · have h0 : (2 * q) % 2 = 0 := by omega
        have hp1 : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        simp only [h0, ite_true]; rw [hp1]; ring
      · have h1 : (2 * q + 1) % 2 ≠ 0 := by omega
        have hp1 : (-1 : ℝ) ^ (2 * q + 1 + 1) = 1 := by
          rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, pow_mul]; norm_num
        simp only [h1, ite_false]; rw [hp1]; ring
    have hsp' : (fadd sp c).Mem S (vp + (SiDerivTaylor v₀ idx / (((idx + 1 : ℕ) : ℝ))) * (3 * Real.pi / 4) ^ (idx + 1)) := by
      rw [fadd_eq, ← hp_eq]; exact DIv.mem_add hsp hc0
    have hsm' : (fadd sm (if idx % 2 = 0 then fneg c else c)).Mem S
        (vm + (SiDerivTaylor v₀ idx / (((idx + 1 : ℕ) : ℝ))) * (-(3 * Real.pi / 4)) ^ (idx + 1)) := by
      rw [fadd_eq, ← hm_eq]
      apply DIv.mem_add hsm
      split_ifs
      · rw [fneg_eq]; exact DIv.mem_neg hc0
      · exact hc0
    have hih := mem_sumPm1Aux v₀ cs (idx + 1) (fadd sp c) (fadd sm (if idx % 2 = 0 then fneg c else c)) _ _
      (fun j hj => by
        have h := hCs (j + 1) (by simp; exact hj)
        simp only [List.getElem_cons_succ] at h
        rwa [show idx + 1 + j = idx + (j + 1) by omega])
      hsp' hsm'
    unfold sumPm1Aux; dsimp only at hih ⊢
    cases h1 : fadd sp c with | mk p1 p2 =>
    cases h2 : fadd sm (if idx % 2 = 0 then fneg c else c) with | mk m1 m2 =>
    rw [h1, h2] at hih
    dsimp only at hih ⊢
    rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
    have hsh : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range cs.length, f (idx + (j + 1)) =
        ∑ j ∈ Finset.range cs.length, f (idx + 1 + j) := fun f => by
      apply Finset.sum_congr rfl; intro j _; rw [show idx + (j + 1) = idx + 1 + j by omega]
    refine ⟨?_, ?_⟩
    · have := hih.1
      rw [← hsh (fun n => SiDerivTaylor v₀ n / (((n + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (n + 1))] at this
      convert this using 1; simp only [Nat.add_zero]; ring
    · have := hih.2
      rw [← hsh (fun n => SiDerivTaylor v₀ n / (((n + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (n + 1))] at this
      convert this using 1; simp only [Nat.add_zero]; ring


def Delta108Lit : DIv := ⟨764628828095173893828163413878825, 764628828095173893828163413878826⟩

def dPowFac108Lit : List DIv := [
  ⟨324518553658426726783156020576256, 324518553658426726783156020576256⟩,
  ⟨764628828095173893828163413878825, 764628828095173893828163413878826⟩,
  ⟨900807115900039200882040753695782, 900807115900039200882040753695786⟩,
  ⟨707492254403243145504972051963662, 707492254403243145504972051963666⟩,
  ⟨416747337919670571225516621774227, 416747337919670571225516621774231⟩,
  ⟨196387556281731019919208647036937, 196387556281731019919208647036940⟩,
  ⟨77121213008892277889193665132584, 77121213008892277889193665132586⟩,
  ⟨25958939595500311484979330509270, 25958939595500311484979330509271⟩,
  ⟨7645538805769216637953955171843, 7645538805769216637953955171844⟩,
  ⟨2001597378745021007950661985155, 2001597378745021007950661985157⟩,
  ⟨471615271538245871926261378423, 471615271538245871926261378424⟩,
  ⟨101019754935361959413188817910, 101019754935361959413188817911⟩,
  ⟨19835182498273399375011744599, 19835182498273399375011744600⟩,
  ⟨3595042131876262683636109741, 3595042131876262683636109742⟩,
  ⟨605044175938299401430975649, 605044175938299401430975650⟩,
  ⟨95040116911252587239473088, 95040116911252587239473089⟩,
  ⟨13995812488345603098549661, 13995812488345603098549662⟩,
  ⟨1939815074753242517279775, 1939815074753242517279776⟩,
  ⟨253921199506980095632114, 253921199506980095632115⟩,
  ⟨31488827959019877522103, 31488827959019877522104⟩,
  ⟨3709690146982864879565, 3709690146982864879566⟩,
  ⟨416226261173421735286, 416226261173421735287⟩,
  ⟨44577728329553465350, 44577728329553465351⟩,
  ⟨4566686864147177356, 4566686864147177357⟩
]

def siRemOne108Hi : Int := 1690177228979398

lemma Delta108Lit_eq : Delta108Lit = Delta108 := by decide
lemma Delta108Lit_nonneg : (0 : Int) ≤ Delta108Lit.lo := by decide
lemma siRemOne108Hi_eq : siRemOne108Hi = siRemOne108.hi := by decide
lemma dPowFac108Lit_eq :
    dPowFac108Lit = (List.range 24).map (fun j => dPowFac108Arr.getD j ⟨0, 0⟩) := by decide
lemma dPowFac108Lit_nonneg : ∀ x ∈ dPowFac108Lit, (0 : Int) ≤ x.lo := by decide

lemma mem_Delta108Lit : Delta108Lit.Mem S108 (3 * Real.pi / 4) := by
  rw [Delta108Lit_eq]; exact mem_Delta108

lemma dPowFac108Lit_spec :
    dPowFac108Lit.length = 24 ∧
    ∀ j (hj : j < 24),
      (dPowFac108Lit[j]'(by rw [dPowFac108Lit_eq]; simp; exact hj)).Mem S108
        ((3 * Real.pi / 4) ^ j / (j.factorial : ℝ)) ∧
      (0 : Int) ≤ (dPowFac108Lit[j]'(by rw [dPowFac108Lit_eq]; simp; exact hj)).lo := by
  have hlen : dPowFac108Lit.length = 24 := by rw [dPowFac108Lit_eq]; simp
  refine ⟨hlen, fun j hj => ⟨?_, ?_⟩⟩
  · have hget : dPowFac108Lit[j]'(by rw [dPowFac108Lit_eq]; simp; exact hj) = dPowFac108Arr.getD j ⟨0, 0⟩ := by
      simp [dPowFac108Lit_eq]
    rw [hget]
    exact dPowFac108Arr_spec.2 j (by omega)
  · exact dPowFac108Lit_nonneg _ (List.getElem_mem _)

@[inline] def fmulPos (S : Int) (A B : DIv) : DIv :=
  forceInt (if ile 0 A.lo then Int.mul A.lo B.lo else Int.mul A.lo B.hi) fun mn =>
  forceInt (if ile 0 A.hi then Int.mul A.hi B.hi else Int.mul A.hi B.lo) fun mx =>
  forceInt (Int.ediv mn S) fun lo =>
  forceInt (Int.neg (Int.ediv (Int.neg mx) S)) fun hi => ⟨lo, hi⟩

lemma div_le_of_mem {S : Int} (hS : 0 < S) {A : DIv} {x : ℝ} (hA : A.Mem S x) : A.lo ≤ A.hi := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h1 : (A.lo : ℝ) / (S : ℝ) ≤ (A.hi : ℝ) / (S : ℝ) := hA.1.trans hA.2
  have h2 : (A.lo : ℝ) ≤ (A.hi : ℝ) := (div_le_div_iff_of_pos_right hSR).mp h1
  exact_mod_cast h2

lemma fmulPos_eq_mul {S : Int} {A B : DIv} (hA : A.lo ≤ A.hi) (hB0 : 0 ≤ B.lo) (hB : B.lo ≤ B.hi) :
    fmulPos S A B = DIv.mul S A B := by
  unfold fmulPos DIv.mul DIv.fdiv DIv.cdiv
  simp only [forceInt_eq, ile_eq_decide]
  have hmn : (if decide (0 ≤ A.lo) = true then Int.mul A.lo B.lo else Int.mul A.lo B.hi) =
      min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)) := by
    by_cases h : 0 ≤ A.lo
    · simp only [h, decide_true, ↓reduceIte]
      change A.lo * B.lo = _
      have h1 : A.lo * B.lo ≤ A.lo * B.hi := by nlinarith
      have h2 : A.lo * B.lo ≤ A.hi * B.lo := by nlinarith
      have h3 : A.lo * B.lo ≤ A.hi * B.hi := by nlinarith
      exact le_antisymm (le_min (le_min (le_refl _) h1) (le_min h2 h3))
        (le_trans (min_le_left _ _) (min_le_left _ _))
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      change A.lo * B.hi = _
      have h1 : A.lo * B.hi ≤ A.lo * B.lo := by nlinarith
      have h2 : A.lo * B.hi ≤ A.hi * B.hi := by nlinarith
      have h3 : A.lo * B.hi ≤ A.hi * B.lo := by nlinarith
      exact le_antisymm (le_min (le_min h1 (le_refl _)) (le_min h3 h2))
        (le_trans (min_le_left _ _) (min_le_right _ _))
  have hmx : (if decide (0 ≤ A.hi) = true then Int.mul A.hi B.hi else Int.mul A.hi B.lo) =
      max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) := by
    by_cases h : 0 ≤ A.hi
    · simp only [h, decide_true, ↓reduceIte]
      change A.hi * B.hi = _
      have h1 : A.lo * B.lo ≤ A.hi * B.hi := by nlinarith
      have h2 : A.lo * B.hi ≤ A.hi * B.hi := by nlinarith
      have h3 : A.hi * B.lo ≤ A.hi * B.hi := by nlinarith
      exact le_antisymm (le_trans (le_max_right _ _) (le_max_right _ _))
        (max_le (max_le h1 h2) (max_le h3 (le_refl _)))
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      change A.hi * B.lo = _
      have h1 : A.lo * B.lo ≤ A.hi * B.lo := by nlinarith
      have h2 : A.lo * B.hi ≤ A.hi * B.lo := by nlinarith
      have h3 : A.hi * B.hi ≤ A.hi * B.lo := by nlinarith
      exact le_antisymm (le_trans (le_max_left _ _) (le_max_right _ _))
        (max_le (max_le h1 h2) (max_le (le_refl _) h3))
  rw [hmn, hmx]; rfl

lemma mem_fmulPos {S : Int} (hS : 0 < S) {A B : DIv} {a b : ℝ}
    (hA : A.Mem S a) (hB : B.Mem S b) (hB0 : 0 ≤ B.lo) :
    (fmulPos S A B).Mem S (a * b) := by
  rw [fmulPos_eq_mul (div_le_of_mem hS hA) hB0 (div_le_of_mem hS hB)]
  exact DIv.mem_mul hS hA hB

private lemma fdivPos_one_nonneg {S : Int} (hS : 0 < S) {B : DIv} (hB0 : 0 < B.lo) (hB : B.lo ≤ B.hi) :
    0 ≤ (fdivPos S ⟨S, S⟩ B).lo := by
  unfold fdivPos
  simp only [forceInt_eq, ile_eq_decide, show (0 : Int) ≤ S by omega, decide_true, ↓reduceIte]
  change 0 ≤ Int.ediv (S * S) B.hi
  exact Int.ediv_nonneg (by nlinarith) (by omega)

lemma mem_invAbs {v₀ : ℝ} {v0 : DIv} (hv0 : v0.Mem S108 v₀) (hv0_nz : 0 < v0.lo ∨ v0.hi < 0) :
    let pos := ile 1 v0.lo
    let invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
    v₀ ≠ 0 ∧ 0 ≤ invAbs.lo ∧
    (pos = true → invAbs.Mem S108 (1 / v₀)) ∧
    (pos = false → invAbs.Mem S108 (1 / (-v₀))) := by
  have hSR : (0 : ℝ) < (S108 : ℝ) := by exact_mod_cast S108_pos
  have hv₀_ne : v₀ ≠ 0 := by
    rcases hv0_nz with hp | hn
    · exact (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hSR) hv0.1).ne'
    · exact (lt_of_le_of_lt hv0.2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) hSR)).ne
  have h1 : (⟨S108, S108⟩ : DIv).Mem S108 1 := by simpa [DIv.ofInt] using DIv.mem_ofInt S108_pos 1
  dsimp only
  cases hpos : ile 1 v0.lo
  · have hnot : ¬ (1 ≤ v0.lo) := by
      intro hle; have := (ile_eq_true_iff 1 v0.lo).mpr hle; rw [this] at hpos; cases hpos
    have hhi_neg : v0.hi < 0 := hv0_nz.elim (fun hp => by omega) id
    have hneg_v : (fneg v0).Mem S108 (-v₀) := by rw [fneg_eq]; exact DIv.mem_neg hv0
    have hneg_pos : 0 < (fneg v0).lo := by
      unfold fneg; simp only [forceInt_eq]; change 0 < -v0.hi; omega
    have hinv_m : (fdivPos S108 ⟨S108, S108⟩ (fneg v0)).Mem S108 (1 / (-v₀)) := by
      rw [fdivPos_eq]; exact DIv.mem_divPos S108_pos h1 hneg_v hneg_pos
    exact ⟨hv₀_ne, fdivPos_one_nonneg S108_pos hneg_pos (div_le_of_mem S108_pos hneg_v),
      (fun hc => by cases hc), (fun _ => hinv_m)⟩
  · have hlo_pos : 0 < v0.lo := by have := (ile_eq_true_iff 1 v0.lo).mp hpos; omega
    have hinv_m : (fdivPos S108 ⟨S108, S108⟩ v0).Mem S108 (1 / v₀) := by
      rw [fdivPos_eq]; exact DIv.mem_divPos S108_pos h1 hv0 hlo_pos
    exact ⟨hv₀_ne, fdivPos_one_nonneg S108_pos hlo_pos (div_le_of_mem S108_pos hv0),
      (fun _ => hinv_m), (fun hc => by cases hc)⟩


end ErdosC97a
