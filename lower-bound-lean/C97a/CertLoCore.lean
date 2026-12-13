module

public import C97a.StripesLo
public import C97a.SiMarch
public import C97a.CertLoTables


@[expose] public section

open Real Finset MeasureTheory

namespace ErdosC97a


def polySubScaled (S : Int) (c : DIv) : List DIv → List DIv → List DIv
  | [], [] => []
  | a :: as, [] => a :: as
  | [], b :: bs => fneg (fmul S c b) :: polySubScaled S c [] bs
  | a :: as, b :: bs => fsub a (fmul S c b) :: polySubScaled S c as bs

def polyAddConst (c : DIv) : List DIv → List DIv
  | [] => [c]
  | a :: as => fadd a c :: as

def altNeg : List DIv → ℕ → List DIv
  | [], _ => []
  | a :: as, n => (if n % 2 = 1 then fneg a else a) :: altNeg as (n + 1)

def sumAbsHi : List DIv → Int
  | [] => 0
  | a :: as => Int.add (fabsHi a) (sumAbsHi as)

private lemma mem_polySubScaled {S : Int} (hS : 0 < S) {cr : ℝ} {c : DIv} (hc : c.Mem S cr) :
    ∀ (A B : List DIv) (Ar Br : List ℝ) (hA : A.length = Ar.length) (hB : B.length = Br.length),
      (∀ i (hi : i < A.length), (A[i]).Mem S (Ar[i]'(hA ▸ hi))) →
      (∀ i (hi : i < B.length), (B[i]).Mem S (Br[i]'(hB ▸ hi))) →
      ∃ Cr : List ℝ, ∃ hC : (polySubScaled S c A B).length = Cr.length,
        (∀ i (hi : i < (polySubScaled S c A B).length),
          ((polySubScaled S c A B)[i]).Mem S (Cr[i]'(hC ▸ hi))) ∧
        (∀ u : ℝ, (∑ i ∈ Finset.range Cr.length, Cr.getD i 0 * u ^ i) =
          (∑ i ∈ Finset.range Ar.length, Ar.getD i 0 * u ^ i) -
          cr * (∑ i ∈ Finset.range Br.length, Br.getD i 0 * u ^ i))
  | [], [], [], [], _, _, _, _ => ⟨[], rfl, fun _ h => by simp [polySubScaled] at h, fun _ => by simp⟩
  | a :: as, [], ar :: ars, [], hA, _, hAm, _ =>
      ⟨ar :: ars, hA, hAm, fun _ => by simp⟩
  | [], b :: bs, [], br :: brs, _, hB, _, hBm => by
      simp only [List.length_cons, Nat.succ.injEq] at hB
      obtain ⟨Crs, hClen, hCm, hCsum⟩ := mem_polySubScaled hS hc [] bs [] brs rfl hB
        (fun _ h => by simp at h) (fun i hi => hBm (i + 1) (by simpa using hi))
      refine ⟨(-(cr * br)) :: Crs, by simp [polySubScaled, hClen], ?_, fun u => ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [polySubScaled, List.getElem_cons_zero, fneg_eq, fmul_eq]
          exact DIv.mem_neg (DIv.mem_mul hS hc (hBm 0 (by simp)))
        | succ k =>
          simp only [polySubScaled, List.getElem_cons_succ]
          exact hCm k (by simpa [polySubScaled] using hi)
      · simp only [List.length_cons, List.length_nil, Finset.range_zero, Finset.sum_empty]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
        have hsh : ∀ L : List ℝ, ∑ k ∈ Finset.range L.length, L.getD k 0 * u ^ (k + 1) =
            u * ∑ k ∈ Finset.range L.length, L.getD k 0 * u ^ k := fun L => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
        rw [hsh Crs, hsh brs, hCsum u]; simp; ring
  | a :: as, b :: bs, ar :: ars, br :: brs, hA, hB, hAm, hBm => by
      simp only [List.length_cons, Nat.succ.injEq] at hA hB
      obtain ⟨Crs, hClen, hCm, hCsum⟩ := mem_polySubScaled hS hc as bs ars brs hA hB
        (fun i hi => hAm (i + 1) (by simpa using hi)) (fun i hi => hBm (i + 1) (by simpa using hi))
      refine ⟨(ar - cr * br) :: Crs, by simp [polySubScaled, hClen], ?_, fun u => ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [polySubScaled, List.getElem_cons_zero, fsub_eq, fmul_eq]
          exact DIv.mem_sub (hAm 0 (by simp)) (DIv.mem_mul hS hc (hBm 0 (by simp)))
        | succ k =>
          simp only [polySubScaled, List.getElem_cons_succ]
          exact hCm k (by simpa [polySubScaled] using hi)
      · simp only [List.length_cons]
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
        have hsh : ∀ L : List ℝ, ∑ k ∈ Finset.range L.length, L.getD k 0 * u ^ (k + 1) =
            u * ∑ k ∈ Finset.range L.length, L.getD k 0 * u ^ k := fun L => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
        rw [hsh Crs, hsh ars, hsh brs, hCsum u]; ring
  | [], _, _ :: _, _, hA, _, _, _ => by simp at hA
  | _ :: _, _, [], _, hA, _, _, _ => by simp at hA
  | _, [], _, _ :: _, _, hB, _, _ => by simp at hB
  | _, _ :: _, _, [], _, hB, _, _ => by simp at hB

private lemma mem_polyAddConst {S : Int} {cr : ℝ} {c : DIv} (hc : c.Mem S cr) :
    ∀ (A : List DIv) (Ar : List ℝ) (hA : A.length = Ar.length),
      (∀ i (hi : i < A.length), (A[i]).Mem S (Ar[i]'(hA ▸ hi))) →
      ∃ Cr : List ℝ, ∃ hC : (polyAddConst c A).length = Cr.length,
        (∀ i (hi : i < (polyAddConst c A).length), ((polyAddConst c A)[i]).Mem S (Cr[i]'(hC ▸ hi))) ∧
        (∀ u : ℝ, (∑ i ∈ Finset.range Cr.length, Cr.getD i 0 * u ^ i) =
          (∑ i ∈ Finset.range Ar.length, Ar.getD i 0 * u ^ i) + cr)
  | [], [], _, _ =>
      ⟨[cr], rfl, fun i hi => by
        have h0 : i = 0 := by simpa [polyAddConst] using hi
        subst h0; exact hc, fun _ => by simp⟩
  | a :: as, ar :: ars, hA, hAm => by
      simp only [List.length_cons, Nat.succ.injEq] at hA
      refine ⟨(ar + cr) :: ars, by simp [polyAddConst, hA], ?_, fun u => ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [polyAddConst, List.getElem_cons_zero, fadd_eq]
          exact DIv.mem_add (hAm 0 (by simp)) hc
        | succ k =>
          simp only [polyAddConst, List.getElem_cons_succ]
          exact hAm (k + 1) (by simpa [polyAddConst] using hi)
      · simp only [List.length_cons]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]; ring
  | [], _ :: _, hA, _ => by simp at hA
  | _ :: _, [], hA, _ => by simp at hA

private lemma altNeg_length : ∀ (L : List DIv) (n : ℕ), (altNeg L n).length = L.length
  | [], _ => rfl
  | _ :: as, n => by simp [altNeg, altNeg_length as (n + 1)]

private lemma altNeg_getElem : ∀ (L : List DIv) (n i : ℕ) (hi : i < L.length),
    (altNeg L n)[i]'(by rw [altNeg_length]; exact hi) =
      if (n + i) % 2 = 1 then fneg (L[i]'hi) else L[i]'hi
  | [], _, _, hi => by simp at hi
  | a :: as, n, 0, _ => by simp [altNeg]
  | a :: as, n, i + 1, hi => by
      simp only [altNeg, List.getElem_cons_succ]
      rw [altNeg_getElem as (n + 1) i (by simpa using hi), show n + 1 + i = n + (i + 1) by omega]

private lemma sumAbsHi_spec {S : Int} (hS : 0 < S) :
    ∀ (L : List DIv) (Lr : List ℝ) (hL : L.length = Lr.length),
      (∀ i (hi : i < L.length), (L[i]).Mem S (Lr[i]'(hL ▸ hi))) →
      ∑ i ∈ Finset.range Lr.length, |Lr.getD i 0| ≤ (sumAbsHi L : ℝ) / (S : ℝ)
  | [], [], _, _ => by simp [sumAbsHi]
  | a :: as, ar :: ars, hlen, hm => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.length_cons, Finset.sum_range_succ', add_comm]
      simp only [List.getD_cons_zero, List.getD_cons_succ, sumAbsHi]
      have h1 : |ar| ≤ (fabsHi a : ℝ) / (S : ℝ) := by
        rw [fabsHi_eq]; exact DIv.abs_le_absHi hS (hm 0 (by simp))
      have h2 := sumAbsHi_spec hS as ars hlen (fun i hi => hm (i + 1) (by simpa using hi))
      have hcast : ((Int.add (fabsHi a) (sumAbsHi as) : Int) : ℝ) / (S : ℝ) =
          (fabsHi a : ℝ) / (S : ℝ) + (sumAbsHi as : ℝ) / (S : ℝ) := by
        change ((fabsHi a + sumAbsHi as : Int) : ℝ) / (S : ℝ) = _
        push_cast; rw [add_div]
      rw [hcast]; exact add_le_add h1 h2
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h


def buildCellPolyLoLoop (s idx : ℕ) (w0 w02 rc rc2 c1 s1 cT sT : DIv) (ngCS : NgGridLo CBall) :
    List (DIv × DIv × DIv × NgGridLo (Int × Int)) → ℕ → DIv → DIv → DIv → List DIv → List DIv
  | [], _, _, _, _, accRev => accRev.reverse
  | (c1v, cTv, outv, wT) :: rest, n, prevN1, prevA1, prevA2, accRev =>
    withDIvLo (match n % 4 with | 0 => s1 | 1 => c1 | 2 => fneg s1 | _ => fneg c1) fun sn1 =>
    withDIvLo (match n % 4 with | 0 => sT | 1 => cT | 2 => fneg sT | _ => fneg cT) fun snT =>
    withDIvLo (fmul S108 oneMinusP0_108Lit sn1) fun p1a =>
    withDIvLo (fmul S108 p1a c1v) fun p1b =>
    withDIvLo (fmul S108 pM_108Lit snT) fun pTa =>
    withDIvLo (fmul S108 pTa cTv) fun pTb =>
    withDIvLo (fadd p1b pTb) fun n1' =>
    let gm := ((loMidsArr.getD s #[]).getD n #[]).getD idx 0
    let gr := (loRadsArr.getD s #[]).getD n 0
    withDIvLo ⟨Int.sub gm gr, Int.add gm gr⟩ fun g_iv =>
    withDIvLo (ngSumZip108 n wT ngCS) fun ng_iv =>
    withDIvLo (fadd g_iv ng_iv) fun sum_g =>
    withDIvLo (fmul S108 outv sum_g) fun n2_n =>
    withDIvLo (fmul S108 w0 n1') fun wn1 =>
    withDIvLo (fadd wn1 n2_n) fun Bn0 =>
    withDIvLo (if n = 0 then Bn0 else withDIvLo (fmul S108 twoPiR108Lit prevN1) (fadd Bn0)) fun Bn =>
    withDIvLo (fdivPos S108 Bn w02) fun An0 =>
    withDIvLo (if n = 0 then An0 else withDIvLo (fscale 2 (fmul S108 rc prevA1)) (fsub An0)) fun An1 =>
    withDIvLo (if n < 2 then An1 else withDIvLo (fmul S108 rc2 prevA2) (fsub An1)) fun An' =>
      buildCellPolyLoLoop s idx w0 w02 rc rc2 c1 s1 cT sT ngCS rest (n + 1) n1' An' prevA1 (An' :: accRev)

@[inline] def cballToCIvLo (z : CBall) : CIv :=
  match z with
  | ⟨r, im, e⟩ =>
    forceInt (Int.sub r e) fun clo =>
    forceInt (Int.add r e) fun chi =>
    forceInt (Int.sub im e) fun slo =>
    forceInt (Int.add im e) fun shi =>
      (⟨clo, chi⟩, ⟨slo, shi⟩)

private lemma mem_cballToCIvLo {S : Int} {x y : ℝ} {z : CBall}
    (hz : z.Mem S x y) : CIv.Mem S x y (cballToCIvLo z) := by
  rcases z with ⟨r, im, e⟩
  unfold cballToCIvLo CIv.Mem DIv.Mem
  simp only [forceInt_eq]
  have hre : (Int.sub r e : Int) = r - e := rfl
  have hre2 : (Int.add r e : Int) = r + e := rfl
  have him : (Int.sub im e : Int) = im - e := rfl
  have him2 : (Int.add im e : Int) = im + e := rfl
  have h1 := abs_le.mp hz.1
  have h2 := abs_le.mp hz.2
  rw [hre, hre2, him, him2]; push_cast; rw [sub_div, add_div, sub_div, add_div]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

def buildCellPolyLoWith (m : ℕ) (ngCS : NgGridLo CBall)
    (ds : List (DIv × DIv × DIv × NgGridLo (Int × Int))) : List DIv :=
  let s := m % 32
  let idx := m / 32
  withDIvLo (fdivNat (fscale (Int.ofNat (2 * m + 1)) DIv.piIv108) 32) fun w0 =>
  withDIvLo (fsq S108 w0) fun w02 =>
  withDIvLo (DIv.ofRat S108 1 (2 * m + 1)) fun rc =>
  withDIvLo (fsq S108 rc) fun rc2 =>
  withCIvLo (cballToCIvLo (e64_108.getD (2 * s + 1) ⟨0, 0, 0⟩)) fun c1 s1 =>
  withCIvLo (cballToCIvLo (e64_108.getD ((24 * (2 * s + 1)) % 64) ⟨0, 0, 0⟩)) fun cT sT =>
    buildCellPolyLoLoop s idx w0 w02 rc rc2 c1 s1 cT sT ngCS ds 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ []

def buildCellPolyLo (m : ℕ) (ngCS : NgGridLo CBall) : List DIv :=
  buildCellPolyLoWith m ngCS loDegData108

private lemma buildCellPolyLoLoop_length (s idx : ℕ) (w0 w02 rc rc2 c1 s1 cT sT : DIv) (ngCS : NgGridLo CBall) :
    ∀ (ds : List (DIv × DIv × DIv × NgGridLo (Int × Int))) (n : ℕ) (prevN1 prevA1 prevA2 : DIv) (accRev : List DIv),
      (buildCellPolyLoLoop s idx w0 w02 rc rc2 c1 s1 cT sT ngCS ds n prevN1 prevA1 prevA2 accRev).length =
        accRev.length + ds.length
  | [], _, _, _, _, accRev => by simp [buildCellPolyLoLoop]
  | (c1v, cTv, outv, wT) :: rest, n, prevN1, prevA1, prevA2, accRev => by
    unfold buildCellPolyLoLoop; simp only [withDIvLo_eq]
    rw [buildCellPolyLoLoop_length s idx w0 w02 rc rc2 c1 s1 cT sT ngCS rest (n + 1)]
    simp; omega

private lemma buildCellPolyLoWith_eq (m : ℕ) (ngCS : NgGridLo CBall)
    (ds : List (DIv × DIv × DIv × NgGridLo (Int × Int)))
    {w0 w02 rc rc2 c1 s1 cT sT : DIv}
    (hw0 : fdivNat (fscale (Int.ofNat (2 * m + 1)) DIv.piIv108) 32 = w0)
    (hw02 : fsq S108 w0 = w02)
    (hrc : DIv.ofRat S108 1 (2 * m + 1) = rc)
    (hrc2 : fsq S108 rc = rc2)
    (hcs1 : cballToCIvLo (e64_108.getD (2 * (m % 32) + 1) ⟨0, 0, 0⟩) = (c1, s1))
    (hcsT : cballToCIvLo (e64_108.getD ((24 * (2 * (m % 32) + 1)) % 64) ⟨0, 0, 0⟩) = (cT, sT)) :
    buildCellPolyLoWith m ngCS ds =
      buildCellPolyLoLoop (m % 32) (m / 32) w0 w02 rc rc2 c1 s1 cT sT ngCS ds 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ [] := by
  unfold buildCellPolyLoWith
  rw [hw0, withDIvLo_eq, hw02, withDIvLo_eq, hrc, withDIvLo_eq, hrc2, withDIvLo_eq, hcs1, withCIvLo_pair, hcsT, withCIvLo_pair]

private lemma buildCellPolyLoWith_length (m : ℕ) (ngCS : NgGridLo CBall)
    (ds : List (DIv × DIv × DIv × NgGridLo (Int × Int))) :
    (buildCellPolyLoWith m ngCS ds).length = ds.length := by
  obtain ⟨w0, hw0⟩ : ∃ x, fdivNat (fscale (Int.ofNat (2 * m + 1)) DIv.piIv108) 32 = x := ⟨_, rfl⟩
  obtain ⟨w02, hw02⟩ : ∃ x, fsq S108 w0 = x := ⟨_, rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ x, DIv.ofRat S108 1 (2 * m + 1) = x := ⟨_, rfl⟩
  obtain ⟨rc2, hrc2⟩ : ∃ x, fsq S108 rc = x := ⟨_, rfl⟩
  obtain ⟨⟨c1, s1⟩, hcs1⟩ : ∃ x, cballToCIvLo (e64_108.getD (2 * (m % 32) + 1) ⟨0, 0, 0⟩) = x := ⟨_, rfl⟩
  obtain ⟨⟨cT, sT⟩, hcsT⟩ : ∃ x, cballToCIvLo (e64_108.getD ((24 * (2 * (m % 32) + 1)) % 64) ⟨0, 0, 0⟩) = x := ⟨_, rfl⟩
  rw [buildCellPolyLoWith_eq m ngCS ds hw0 hw02 hrc hrc2 hcs1 hcsT,
      buildCellPolyLoLoop_length, List.length_nil, Nat.zero_add]

private lemma buildCellPolyLo_length (m : ℕ) (ngCS : NgGridLo CBall) :
    (buildCellPolyLo m ngCS).length = 21 := by
  unfold buildCellPolyLo
  rw [buildCellPolyLoWith_length, loDegData108_len]

private lemma mem_getElem_of_eq_lo {S : Int} {x : ℝ} {L1 L2 : List DIv} (heq : L1 = L2)
    (n : ℕ) (h1 : n < L1.length) (h2 : n < L2.length) (hm : (L2[n]'h2).Mem S x) :
    (L1[n]'h1).Mem S x := by
  subst heq; exact hm

private lemma mem_buildCellPolyLoLoop {m s idx : ℕ}
    (hs : s < 32) (hidx : idx < 10) (hm_eq : 32 * (0 + idx) + s = m)
    {w0 w02 rc rc2 c1 s1 cT sT : DIv} {ngCS : NgGridLo CBall}
    (hng : NgGridLo.ForallRows (fun i z => ∀ (hi60 : i < 60), z.Mem S108
      (Real.cos (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))
      (Real.sin (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))) 0 60 ngCS)
    (hw0 : w0.Mem S108 (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64)))
    (hw02 : w02.Mem S108 ((2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64)) ^ 2))
    (hw02_pos : (0 : Int) < w02.lo)
    (hrc : rc.Mem S108 (1 / ((2 * m + 1 : ℕ) : ℝ)))
    (hrc2 : rc2.Mem S108 ((1 / ((2 * m + 1 : ℕ) : ℝ)) ^ 2))
    (hc1 : c1.Mem S108 (Real.cos (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64))))
    (hs1 : s1.Mem S108 (Real.sin (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64))))
    (hcT : cT.Mem S108 (Real.cos (24 * (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64)))))
    (hsT : sT.Mem S108 (Real.sin (24 * (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64))))) :
    ∀ (ds : List (DIv × DIv × DIv × NgGridLo (Int × Int))) (n : ℕ) (prevN1 prevA1 prevA2 : DIv) (accRev : List DIv),
      n + ds.length ≤ 21 → (hlen : accRev.length = n) →
      (∀ k (hk : k < ds.length),
        let e := ds[k]
        e.1 = c1_108At (n + k) ∧ e.2.1 = cT_108At (n + k) ∧ e.2.2.1 = outer108At (n + k) ∧
        NgGridLo.ForallRows (fun i w =>
          w.1 = Int.ediv (Int.mul (ngKap108LoArr.getD i 0) (Int.ofNat (Nat.pow (ngTNumArr.getD i 0) (n + k))))
            (Int.ofNat (Nat.pow 32000000000 (n + k))) ∧ w.2 = iabs w.1) 0 60 e.2.2.2) →
      (n > 0 → prevN1.Mem S108 (cellN1 m (n - 1))) →
      (n > 0 → prevA1.Mem S108 (cellA m (n - 1))) →
      (n ≥ 2 → prevA2.Mem S108 (cellA m (n - 2))) →
      (∀ k (hk : k < n), (accRev.reverse[k]'(by simp [hlen]; exact hk)).Mem S108 (cellA m k)) →
      ∀ k (hk : k < n + ds.length),
        ((buildCellPolyLoLoop s idx w0 w02 rc rc2 c1 s1 cT sT ngCS ds n prevN1 prevA1 prevA2 accRev)[k]'(by rw [buildCellPolyLoLoop_length, hlen]; exact hk)).Mem S108 (cellA m k) := by
  intro ds
  induction ds with
  | nil =>
    intro n _ _ _ accRev _ hlen _ _ _ _ hacc
    exact fun k hk => by simpa [buildCellPolyLoLoop] using hacc k (by simpa using hk)
  | cons d rest ih =>
    rcases d with ⟨c1v, cTv, outv, wT⟩
    intro n prevN1 prevA1 prevA2 accRev hle hlen hds hN1p hA1p hA2p hacc
    set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64
    set w₀ : ℝ := 2 * Real.pi * c
    set rc_r : ℝ := 1 / ((2 * m + 1 : ℕ) : ℝ)
    have hn21 : n < 21 := by simp at hle; omega
    have hd0 := hds 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hd0
    set sn1 := match n % 4 with | 0 => s1 | 1 => c1 | 2 => fneg s1 | _ => fneg c1
    set snT := match n % 4 with | 0 => sT | 1 => cT | 2 => fneg sT | _ => fneg cT
    have htrig : ∀ (θ : ℝ) (cI sI : DIv), cI.Mem S108 (Real.cos θ) → sI.Mem S108 (Real.sin θ) →
        (match n % 4 with | 0 => sI | 1 => cI | 2 => fneg sI | _ => fneg cI).Mem S108
          (Real.cos (θ - Real.pi / 2 + (n : ℝ) * (Real.pi / 2))) := by
      intro θ cI sI hcI hsI
      have hdm : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
      have harg : θ - Real.pi / 2 + (n : ℝ) * (Real.pi / 2) =
          (θ - Real.pi / 2 + ((n % 4 : ℕ) : ℝ) * (Real.pi / 2)) + ((n / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
        have : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by exact_mod_cast hdm
        rw [this]; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      have hlt4 : n % 4 < 4 := Nat.mod_lt n (by decide)
      interval_cases hmod : n % 4
      · simp [Real.cos_sub_pi_div_two]; exact hsI
      · simp [show θ - Real.pi / 2 + Real.pi / 2 = θ by ring]; exact hcI
      · push_cast; rw [show θ - Real.pi / 2 + 2 * (Real.pi / 2) = θ + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, fneg_eq]; exact DIv.mem_neg hsI
      · push_cast; rw [show θ - Real.pi / 2 + 3 * (Real.pi / 2) = θ + Real.pi by ring,
            Real.cos_add_pi, fneg_eq]; exact DIv.mem_neg hcI
    have hsn1 := htrig w₀ c1 s1 hc1 hs1
    have hsnT := htrig (24 * w₀) cT sT hcT hsT
    set n1_n := fadd (fmul S108 (fmul S108 oneMinusP0_108Lit sn1) c1v)
                     (fmul S108 (fmul S108 pM_108Lit snT) cTv)
    have hn1_m : n1_n.Mem S108 (cellN1 m n) := by
      dsimp only [n1_n]
      rw [loScalars_eq.1, loScalars_eq.2.1, hd0.1, hd0.2.1, fadd_eq, fmul_eq, fmul_eq, fmul_eq, fmul_eq]
      have h := DIv.mem_add
        (DIv.mem_mul S108_pos (DIv.mem_mul S108_pos mem_oneMinusP0_108 hsn1) (mem_c1_108At n hn21))
        (DIv.mem_mul S108_pos (DIv.mem_mul S108_pos mem_pM_108 hsnT) (mem_cT_108At n hn21))
      convert h using 1
      unfold cellN1 DualCert.N1Taylor
      rw [c97aCert_T]
      have hwT : 2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * 24 = 24 * w₀ := by dsimp only [w₀, c]; ring
      have hw1 : 2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) = w₀ := rfl
      rw [hwT, hw1]; ring
    set gm := ((loMidsArr.getD s #[]).getD n #[]).getD idx 0
    set gr := (loRadsArr.getD s #[]).getD n 0
    have hg_m : (⟨Int.sub gm gr, Int.add gm gr⟩ : DIv).Mem S108
        (∑ k ∈ Finset.Icc 64 1536, gridKapReal k * ((k : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * c * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2))) := by
      have hst := loStripe_mem s hs n (by omega) idx hidx
      dsimp only at hst
      rwa [hm_eq] at hst
    have hng_m := mem_ngSumZip108 (c := c) n hd0.2.2.2 hng
    set n2_n := fmul S108 outv (fadd ⟨Int.sub gm gr, Int.add gm gr⟩ (ngSumZip108 n wT ngCS))
    have hn2_m : n2_n.Mem S108 (cellN2 m n) := by
      rw [cellN2_eq_outer_mul_grid_add_ng m n]
      dsimp only [n2_n]; rw [hd0.2.2.1, fmul_eq, fadd_eq]
      exact DIv.mem_mul S108_pos (mem_outer108At n hn21) (DIv.mem_add hg_m hng_m)
    set Bn0 := fadd (fmul S108 w0 n1_n) n2_n
    set Bn := if n = 0 then Bn0 else fadd Bn0 (fmul S108 twoPiR108Lit prevN1)
    have hBn_m : Bn.Mem S108 (w₀ * cellN1 m n +
        (if n = 0 then 0 else (2 * Real.pi / 64) * cellN1 m (n - 1)) + cellN2 m n) := by
      dsimp only [Bn, Bn0]
      split_ifs with h0
      · rw [fadd_eq, fmul_eq, add_zero]
        exact DIv.mem_add (DIv.mem_mul S108_pos hw0 hn1_m) hn2_m
      · rw [loScalars_eq.2.2.1, fadd_eq, fadd_eq, fmul_eq, fmul_eq]
        have h := DIv.mem_add (DIv.mem_add (DIv.mem_mul S108_pos hw0 hn1_m) hn2_m)
          (DIv.mem_mul S108_pos mem_twoPiR108 (hN1p (by omega)))
        convert h using 1; ring
    set An0 := fdivPos S108 Bn w02
    set An1 := if n = 0 then An0 else fsub An0 (fscale 2 (fmul S108 rc prevA1))
    set An := if n < 2 then An1 else fsub An1 (fmul S108 rc2 prevA2)
    have hAn_m : An.Mem S108 (cellA m n) := by
      rw [cellA_rec m n]
      have hA0 : An0.Mem S108 ((w₀ * cellN1 m n +
          (if n = 0 then 0 else (2 * Real.pi / 64) * cellN1 m (n - 1)) + cellN2 m n) / w₀ ^ 2) := by
        dsimp only [An0]; rw [fdivPos_eq]; exact DIv.mem_divPos S108_pos hBn_m hw02 hw02_pos
      have hA1 : An1.Mem S108 ((w₀ * cellN1 m n +
          (if n = 0 then 0 else (2 * Real.pi / 64) * cellN1 m (n - 1)) + cellN2 m n) / w₀ ^ 2 -
          (if n = 0 then 0 else 2 * (rc_r * cellA m (n - 1)))) := by
        dsimp only [An1]
        by_cases h0n : n = 0
        · simp only [h0n, ite_true, sub_zero] at hA0 ⊢; exact hA0
        · simp only [h0n, ite_false] at hA0 ⊢
          rw [fsub_eq, fscale_eq, fmul_eq]
          have hsub := DIv.mem_sub hA0 (DIv.mem_scale 2 (DIv.mem_mul S108_pos hrc (hA1p (by omega))))
          convert hsub using 1
      dsimp only [w₀, c, rc_r] at hA1
      dsimp only [An]
      by_cases h2n : n < 2
      · simp only [h2n, ite_true, sub_zero]; exact hA1
      · simp only [h2n, ite_false]
        rw [fsub_eq, fmul_eq]
        have hrc2' : rc2.Mem S108 ((1 / ((2 * m + 1 : ℕ) : ℝ)) ^ 2) := hrc2
        exact DIv.mem_sub hA1 (DIv.mem_mul S108_pos hrc2' (hA2p (by omega)))
    have hacc' : ∀ k (hk : k < n + 1),
        ((An :: accRev).reverse[k]'(by simp [hlen]; omega)).Mem S108 (cellA m k) := by
      intro k hk
      simp only [List.reverse_cons]
      by_cases hlt : k < n
      · rw [List.getElem_append_left (by simp [hlen]; omega)]; exact hacc k hlt
      · have heq : k = n := by omega
        subst heq
        rw [List.getElem_append_right (by simp [hlen])]
        simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem_cons_zero]
        exact hAn_m
    have hds' : ∀ k (hk : k < rest.length),
        let e := rest[k]
        e.1 = c1_108At (n + 1 + k) ∧ e.2.1 = cT_108At (n + 1 + k) ∧ e.2.2.1 = outer108At (n + 1 + k) ∧
        NgGridLo.ForallRows (fun i w =>
          w.1 = Int.ediv (Int.mul (ngKap108LoArr.getD i 0) (Int.ofNat (Nat.pow (ngTNumArr.getD i 0) (n + 1 + k))))
            (Int.ofNat (Nat.pow 32000000000 (n + 1 + k))) ∧ w.2 = iabs w.1) 0 60 e.2.2.2 := by
      intro k hk
      have h := hds (k + 1) (by simp; exact hk)
      simp only [List.getElem_cons_succ] at h
      rwa [show n + (k + 1) = n + 1 + k by omega] at h
    have hih := ih (n + 1) n1_n An prevA1 (An :: accRev) (by simp at hle; omega) (by simp [hlen]) hds'
      (fun _ => by rw [Nat.add_sub_cancel]; exact hn1_m)
      (fun _ => by rw [Nat.add_sub_cancel]; exact hAn_m)
      (fun h => by rw [show n + 1 - 2 = n - 1 by omega]; exact hA1p (by omega)) hacc'
    intro k hk
    unfold buildCellPolyLoLoop
    simp only [withDIvLo_eq]
    exact hih k (by simp at hk; omega)

private lemma mem_buildCellPolyLoWith {m : ℕ} (hm : m < 320) {ngCS : NgGridLo CBall}
    (hng : NgGridLo.ForallRows (fun i z => ∀ (hi60 : i < 60), z.Mem S108
      (Real.cos (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))
      (Real.sin (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))) 0 60 ngCS)
    (ds0 : List (DIv × DIv × DIv × NgGridLo (Int × Int)))
    (hds0_len : ds0.length = 21)
    (hds0_spec : ∀ k (hk : k < ds0.length),
      let e := ds0[k]
      e.1 = c1_108At k ∧ e.2.1 = cT_108At k ∧ e.2.2.1 = outer108At k ∧
      NgGridLo.ForallRows (fun i w =>
        w.1 = Int.ediv (Int.mul (ngKap108LoArr.getD i 0) (Int.ofNat (Nat.pow (ngTNumArr.getD i 0) k)))
          (Int.ofNat (Nat.pow 32000000000 k)) ∧ w.2 = iabs w.1) 0 60 e.2.2.2) :
    (buildCellPolyLoWith m ngCS ds0).length = 21 ∧
    ∀ n (hn : n < 21), ((buildCellPolyLoWith m ngCS ds0)[n]'(by rw [buildCellPolyLoWith_length, hds0_len]; exact hn)).Mem S108 (cellA m n) := by
  set s := m % 32
  set idx := m / 32
  have hs : s < 32 := Nat.mod_lt m (by decide)
  have hidx : idx < 10 := by omega
  have hm_eq : 32 * (0 + idx) + s = m := by omega
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64
  set w₀ : ℝ := 2 * Real.pi * c
  set rc_r : ℝ := 1 / ((2 * m + 1 : ℕ) : ℝ)
  obtain ⟨w0, hw0_eq⟩ : ∃ x, fdivNat (fscale (Int.ofNat (2 * m + 1)) DIv.piIv108) 32 = x := ⟨_, rfl⟩
  obtain ⟨w02, hw02_eq⟩ : ∃ x, fsq S108 w0 = x := ⟨_, rfl⟩
  obtain ⟨rc, hrc_eq⟩ : ∃ x, DIv.ofRat S108 1 (2 * m + 1) = x := ⟨_, rfl⟩
  obtain ⟨rc2, hrc2_eq⟩ : ∃ x, fsq S108 rc = x := ⟨_, rfl⟩
  obtain ⟨⟨c1, s1⟩, hcs1_eq⟩ : ∃ x, cballToCIvLo (e64_108.getD (2 * (m % 32) + 1) ⟨0, 0, 0⟩) = x := ⟨_, rfl⟩
  obtain ⟨⟨cT, sT⟩, hcsT_eq⟩ : ∃ x, cballToCIvLo (e64_108.getD ((24 * (2 * (m % 32) + 1)) % 64) ⟨0, 0, 0⟩) = x := ⟨_, rfl⟩
  have hw0 : w0.Mem S108 w₀ := by
    rw [← hw0_eq]; dsimp only [w₀, c]; rw [fdivNat_eq, fscale_eq]
    have h := DIv.mem_divNat S108_pos (DIv.mem_scale (Int.ofNat (2 * m + 1)) DIv.mem_piIv108) (q := 32) (by decide : 0 < 32)
    convert h using 1
    have h2mR : ((Int.ofNat (2 * m + 1) : Int) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by
      change (((2 * m + 1 : ℕ) : Int) : ℝ) = _; push_cast; rfl
    rw [h2mR]; push_cast; ring
  have hw_ge : (S108 / 16 : Int) ≤ w0.lo := by
    rw [← hw0_eq]; dsimp only [fdivNat, fscale]; simp only [forceInt_eq]
    have hile : ile 0 (Int.ofNat (2 * m + 1)) = true := (ile_eq_true_iff _ _).mpr (Int.natCast_nonneg _)
    simp only [hile, ↓reduceIte]
    have hpi_ge : (2 * S108 : Int) ≤ DIv.piIv108.lo := by decide
    have hm_ge : (1 : Int) ≤ Int.ofNat (2 * m + 1) := by change (1 : Int) ≤ ((2 * m + 1 : ℕ) : Int); omega
    have hdiv16 : (S108 / 16) * 32 = 2 * S108 := by decide
    change S108 / 16 ≤ (Int.ofNat (2 * m + 1) * DIv.piIv108.lo) / 32
    have hprod : (S108 / 16) * 32 ≤ Int.ofNat (2 * m + 1) * DIv.piIv108.lo := by nlinarith [S108_pos]
    have hmod := Int.mul_ediv_add_emod (Int.ofNat (2 * m + 1) * DIv.piIv108.lo) 32
    have hlt := Int.emod_lt_of_pos (Int.ofNat (2 * m + 1) * DIv.piIv108.lo) (by decide : (0 : Int) < 32)
    nlinarith
  have hw0_pos : (0 : Int) < w0.lo := by
    have h16 : (0 : Int) < S108 / 16 := by decide
    omega
  have hw02_pos : (0 : Int) < w02.lo := by
    rw [← hw02_eq, fsq_eq]; unfold DIv.sq DIv.fdiv
    simp only [hw0_pos.le, ↓reduceIte]
    have hsq16 : S108 ≤ (S108 / 16) * (S108 / 16) := by decide
    have h16pos : (0 : Int) < S108 / 16 := by decide
    have hprod : S108 ≤ w0.lo * w0.lo := by nlinarith
    have hmod := Int.mul_ediv_add_emod (w0.lo * w0.lo) S108
    have hlt := Int.emod_lt_of_pos (w0.lo * w0.lo) S108_pos
    nlinarith [S108_pos]
  have hw02 : w02.Mem S108 (w₀ ^ 2) := by rw [← hw02_eq, fsq_eq, sq]; exact DIv.mem_sq S108_pos hw0
  have hrc : rc.Mem S108 rc_r := by rw [← hrc_eq]; dsimp only [rc_r]; simpa using DIv.mem_ofRat S108_pos 1 (q := 2 * m + 1) (by omega)
  have hrc2 : rc2.Mem S108 (rc_r ^ 2) := by rw [← hrc2_eq, fsq_eq, sq]; exact DIv.mem_sq S108_pos hrc
  have hcs1 : CIv.Mem S108 (Real.cos w₀) (Real.sin w₀) (c1, s1) := by
    rw [← hcs1_eq]
    have hw_split : w₀ = 2 * Real.pi * ((2 * (m % 32) + 1 : ℕ) : ℝ) / 64 + ((m / 32 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hdm : 2 * m + 1 = 64 * (m / 32) + (2 * (m % 32) + 1) := by omega
      dsimp only [w₀, c]
      have hdmR : ((2 * m + 1 : ℕ) : ℝ) = 64 * ((m / 32 : ℕ) : ℝ) + ((2 * (m % 32) + 1 : ℕ) : ℝ) := by exact_mod_cast hdm
      rw [hdmR]; ring
    rw [hw_split, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    exact mem_cballToCIvLo (e64_108_mem (2 * (m % 32) + 1) (by omega))
  have hcsT : CIv.Mem S108 (Real.cos (24 * w₀)) (Real.sin (24 * w₀)) (cT, sT) := by
    rw [← hcsT_eq]
    have hw_split : 24 * w₀ = 2 * Real.pi * (((24 * (2 * (m % 32) + 1)) % 64 : ℕ) : ℝ) / 64 +
        (((24 * (2 * m + 1)) / 64 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hdm : 24 * (2 * m + 1) = 64 * ((24 * (2 * m + 1)) / 64) + (24 * (2 * (m % 32) + 1)) % 64 := by omega
      dsimp only [w₀, c]
      have hdmR : (24 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) =
          64 * (((24 * (2 * m + 1)) / 64 : ℕ) : ℝ) + (((24 * (2 * (m % 32) + 1)) % 64 : ℕ) : ℝ) := by exact_mod_cast hdm
      have h24 : 24 * (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64)) = 2 * Real.pi * ((24 : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) / 64 := by ring
      rw [h24, hdmR]; ring
    rw [hw_split, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    exact mem_cballToCIvLo (e64_108_mem ((24 * (2 * (m % 32) + 1)) % 64) (Nat.mod_lt _ (by decide)))
  have h := mem_buildCellPolyLoLoop hs hidx hm_eq hng hw0 hw02 hw02_pos hrc hrc2 hcs1.1 hcs1.2 hcsT.1 hcsT.2
    ds0 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ [] (by rw [hds0_len]) rfl
    (fun k hk => by rw [Nat.zero_add]; exact hds0_spec k hk)
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun _ h => by omega)
  refine ⟨by rw [buildCellPolyLoWith_length, hds0_len], fun n hn => ?_⟩
  have hrew : buildCellPolyLoWith m ngCS ds0 =
      buildCellPolyLoLoop s idx w0 w02 rc rc2 c1 s1 cT sT ngCS ds0 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ [] :=
    buildCellPolyLoWith_eq m ngCS ds0 hw0_eq hw02_eq hrc_eq hrc2_eq hcs1_eq hcsT_eq
  have hn' : n < (buildCellPolyLoLoop s idx w0 w02 rc rc2 c1 s1 cT sT ngCS ds0 0 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ []).length := by
    rw [buildCellPolyLoLoop_length, List.length_nil, Nat.zero_add, hds0_len]; exact hn
  exact mem_getElem_of_eq_lo hrew n (by rw [buildCellPolyLoWith_length, hds0_len]; exact hn) hn'
    (h n (by rw [hds0_len]; exact hn))

private lemma mem_buildCellPolyLo {m : ℕ} (hm : m < 320) {ngCS : NgGridLo CBall}
    (hng : NgGridLo.ForallRows (fun i z => ∀ (hi60 : i < 60), z.Mem S108
      (Real.cos (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))
      (Real.sin (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))) 0 60 ngCS) :
    (buildCellPolyLo m ngCS).length = 21 ∧
    ∀ n (hn : n < 21), ((buildCellPolyLo m ngCS)[n]'(by rw [buildCellPolyLo_length]; exact hn)).Mem S108 (cellA m n) :=
  mem_buildCellPolyLoWith hm hng loDegData108 loDegData108_len loDegData108_spec

private lemma si_taylor_trunc_bound (v₀ : ℝ) {si_v0 : DIv} {Cs : List DIv} (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hsi0 : si_v0.Mem S108 (Si v₀)) (hlen : Cs.length = 24)
    (hCs : ∀ j (hj : j < 24), (Cs[j]'(by omega)).Mem S108 ((3 * Real.pi / 4) * siE v₀ j / (((j + 1 : ℕ) : ℝ)))) :
    let P := si_v0 :: (if sgn = 1 then Cs.take 20 else altNeg (Cs.take 20) 1)
    ∃ Pr : List ℝ, ∃ hlenP : P.length = Pr.length,
      (∀ i (hi : i < P.length), (P[i]).Mem S108 (Pr[i]'(hlenP ▸ hi))) ∧
      ∀ u : ℝ, |u| ≤ 1 →
        |Si (v₀ + sgn * (3 * Real.pi / 4) * u) - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i| ≤
          ((Int.add siRemOne108.hi (sumAbsHi (Cs.drop 20)) : Int) : ℝ) / (S108 : ℝ) := by
  let coeff : ℕ → ℝ := fun j => sgn ^ (j + 1) * ((3 * Real.pi / 4) * siE v₀ j / (((j + 1 : ℕ) : ℝ)))
  let Pr : List ℝ := Si v₀ :: List.ofFn (fun j : Fin 20 => coeff j.val)
  have hPrLen : Pr.length = 21 := by simp [Pr]
  have hPLen : (si_v0 :: (if sgn = 1 then Cs.take 20 else altNeg (Cs.take 20) 1)).length = 21 := by
    split_ifs <;> simp [altNeg_length, hlen]
  refine ⟨Pr, by omega, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simpa [Pr] using hsi0
    | succ j =>
      have hj20 : j < 20 := by omega
      simp only [List.getElem_cons_succ, Pr, List.getElem_ofFn]
      split_ifs with hs1
      · subst hs1
        simp only [coeff, one_pow, one_mul, List.getElem_take]
        exact hCs j (by omega)
      · have hsm : sgn = -1 := hsgn.elim (fun h => absurd h hs1) id
        subst hsm
        rw [altNeg_getElem (Cs.take 20) 1 j (by simp [hlen]; omega)]
        simp only [List.getElem_take, coeff]
        rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
        · have hodd : (1 + 2 * q) % 2 = 1 := by omega
          simp only [hodd, ite_true, fneg_eq]
          have hpow : (-1 : ℝ) ^ (2 * q + 1) * ((3 * Real.pi / 4) * siE v₀ (2 * q) / (((2 * q + 1 : ℕ) : ℝ))) =
              -((3 * Real.pi / 4) * siE v₀ (2 * q) / (((2 * q + 1 : ℕ) : ℝ))) := by
            rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
          rw [hpow]
          exact DIv.mem_neg (hCs (2 * q) (by omega))
        · have hev : (1 + (2 * q + 1)) % 2 ≠ 1 := by omega
          simp only [hev, ite_false]
          have h2 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
          rw [h2, pow_mul, neg_one_sq, one_pow, one_mul]
          exact hCs (2 * q + 1) (by omega)
  · intro u hu
    have hsu_abs : |sgn * (3 * Real.pi / 4) * u| ≤ 3 * Real.pi / 4 := by
      have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi / 4)]
      exact mul_le_of_le_one_right (by positivity) hu
    have htay := abs_Si_sub_taylor_le 24 v₀ (sgn * (3 * Real.pi / 4) * u)
    have hpow25 : |sgn * (3 * Real.pi / 4) * u| ^ 25 ≤ (3 * Real.pi / 4) ^ 25 :=
      pow_le_pow_left₀ (abs_nonneg _) hsu_abs 25
    have hrem1 : |sgn * (3 * Real.pi / 4) * u| ^ 25 / (((25 : ℕ).factorial : ℝ) * ((25 : ℕ) : ℝ)) ≤
        (siRemOne108.hi : ℝ) / (S108 : ℝ) :=
      (div_le_div_of_nonneg_right hpow25 (by positivity)).trans mem_siRemOne108.2
    have hsum_eq : ∑ j ∈ Finset.range 24, (SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ))) *
          (sgn * (3 * Real.pi / 4) * u) ^ (j + 1) =
        ∑ j ∈ Finset.range 24, coeff j * u ^ (j + 1) := by
      apply Finset.sum_congr rfl; intro j _
      dsimp only [coeff]; unfold siE
      rw [mul_pow, mul_pow, pow_succ']; ring
    have hPr_sum : ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i =
        Si v₀ + ∑ j ∈ Finset.range 20, coeff j * u ^ (j + 1) := by
      rw [hPrLen, Finset.sum_range_succ']
      simp only [Pr, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      rw [add_comm]
      have hbody : ∑ j ∈ Finset.range 20, (List.ofFn (fun j : Fin 20 => coeff j.val)).getD j 0 * u ^ (j + 1) =
          ∑ j ∈ Finset.range 20, coeff j * u ^ (j + 1) := by
        apply Finset.sum_congr rfl; intro j hj
        simp only [Finset.mem_range] at hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj)]
        simp only [Option.getD_some, List.getElem_ofFn]
      rw [hbody]
    have hsplit : ∑ j ∈ Finset.range 24, coeff j * u ^ (j + 1) =
        (∑ j ∈ Finset.range 20, coeff j * u ^ (j + 1)) +
        ∑ j ∈ Finset.range 4, coeff (20 + j) * u ^ (20 + j + 1) := by
      rw [show (24 : ℕ) = 20 + 4 by rfl, Finset.sum_range_add]
    let tailR : List ℝ := List.ofFn (fun j : Fin 4 => (3 * Real.pi / 4) * siE v₀ (20 + j.val) / (((20 + j.val + 1 : ℕ) : ℝ)))
    have hdrop_len : (Cs.drop 20).length = tailR.length := by simp [tailR, hlen]
    have hdrop_m : ∀ j (hj : j < (Cs.drop 20).length),
        ((Cs.drop 20)[j]).Mem S108 (tailR[j]'(by omega)) := by
      intro j hj
      have hj4 : j < 4 := by simp [hlen] at hj; omega
      simp only [List.getElem_drop, tailR, List.getElem_ofFn]
      exact hCs (20 + j) (by omega)
    have htail_abs : |∑ j ∈ Finset.range 4, coeff (20 + j) * u ^ (20 + j + 1)| ≤
        (sumAbsHi (Cs.drop 20) : ℝ) / (S108 : ℝ) := by
      have h1 := sumAbsHi_spec S108_pos (Cs.drop 20) tailR hdrop_len hdrop_m
      have h2 : |∑ j ∈ Finset.range 4, coeff (20 + j) * u ^ (20 + j + 1)| ≤
          ∑ j ∈ Finset.range tailR.length, |tailR.getD j 0| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [tailR, List.length_ofFn]
        apply Finset.sum_le_sum; intro j hj
        simp only [Finset.mem_range] at hj
        have hg : tailR.getD j 0 = (3 * Real.pi / 4) * siE v₀ (20 + j) / (((20 + j + 1 : ℕ) : ℝ)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [tailR]; exact hj)]
          simp only [Option.getD_some, tailR, List.getElem_ofFn]
        rw [hg, abs_mul, abs_mul, abs_pow, abs_pow]
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        rw [hs1, one_pow, one_mul]
        have hup : |u| ^ (20 + j + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hu
        exact mul_le_of_le_one_right (abs_nonneg _) hup
      exact h2.trans h1
    rw [hsum_eq, hsplit] at htay
    rw [hPr_sum]
    have hrew : Si (v₀ + sgn * (3 * Real.pi / 4) * u) - (Si v₀ + ∑ j ∈ Finset.range 20, coeff j * u ^ (j + 1)) =
        (Si (v₀ + sgn * (3 * Real.pi / 4) * u) - Si v₀ -
          ((∑ j ∈ Finset.range 20, coeff j * u ^ (j + 1)) + ∑ j ∈ Finset.range 4, coeff (20 + j) * u ^ (20 + j + 1))) +
        ∑ j ∈ Finset.range 4, coeff (20 + j) * u ^ (20 + j + 1) := by ring
    rw [hrew]
    have hcast : ((Int.add siRemOne108.hi (sumAbsHi (Cs.drop 20)) : Int) : ℝ) / (S108 : ℝ) =
        (siRemOne108.hi : ℝ) / (S108 : ℝ) + (sumAbsHi (Cs.drop 20) : ℝ) / (S108 : ℝ) := by
      change ((siRemOne108.hi + sumAbsHi (Cs.drop 20) : Int) : ℝ) / (S108 : ℝ) = _
      push_cast; rw [add_div]
    rw [hcast]
    exact (abs_add_le _ _).trans (add_le_add (htay.trans hrem1) htail_abs)
def polySubScaledStrict (S : Int) (c : DIv) : List DIv → List DIv → List DIv
  | [], [] => []
  | a :: as, [] => a :: as
  | [], b :: bs =>
    withDIvLo (fmul S c b) fun m =>
    withDIvLo (fneg m) fun r =>
      r :: polySubScaledStrict S c [] bs
  | a :: as, b :: bs =>
    withDIvLo (fmul S c b) fun m =>
    withDIvLo (fsub a m) fun r =>
      r :: polySubScaledStrict S c as bs

private lemma polySubScaledStrict_eq (S : Int) (c : DIv) :
    ∀ A B : List DIv, polySubScaledStrict S c A B = polySubScaled S c A B
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], b :: bs => by
    unfold polySubScaledStrict polySubScaled
    simp only [withDIvLo_eq, polySubScaledStrict_eq S c [] bs]
  | a :: as, b :: bs => by
    unfold polySubScaledStrict polySubScaled
    simp only [withDIvLo_eq, polySubScaledStrict_eq S c as bs]

def siTaylorLoopStrict (invAbs sv0 cv0 : DIv) (pos : Bool) :
    List DIv → ℕ → DIv → List DIv → List DIv
  | [], _, _, accRev => accRev.reverse
  | dpf :: dpfs, j, prevD, accRev =>
    withDIvLo (match j % 4 with | 0 => sv0 | 1 => cv0 | 2 => fneg sv0 | _ => fneg cv0) fun tr =>
    withDIvLo (fmulPos S108 tr dpf) fun Sj =>
    withDIvLo (if j = 0 then Sj else withDIvLo (fmulPos S108 prevD Delta108Lit) (fsub Sj)) fun num =>
    withDIvLo (fmulPos S108 num invAbs) fun Dj0 =>
    withDIvLo (if pos then Dj0 else fneg Dj0) fun Dj =>
    withDIvLo (fmulPos S108 Dj Delta108Lit) fun md =>
    withDIvLo (fdivNat md (j + 1)) fun Cj =>
      siTaylorLoopStrict invAbs sv0 cv0 pos dpfs (j + 1) Dj (Cj :: accRev)

private lemma siTaylorLoopStrict_eq (invAbs sv0 cv0 : DIv) (pos : Bool) :
    ∀ (dpfs : List DIv) (j : ℕ) (prevD : DIv) (accRev : List DIv),
      siTaylorLoopStrict invAbs sv0 cv0 pos dpfs j prevD accRev =
      siTaylorLoopFast invAbs sv0 cv0 pos dpfs j prevD accRev
  | [], _, _, _ => rfl
  | dpf :: dpfs, j, prevD, accRev => by
    unfold siTaylorLoopStrict siTaylorLoopFast
    simp only [withDIvLo_eq]
    exact siTaylorLoopStrict_eq invAbs sv0 cv0 pos dpfs (j + 1) _ _

def siStepUpFullStrict (v0 : DIv) (cs : CIv) (curSi : DIv) : DIv × DIv × List DIv :=
  withDIvLo v0 fun v0 =>
  withCIvLo cs fun cv sv =>
  withDIvLo curSi fun curSi =>
    let pos := ile 1 v0.lo
    withDIvLo (fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)) fun invAbs =>
    forcePolyLo (siTaylorLoopStrict invAbs sv cv pos dPowFac108Lit 0 ⟨0, 0⟩ []) fun Cs =>
      match sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ with
      | (⟨spl, sph⟩, ⟨sml, smh⟩) =>
        withDIvLo (fwiden (fsub curSi ⟨sml, smh⟩) siRemOne108Hi) fun s0 =>
        match s0 with
        | ⟨s0l, s0h⟩ =>
          withDIvLo (fwiden (fadd ⟨s0l, s0h⟩ ⟨spl, sph⟩) siRemOne108Hi) fun nx =>
          match nx with
          | ⟨nl, nh⟩ => (⟨nl, nh⟩, ⟨s0l, s0h⟩, Cs)

private lemma siStepUpFullStrict_eq (v0 : DIv) (cs : CIv) (curSi : DIv) :
    siStepUpFullStrict v0 cs curSi = siStepUpFull v0 cs curSi := by
  unfold siStepUpFullStrict siStepUpFull
  simp only [withDIvLo_eq, withCIvLo_eq, forcePolyLo_eq, siTaylorLoopStrict_eq]

def siStepDownFullStrict (v0 : DIv) (cs : CIv) (curSi : DIv) : DIv × DIv × List DIv :=
  withDIvLo v0 fun v0 =>
  withCIvLo cs fun cv sv =>
  withDIvLo curSi fun curSi =>
    let pos := ile 1 v0.lo
    withDIvLo (fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)) fun invAbs =>
    forcePolyLo (siTaylorLoopStrict invAbs sv cv pos dPowFac108Lit 0 ⟨0, 0⟩ []) fun Cs =>
      match sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ with
      | (⟨spl, sph⟩, ⟨sml, smh⟩) =>
        withDIvLo (fwiden (fsub curSi ⟨spl, sph⟩) siRemOne108Hi) fun s0 =>
        match s0 with
        | ⟨s0l, s0h⟩ =>
          withDIvLo (fwiden (fadd ⟨s0l, s0h⟩ ⟨sml, smh⟩) siRemOne108Hi) fun nx =>
          match nx with
          | ⟨nl, nh⟩ => (⟨nl, nh⟩, ⟨s0l, s0h⟩, Cs)

private lemma siStepDownFullStrict_eq (v0 : DIv) (cs : CIv) (curSi : DIv) :
    siStepDownFullStrict v0 cs curSi = siStepDownFull v0 cs curSi := by
  unfold siStepDownFullStrict siStepDownFull
  simp only [withDIvLo_eq, withCIvLo_eq, forcePolyLo_eq, siTaylorLoopStrict_eq]
def siMaclaurinPolyLoopStrict (S : Int) (q0 q1 q2 : DIv) : ℕ → ℕ → List DIv → List DIv → List DIv
  | 0, _, _, acc => acc
  | rem + 1, j, tPoly, acc =>
    let denom := (2 * j) * (2 * j + 1)
    forcePolyLo ((polyMulQuad S q0 q1 q2 tPoly).map (fun c => fdivNat (fneg c) denom)) fun tPoly' =>
    forcePolyLo (polyAddPad acc (tPoly'.map (fun c => fdivNat c (2 * j + 1)))) fun acc' =>
      siMaclaurinPolyLoopStrict S q0 q1 q2 rem (j + 1) tPoly' acc'

private lemma siMaclaurinPolyLoopStrict_eq (S : Int) (q0 q1 q2 : DIv) :
    ∀ (rem j : ℕ) (tPoly acc : List DIv),
      siMaclaurinPolyLoopStrict S q0 q1 q2 rem j tPoly acc =
      siMaclaurinPolyLoop S q0 q1 q2 rem j tPoly acc
  | 0, _, _, _ => rfl
  | rem + 1, j, tPoly, acc => by
    unfold siMaclaurinPolyLoopStrict siMaclaurinPolyLoop
    simp only [forcePolyLo_eq]
    exact siMaclaurinPolyLoopStrict_eq S q0 q1 q2 rem (j + 1) _ _

def siMaclaurinPolyUStrict (S : Int) (Delta vMk : DIv) (terms : ℕ) : List DIv :=
  withDIvLo Delta fun Delta =>
  withDIvLo vMk fun vMk =>
  withDIvLo (fsq S vMk) fun q0 =>
  withDIvLo (fneg (fscale 2 (fmul S vMk Delta))) fun q1 =>
  withDIvLo (fsq S Delta) fun q2 =>
  forcePolyLo [vMk, fneg Delta] fun init =>
    siMaclaurinPolyLoopStrict S q0 q1 q2 (terms - 1) 1 init init

private lemma siMaclaurinPolyUStrict_eq (S : Int) (Delta vMk : DIv) (terms : ℕ) :
    siMaclaurinPolyUStrict S Delta vMk terms = siMaclaurinPolyU S Delta vMk terms := by
  unfold siMaclaurinPolyUStrict siMaclaurinPolyU
  simp only [withDIvLo_eq, forcePolyLo_eq]
  exact siMaclaurinPolyLoopStrict_eq S _ _ _ _ _ _ _


def forceSiState {α : Type} : List (DIv × DIv) → (List (DIv × DIv) → α) → α
  | [], k => k []
  | (⟨pl, ph⟩, ⟨ml, mh⟩) :: rest, k =>
    forceInt pl fun pl' => forceInt ph fun ph' =>
    forceInt ml fun ml' => forceInt mh fun mh' =>
      forceSiState rest fun rest' => k ((⟨pl', ph'⟩, ⟨ml', mh'⟩) :: rest')

private lemma forceSiState_eq {α : Type} :
    ∀ (st : List (DIv × DIv)) (k : List (DIv × DIv) → α), forceSiState st k = k st
  | [], _ => rfl
  | (⟨_, _⟩, ⟨_, _⟩) :: rest, k => by unfold forceSiState; simp only [forceInt_eq]; rw [forceSiState_eq rest]

def initSiStateAux (b : ℕ) : ℕ → ℕ → List (DIv × DIv)
  | 0, _ => []
  | rem + 1, k => (getSiPlusBdy k b, getSiMinusBdy k b) :: initSiStateAux b rem (k + 1)

def initSiState (b : ℕ) : List (DIv × DIv) := initSiStateAux b certK 0

def withProd {α β γ : Type} (p : α × β) (k : α → β → γ) : γ :=
  Prod.casesOn p k

private lemma withProd_eq {α β γ : Type} (p : α × β) (k : α → β → γ) :
    withProd p k = k p.1 p.2 := by
  cases p; rfl

def forceBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  Bool.casesOn b (k false) (k true)

private lemma forceBool_eq {α : Type} (b : Bool) (k : Bool → α) :
    forceBool b k = k b := by
  cases b <;> rfl

def stepSiPlus (k m : ℕ) (curP : DIv) : Bool × DIv × List DIv × Int :=
  let mk := jumpMkArr.getD k 0
  withDIvLo (v0Plus108 k m) fun v0 =>
  forceBool (ile 1 v0.lo || ile v0.hi (-1)) fun nz =>
    let cs := rotN (vMkCosSinArr.getD k (⟨0, 0⟩, ⟨0, 0⟩)) ((m + mk + 1) % 4)
    withProd (siStepUpFullStrict v0 cs curP) fun nextP r1 =>
    withProd r1 fun s0 Cs =>
    forcePolyLo (s0 :: Cs.take 20) fun poly =>
    forceInt (Int.add siRemOne108Hi (sumAbsHi (Cs.drop 20))) fun rem =>
      (nz, nextP, poly, rem)

def stepSiMinus (k m : ℕ) (curM : DIv) : Bool × DIv × List DIv × Int :=
  let mk := jumpMkArr.getD k 0
  withDIvLo (v0Minus108 k m) fun v0 =>
  forceBool (ile 1 v0.lo || ile v0.hi (-1)) fun nz =>
    let rIdx := if m < mk then (mk - m) % 4 else (4 - (m - mk) % 4) % 4
    let cs := rotN (vMkCosSinArr.getD k (⟨0, 0⟩, ⟨0, 0⟩)) rIdx
    withProd (siStepDownFullStrict v0 cs curM) fun nextM r1 =>
    withProd r1 fun s0 Cs =>
    forcePolyLo (s0 :: altNeg (Cs.take 20) 1) fun poly =>
    forceInt (Int.add siRemOne108Hi (sumAbsHi (Cs.drop 20))) fun rem =>
      (nz, nextM, poly, rem)

def addSiLoopState (m : ℕ) :
    ℕ → List (DIv × DIv) → List DIv → List DIv → List Int →
    List DIv → Int → Option ℕ →
    Bool × List DIv × Int × Option ℕ × List (DIv × DIv)
  | _, [], _, _, _, poly, rem, jk => (true, poly, rem, jk, [])
  | k, (curP, curM) :: restSt, a :: restA, aDP :: restADP, aDPAbs :: restAbs, poly, rem, jk =>
    let mk := jumpMkArr.getD k 0
    withProd (stepSiPlus k m curP) fun okP rP1 =>
    withProd rP1 fun nextP rP2 =>
    withProd rP2 fun polyP remP =>
    forcePolyLo (polySubScaledStrict S108 aDP poly polyP) fun poly1 =>
    forceInt (Int.add rem (fmul S108 ⟨0, aDPAbs⟩ ⟨0, remP⟩).hi) fun rem1 =>
    if m = mk then
      withDIvLo (siRArr.getD k ⟨0, 0⟩) fun nextM =>
      withProd (addSiLoopState m (k + 1) restSt restA restADP restAbs poly1 rem1 (some k)) fun okRest rR1 =>
      withProd rR1 fun pOut rR2 =>
      withProd rR2 fun rOut rR3 =>
      withProd rR3 fun jkOut stRest =>
      forceBool (okP && okRest) fun okAll =>
        (okAll, pOut, rOut, jkOut, (nextP, nextM) :: stRest)
    else
      withProd (stepSiMinus k m curM) fun okM rM1 =>
      withProd rM1 fun nextM rM2 =>
      withProd rM2 fun polyM remM =>
      forcePolyLo (polySubScaledStrict S108 aDP poly1 polyM) fun poly2 =>
      forceInt (Int.add rem1 (fmul S108 ⟨0, aDPAbs⟩ ⟨0, remM⟩).hi) fun rem2 =>
      forcePolyLo (if m < mk then polyAddConst a poly2 else poly2) fun poly3 =>
      withProd (addSiLoopState m (k + 1) restSt restA restADP restAbs poly3 rem2 jk) fun okRest rR1 =>
      withProd rR1 fun pOut rR2 =>
      withProd rR2 fun rOut rR3 =>
      withProd rR3 fun jkOut stRest =>
      forceBool (okP && okM && okRest) fun okAll =>
        (okAll, pOut, rOut, jkOut, (nextP, nextM) :: stRest)
  | _, _ :: _, _, _, _, poly, rem, jk => (false, poly, rem, jk, [])

def fevalPolyStrictLo (S : Int) (u : DIv) : List DIv → DIv
  | [] => ⟨0, 0⟩
  | c :: cs =>
    withDIvLo (fevalPolyStrictLo S u cs) fun acc =>
    withDIvLo (fmul S u acc) fun m =>
      fadd c m

private lemma fevalPolyStrictLo_eq (S : Int) (u : DIv) : ∀ cs : List DIv, fevalPolyStrictLo S u cs = fevalPoly S u cs
  | [] => rfl
  | c :: cs => by
    unfold fevalPolyStrictLo fevalPoly
    simp only [withDIvLo_eq]
    rw [fevalPolyStrictLo_eq S u cs]

@[inline] def cdivPos (a S : Int) : Int := Int.neg (Int.ediv (Int.neg a) S)

def SH60 : Int := 1152921504606846976
def B48_lo_lit : Int := 330738037661599

@[inline] def fmulPt (S a : Int) (B : DIv) : DIv :=
  if ile 0 a then
    forceInt (Int.ediv (Int.mul a B.lo) S) fun lo =>
    forceInt (cdivPos (Int.mul a B.hi) S) fun hi => ⟨lo, hi⟩
  else
    forceInt (Int.ediv (Int.mul a B.hi) S) fun lo =>
    forceInt (cdivPos (Int.mul a B.lo) S) fun hi => ⟨lo, hi⟩

def fevalPolyPt (S mid : Int) : List DIv → DIv
  | [] => ⟨0, 0⟩
  | c :: cs =>
    withDIvLo (fevalPolyPt S mid cs) fun acc =>
    withDIvLo (fmulPt S mid acc) fun m =>
      fadd c m

def downDIv60 (I : DIv) : DIv :=
  forceInt (Int.ediv I.lo SH60) fun lo =>
  forceInt (cdivPos I.hi SH60) fun hi => ⟨lo, hi⟩

def downPoly60 : List DIv → List DIv
  | [] => []
  | c :: cs =>
    withDIvLo (downDIv60 c) fun c' =>
    forcePolyLo (downPoly60 cs) fun cs' => c' :: cs'

def polyDerivAux : List DIv → ℕ → List DIv
  | [], _ => []
  | c :: cs, k => fscale (Int.ofNat k) c :: polyDerivAux cs (k + 1)

def polyDeriv (p : List DIv) : List DIv :=
  match p with
  | [] => []
  | _ :: cs => polyDerivAux cs 1

@[inline] def calcUbPos (v0 v2 : DIv) (v1abs lin h2 : Int) : Int :=
  if ile v2.hi (-1) then
    let M := Int.neg v2.hi
    let qCap := cdivPos (Int.mul v1abs v1abs) (Int.mul 2 M)
    Int.add v0.hi (imin lin qCap)
  else
    let qUp := if ile v2.hi 0 then 0 else cdivPos (Int.mul v2.hi h2) (Int.mul 2 S48)
    Int.add (Int.add v0.hi lin) qUp

@[inline] def calcUbNeg (v0 v2 : DIv) (v1abs lin h2 : Int) : Int :=
  if ile 1 v2.lo then
    let M := v2.lo
    let qCap := cdivPos (Int.mul v1abs v1abs) (Int.mul 2 M)
    Int.add (Int.neg v0.lo) (imin lin qCap)
  else
    let qDn := if ile 0 v2.lo then 0 else cdivPos (Int.mul (Int.neg v2.lo) h2) (Int.mul 2 S48)
    Int.add (Int.add (Int.neg v0.lo) lin) qDn

def checkPolySubFast48 (margin : Int) (poly dpoly ddpoly : List DIv) (loU hiU : Int) : ℕ → Bool
  | 0 => false
  | dep + 1 =>
    forceInt (Int.ediv (Int.add loU hiU) 2) fun mid =>
    forceInt (imax (Int.sub mid loU) (Int.sub hiU mid)) fun h =>
    withDIvLo (fevalPolyPt S48 mid poly) fun v0 =>
    withDIvLo (fevalPolyPt S48 mid dpoly) fun v1 =>
    withDIvLo (fevalPolyStrictLo S48 ⟨loU, hiU⟩ ddpoly) fun v2 =>
    forceInt (fabsHi v1) fun v1abs =>
    forceInt (cdivPos (Int.mul v1abs h) S48) fun lin =>
    forceInt (cdivPos (Int.mul h h) S48) fun h2 =>
    forceInt (calcUbPos v0 v2 v1abs lin h2) fun ubPos =>
    forceInt (calcUbNeg v0 v2 v1abs lin h2) fun ubNeg =>
    forceInt (Int.add (imax ubPos ubNeg) margin) fun ub =>
    if ile ub B48_lo_lit then true
    else
      checkPolySubFast48 margin poly dpoly ddpoly loU mid dep &&
      checkPolySubFast48 margin poly dpoly ddpoly mid hiU dep

def checkLoCellAux (m : ℕ) (okSi : Bool) (poly1 : List DIv) (rem1 : Int) (jkOpt : Option ℕ) : Bool :=
  if !okSi then false
  else
    match jkOpt with
    | none =>
      forcePolyLo (downPoly60 poly1) fun p1 =>
      forceInt (cdivPos rem1 SH60) fun r1 =>
      forcePolyLo (polyDeriv p1) fun dp1 =>
      forcePolyLo (polyDeriv dp1) fun ddp1 =>
        checkPolySubFast48 r1 p1 dp1 ddp1 (-S48) S48 16
    | some kj =>
      withDIvLo (aDivPi108ArrLit.getD kj ⟨0, 0⟩) fun aDP =>
      forcePolyLo (siMaclaurinPolyUStrict S108 Delta108Lit (v0Minus108 kj m) 24) fun siPoly =>
      forcePolyLo (polySubScaledStrict S108 aDP poly1 siPoly) fun polyR =>
      forceInt (Int.add rem1 (fmul S108 ⟨0, fabsHi aDP⟩ ⟨0, siJumpRem108HiLit⟩).hi) fun remR =>
      forcePolyLo (polyAddConst (a108ArrLit.getD kj ⟨0, 0⟩) polyR) fun polyL =>
      withDIvLo (downDIv60 (DIv.ofRat S108 (Int.sub (Int.mul 64 (yNumArr.getD kj 0)) (Int.mul (Int.ofNat (2 * m + 1)) certDP)) certDP.toNat)) fun uj48 =>
      forceInt (cdivPos remR SH60) fun remR48 =>
      forcePolyLo (downPoly60 polyL) fun pL48 =>
      forcePolyLo (downPoly60 polyR) fun pR48 =>
        ile (-S48) uj48.lo && ile uj48.hi S48 &&
        forcePolyLo (polyDeriv pL48) (fun dpL => forcePolyLo (polyDeriv dpL) fun ddpL =>
          checkPolySubFast48 remR48 pL48 dpL ddpL (-S48) uj48.hi 16) &&
        forcePolyLo (polyDeriv pR48) (fun dpR => forcePolyLo (polyDeriv dpR) fun ddpR =>
          checkPolySubFast48 remR48 pR48 dpR ddpR uj48.lo S48 16)

def checkLoCellState (m : ℕ) (ngCS : NgGridLo CBall) (siState : List (DIv × DIv)) : Bool × List (DIv × DIv) :=
  forcePolyLo (buildCellPolyLo m ngCS) fun poly0 =>
  withProd (addSiLoopState m 0 siState a108ListLit aDivPi108ListLit aDivPiAbs108ListLit poly0 rem20_108HiLit none) fun okSi r1 =>
  withProd r1 fun poly1 r2 =>
  withProd r2 fun rem1 r3 =>
  withProd r3 fun jkOpt nextSt =>
  forceBool (checkLoCellAux m okSi poly1 rem1 jkOpt) fun ok =>
    (ok, nextSt)

private lemma checkLoCellState_eq (m : ℕ) (ngCS : NgGridLo CBall) (siState : List (DIv × DIv))
    {poly0 : List DIv} (hp0 : buildCellPolyLo m ngCS = poly0)
    {okSi : Bool} {poly1 : List DIv} {rem1 : Int} {jkOpt : Option ℕ} {nextSt : List (DIv × DIv)}
    (hloop : addSiLoopState m 0 siState a108ListLit aDivPi108ListLit aDivPiAbs108ListLit poly0 rem20_108HiLit none =
      (okSi, poly1, rem1, jkOpt, nextSt)) :
    checkLoCellState m ngCS siState = (checkLoCellAux m okSi poly1 rem1 jkOpt, nextSt) := by
  unfold checkLoCellState
  rw [hp0, forcePolyLo_eq, withProd_eq, hloop]
  simp only [withProd_eq, forceBool_eq]

def checkLoStepsState : ℕ → ℕ → NgGridLo CBall → List (DIv × DIv) → Bool
  | 0, _, _, _ => true
  | cnt + 1, m, ngCS, siState =>
    withProd (checkLoCellState m ngCS siState) fun ok nextSt =>
    ok &&
    if cnt = 0 then true else
      forceGridCBLo (ngStepGrid108 ngCS ngStepPowGrid108) fun ngNext =>
      forceSiState nextSt fun stNext =>
        checkLoStepsState cnt (m + 1) ngNext stNext

def checkLoBlock4 (b : ℕ) : Bool :=
  forceGridCBLo (ngEvalGrid108 (4 * b)) fun g0 =>
  forceSiState (initSiState b) fun s0 =>
    checkLoStepsState 4 (4 * b) g0 s0

private def rsDerivAux : List ℝ → ℕ → List ℝ
  | [], _ => []
  | c :: cs, k => ((k : ℕ) : ℝ) * c :: rsDerivAux cs (k + 1)

private def rsDeriv (rs : List ℝ) : List ℝ :=
  match rs with
  | [] => []
  | _ :: cs => rsDerivAux cs 1

private lemma le_cdivPos_mul {d : Int} (hd : 0 < d) (a : Int) :
    a ≤ cdivPos a d * d := by
  have hm := Int.mul_ediv_add_emod (-a) d
  have hnn := Int.emod_nonneg (-a) (ne_of_gt hd)
  change a ≤ (-((-a) / d)) * d
  nlinarith

private lemma ediv_mul_le {d : Int} (hd : 0 < d) (a : Int) :
    Int.ediv a d * d ≤ a := by
  have hm := Int.mul_ediv_add_emod a d
  have hnn := Int.emod_nonneg a (ne_of_gt hd)
  change (a / d) * d ≤ a
  nlinarith

private lemma SH60_pos : (0 : Int) < SH60 := by unfold SH60; norm_num
private lemma S48_pos_lo : (0 : Int) < S48 := by unfold S48; norm_num
private lemma S108_eq_SH60_mul_S48 : S108 = SH60 * S48 := by unfold S108 scale108 SH60 S48; norm_num

private lemma B48_lo_lit_le_B : (B48_lo_lit : ℝ) / (S48 : ℝ) ≤ B_bound := by
  unfold B48_lo_lit S48 B_bound; norm_num

private lemma mem_downDIv60 {I : DIv} {x : ℝ} (hx : I.Mem S108 x) :
    (downDIv60 I).Mem S48 x := by
  unfold downDIv60
  unfold DIv.Mem at hx ⊢
  simp only [forceInt_eq]
  have hSH_R : (0 : ℝ) < (SH60 : ℝ) := by exact_mod_cast SH60_pos
  have hS48_R : (0 : ℝ) < (S48 : ℝ) := by exact_mod_cast S48_pos_lo
  have hS108_R : (S108 : ℝ) = (SH60 : ℝ) * (S48 : ℝ) := by exact_mod_cast S108_eq_SH60_mul_S48
  have hlo : (Int.ediv I.lo SH60 : ℝ) * (SH60 : ℝ) ≤ (I.lo : ℝ) := by
    exact_mod_cast ediv_mul_le SH60_pos I.lo
  have hhi : (I.hi : ℝ) ≤ (cdivPos I.hi SH60 : ℝ) * (SH60 : ℝ) := by
    exact_mod_cast le_cdivPos_mul SH60_pos I.hi
  constructor
  · have h1 : (Int.ediv I.lo SH60 : ℝ) / (S48 : ℝ) ≤ (I.lo : ℝ) / (S108 : ℝ) := by
      rw [hS108_R, div_le_div_iff₀ hS48_R (mul_pos hSH_R hS48_R)]; nlinarith
    exact h1.trans hx.1
  · have h2 : (I.hi : ℝ) / (S108 : ℝ) ≤ (cdivPos I.hi SH60 : ℝ) / (S48 : ℝ) := by
      rw [hS108_R, div_le_div_iff₀ (mul_pos hSH_R hS48_R) hS48_R]; nlinarith
    exact hx.2.trans h2

private lemma downPoly60_length : ∀ p : List DIv, (downPoly60 p).length = p.length
  | [] => rfl
  | c :: cs => by
    unfold downPoly60; simp only [withDIvLo_eq, forcePolyLo_eq, List.length_cons]
    rw [downPoly60_length cs]

private lemma mem_downPoly60 :
    ∀ (p : List DIv) (rs : List ℝ) (hlen : p.length = rs.length),
      (∀ i (hi : i < p.length), (p[i]).Mem S108 (rs[i]'(hlen ▸ hi))) →
      ∀ i (hi : i < (downPoly60 p).length),
        ((downPoly60 p)[i]).Mem S48 (rs[i]'((downPoly60_length p).trans hlen ▸ hi))
  | [], [], _, _, _, hi => by simp [downPoly60] at hi
  | c :: cs, r :: rtail, hlen, hp, i, hi => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    cases i with
    | zero =>
      simp only [downPoly60, withDIvLo_eq, forcePolyLo_eq, List.getElem_cons_zero]
      exact mem_downDIv60 (hp 0 (by simp))
    | succ k =>
      simp only [downPoly60, withDIvLo_eq, forcePolyLo_eq, List.getElem_cons_succ]
      exact mem_downPoly60 cs rtail hlen (fun j hj => hp (j + 1) (by simpa using hj)) k
        (by simpa [downPoly60, withDIvLo_eq, forcePolyLo_eq] using hi)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

private lemma mem_fmulPt {S a : Int} (hS : 0 < S) {B : DIv} {b : ℝ} (hb : B.Mem S b) :
    (fmulPt S a B).Mem S (((a : ℝ) / (S : ℝ)) * b) := by
  unfold fmulPt
  unfold DIv.Mem at hb ⊢
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  split_ifs with ha
  · simp only [forceInt_eq]
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (ile_eq_true_iff _ _).mp ha
    have hloI : (Int.ediv (Int.mul a B.lo) S : ℝ) * (S : ℝ) ≤ (a : ℝ) * (B.lo : ℝ) := by
      have h : Int.ediv (Int.mul a B.lo) S * S ≤ a * B.lo := ediv_mul_le hS (Int.mul a B.lo)
      exact_mod_cast h
    have hhiI : (a : ℝ) * (B.hi : ℝ) ≤ (cdivPos (Int.mul a B.hi) S : ℝ) * (S : ℝ) := by
      have h : a * B.hi ≤ cdivPos (Int.mul a B.hi) S * S := le_cdivPos_mul hS (Int.mul a B.hi)
      exact_mod_cast h
    have h1 : (a : ℝ) / (S : ℝ) * ((B.lo : ℝ) / (S : ℝ)) ≤ (a : ℝ) / (S : ℝ) * b :=
      mul_le_mul_of_nonneg_left hb.1 (div_nonneg ha0 hSR.le)
    have h2 : (a : ℝ) / (S : ℝ) * b ≤ (a : ℝ) / (S : ℝ) * ((B.hi : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hb.2 (div_nonneg ha0 hSR.le)
    constructor
    · refine le_trans ?_ h1
      rw [div_mul_div_comm, div_le_div_iff₀ hSR (mul_pos hSR hSR)]; nlinarith
    · refine le_trans h2 ?_
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR]; nlinarith
  · simp only [forceInt_eq]
    have ha0 : (a : ℝ) ≤ 0 := by
      have : ¬ (0 ≤ a) := fun h => ha ((ile_eq_true_iff _ _).mpr h)
      exact_mod_cast (by omega : a ≤ 0)
    have hloI : (Int.ediv (Int.mul a B.hi) S : ℝ) * (S : ℝ) ≤ (a : ℝ) * (B.hi : ℝ) := by
      have h : Int.ediv (Int.mul a B.hi) S * S ≤ a * B.hi := ediv_mul_le hS (Int.mul a B.hi)
      exact_mod_cast h
    have hhiI : (a : ℝ) * (B.lo : ℝ) ≤ (cdivPos (Int.mul a B.lo) S : ℝ) * (S : ℝ) := by
      have h : a * B.lo ≤ cdivPos (Int.mul a B.lo) S * S := le_cdivPos_mul hS (Int.mul a B.lo)
      exact_mod_cast h
    have h1 : (a : ℝ) / (S : ℝ) * ((B.hi : ℝ) / (S : ℝ)) ≤ (a : ℝ) / (S : ℝ) * b :=
      mul_le_mul_of_nonpos_left hb.2 (div_nonpos_of_nonpos_of_nonneg ha0 hSR.le)
    have h2 : (a : ℝ) / (S : ℝ) * b ≤ (a : ℝ) / (S : ℝ) * ((B.lo : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonpos_left hb.1 (div_nonpos_of_nonpos_of_nonneg ha0 hSR.le)
    constructor
    · refine le_trans ?_ h1
      rw [div_mul_div_comm, div_le_div_iff₀ hSR (mul_pos hSR hSR)]; nlinarith
    · refine le_trans h2 ?_
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR]; nlinarith

private lemma mem_fevalPolyPt {S mid : Int} (hS : 0 < S) :
    ∀ (poly : List DIv) (rs : List ℝ) (hlen : poly.length = rs.length),
      (∀ i (hi : i < poly.length), (poly[i]).Mem S (rs[i]'(hlen ▸ hi))) →
      (fevalPolyPt S mid poly).Mem S
        (∑ i ∈ Finset.range rs.length, rs.getD i 0 * ((mid : ℝ) / (S : ℝ)) ^ i)
  | [], [], _, _ => by
    simp only [fevalPolyPt, List.length_nil, Finset.range_zero, Finset.sum_empty]
    unfold DIv.Mem; simp
  | c :: cs, r :: rtail, hlen, hp => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h0 : c.Mem S r := hp 0 (by simp)
    have hih := mem_fevalPolyPt (mid := mid) hS cs rtail hlen (fun i hi => hp (i + 1) (by simpa using hi))
    have hstep := DIv.mem_add h0 (mem_fmulPt (a := mid) hS hih)
    unfold fevalPolyPt
    simp only [withDIvLo_eq, fadd_eq]
    convert hstep using 1
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    have hsh : ∑ k ∈ Finset.range rtail.length, rtail.getD k 0 * ((mid : ℝ) / (S : ℝ)) ^ (k + 1) =
        ((mid : ℝ) / (S : ℝ)) * ∑ k ∈ Finset.range rtail.length, rtail.getD k 0 * ((mid : ℝ) / (S : ℝ)) ^ k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
    rw [hsh]; ring
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

private lemma div_sq_le_cdivPos {S : Int} (hS : 0 < S) (a : Int) :
    (a : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (cdivPos a S : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hleR : (a : ℝ) ≤ (cdivPos a S : ℝ) * (S : ℝ) := by exact_mod_cast le_cdivPos_mul hS a
  rw [div_le_div_iff₀ (mul_pos hSR hSR) hSR]
  nlinarith

private lemma mem_polyDerivAux {S : Int} :
    ∀ (p : List DIv) (rs : List ℝ) (k : ℕ) (hlen : p.length = rs.length),
      (∀ i (hi : i < p.length), (p[i]).Mem S (rs[i]'(hlen ▸ hi))) →
      ∃ hlenD : (polyDerivAux p k).length = (rsDerivAux rs k).length,
        ∀ i (hi : i < (polyDerivAux p k).length),
          ((polyDerivAux p k)[i]).Mem S ((rsDerivAux rs k)[i]'(hlenD ▸ hi))
  | [], [], _, _, _ => ⟨rfl, fun _ h => by simp [polyDerivAux] at h⟩
  | c :: cs, r :: rtail, k, hlen, hp => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨hlenD, hD⟩ := mem_polyDerivAux cs rtail (k + 1) hlen (fun i hi => hp (i + 1) (by simpa using hi))
    refine ⟨by simp [polyDerivAux, rsDerivAux, hlenD], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [polyDerivAux, rsDerivAux, List.getElem_cons_zero, fscale_eq]
      have hp0 : c.Mem S r := hp 0 (by simp)
      have hsc := DIv.mem_scale (Int.ofNat k) hp0
      convert hsc using 1
    | succ j =>
      simp only [polyDerivAux, rsDerivAux, List.getElem_cons_succ]
      exact hD j (by simpa [polyDerivAux] using hi)
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

private lemma mem_polyDeriv {S : Int} {p : List DIv} {rs : List ℝ} (hlen : p.length = rs.length)
    (hp : ∀ i (hi : i < p.length), (p[i]).Mem S (rs[i]'(hlen ▸ hi))) :
    ∃ hlenD : (polyDeriv p).length = (rsDeriv rs).length,
      ∀ i (hi : i < (polyDeriv p).length),
        ((polyDeriv p)[i]).Mem S ((rsDeriv rs)[i]'(hlenD ▸ hi)) := by
  cases p with
  | nil => cases rs with | nil => exact ⟨rfl, fun _ h => by simp [polyDeriv] at h⟩ | cons _ _ => simp at hlen
  | cons c cs =>
    cases rs with
    | nil => simp at hlen
    | cons r rtail =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact mem_polyDerivAux cs rtail 1 hlen (fun i hi => hp (i + 1) (by simpa using hi))

private lemma hasDerivAt_polyEvalAux (u : ℝ) :
    ∀ (rs : List ℝ) (k : ℕ),
      HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range rs.length, rs.getD i 0 * t ^ (i + k))
        (∑ i ∈ Finset.range (rsDerivAux rs k).length, (rsDerivAux rs k).getD i 0 * u ^ (i + k - 1)) u
  | [], _ => by simp [rsDerivAux]; exact hasDerivAt_const u 0
  | r :: rtail, k => by
    have hih := hasDerivAt_polyEvalAux u rtail (k + 1)
    have h0 : HasDerivAt (fun t : ℝ => r * t ^ k) (((k : ℕ) : ℝ) * r * u ^ (k - 1)) u := by
      have hp := (hasDerivAt_pow k u).const_mul r
      convert hp using 1; ring
    have hadd := h0.add hih
    convert hadd using 1
    · ext t
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
      rw [add_comm]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [show i + 1 + k = i + (k + 1) by omega]
    · simp only [rsDerivAux, List.length_cons]
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
      rw [add_comm]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [show i + 1 + k - 1 = i + (k + 1) - 1 by omega]

private lemma hasDerivAt_polyEval (rs : List ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range rs.length, rs.getD i 0 * t ^ i)
      (∑ i ∈ Finset.range (rsDeriv rs).length, (rsDeriv rs).getD i 0 * u ^ i) u := by
  cases rs with
  | nil => simp [rsDeriv]; exact hasDerivAt_const u 0
  | cons r0 rtail =>
    have htail := hasDerivAt_polyEvalAux u rtail 1
    have h0 : HasDerivAt (fun _ : ℝ => r0) 0 u := hasDerivAt_const u r0
    have hadd := h0.add htail
    convert hadd using 1
    · ext t
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      rw [add_comm]; rfl
    · simp only [rsDeriv, zero_add]
      apply Finset.sum_congr rfl; intro i _; simp

private lemma mvt_abs_sub_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    {a b m u h M : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hm1 : a ≤ m) (hm2 : m ≤ b) (hu1 : a ≤ u) (hu2 : u ≤ b)
    (hl : m - a ≤ h) (hr : b - m ≤ h)
    (hbnd : ∀ ξ, a ≤ ξ → ξ ≤ b → |f' ξ| ≤ M) :
    |f u - f m| ≤ M * h := by
  rcases lt_trichotomy u m with hlt | heq | hgt
  · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
    have hne : m - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hdiff : f u - f m = -(f' c * (m - u)) := by
      have h1 : f m - f u = f' c * (m - u) := by rw [hslope]; field_simp [hne]
      linarith
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul (hbnd c (by linarith) (by linarith)) (by linarith) (sub_nonneg.mpr hlt.le) hM
  · subst heq; rw [sub_self, abs_zero]; exact mul_nonneg hM hh
  · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
    have hne : u - m ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have hdiff : f u - f m = f' c * (u - m) := by rw [hslope]; field_simp [hne]
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
    exact mul_le_mul (hbnd c (by linarith) (by linarith)) (by linarith) (sub_nonneg.mpr hgt.le) hM

private lemma poly_le_of_taylor2_upper {f f' f'' : ℝ → ℝ}
    (hf' : ∀ t, HasDerivAt f (f' t) t) (hf'' : ∀ t, HasDerivAt f' (f'' t) t)
    {a b m u U2 : ℝ} (hm1 : a ≤ m) (hm2 : m ≤ b) (hu1 : a ≤ u) (hu2 : u ≤ b)
    (hU2 : ∀ ξ, a ≤ ξ → ξ ≤ b → f'' ξ ≤ U2) :
    f u ≤ f m + f' m * (u - m) + (U2 / 2) * (u - m) ^ 2 := by
  let ψ : ℝ → ℝ := fun t => f' t - f' m - U2 * (t - m)
  have hψ' : ∀ t, HasDerivAt ψ (f'' t - U2) t := by
    intro t
    have h1 : HasDerivAt (fun s => f' s - f' m) (f'' t) t := (hf'' t).sub_const (f' m)
    have h2 : HasDerivAt (fun s => U2 * (s - m)) U2 t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const m).const_mul U2
    exact h1.sub h2
  let φ : ℝ → ℝ := fun t => f t - f m - f' m * (t - m) - (U2 / 2) * (t - m) ^ 2
  have hφ' : ∀ t, HasDerivAt φ (ψ t) t := by
    intro t
    have h1 : HasDerivAt (fun s => f s - f m) (f' t) t := (hf' t).sub_const (f m)
    have h2 : HasDerivAt (fun s => f' m * (s - m)) (f' m) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const m).const_mul (f' m)
    have h3 : HasDerivAt (fun s => (U2 / 2) * (s - m) ^ 2) (U2 * (t - m)) t := by
      have hp := (((hasDerivAt_id' t).sub_const m).pow 2).const_mul (U2 / 2)
      convert hp using 1; ring
    exact (h1.sub h2).sub h3
  have hψm : ψ m = 0 := by dsimp only [ψ]; ring
  have hφm : φ m = 0 := by dsimp only [φ]; ring
  have hφ_le : φ u ≤ 0 := by
    rcases lt_trichotomy u m with hlt | heq | hgt
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope φ ψ hlt
          (fun t _ => (hφ' t).continuousAt.continuousWithinAt) (fun t _ => hφ' t)
      have hψc_nn : 0 ≤ ψ c := by
        obtain ⟨d, ⟨hd1, hd2⟩, hslope2⟩ := exists_hasDerivAt_eq_slope ψ (fun t => f'' t - U2) hc2
            (fun t _ => (hψ' t).continuousAt.continuousWithinAt) (fun t _ => hψ' t)
        have hne2 : m - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hc2)
        have hdiff2 : ψ m - ψ c = (f'' d - U2) * (m - c) := by rw [hslope2]; field_simp [hne2]
        have hd_le : f'' d - U2 ≤ 0 := sub_nonpos.mpr (hU2 d (by linarith) (by linarith))
        have : ψ m - ψ c ≤ 0 := by rw [hdiff2]; exact mul_nonpos_of_nonpos_of_nonneg hd_le (by linarith)
        linarith
      have hne : m - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hdiff : φ m - φ u = ψ c * (m - u) := by rw [hslope]; field_simp [hne]
      have : 0 ≤ φ m - φ u := by rw [hdiff]; exact mul_nonneg hψc_nn (by linarith)
      linarith
    · subst heq; linarith
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope φ ψ hgt
          (fun t _ => (hφ' t).continuousAt.continuousWithinAt) (fun t _ => hφ' t)
      have hψc_np : ψ c ≤ 0 := by
        obtain ⟨d, ⟨hd1, hd2⟩, hslope2⟩ := exists_hasDerivAt_eq_slope ψ (fun t => f'' t - U2) hc1
            (fun t _ => (hψ' t).continuousAt.continuousWithinAt) (fun t _ => hψ' t)
        have hne2 : c - m ≠ 0 := sub_ne_zero.mpr (ne_of_gt hc1)
        have hdiff2 : ψ c - ψ m = (f'' d - U2) * (c - m) := by rw [hslope2]; field_simp [hne2]
        have hd_le : f'' d - U2 ≤ 0 := sub_nonpos.mpr (hU2 d (by linarith) (by linarith))
        have : ψ c - ψ m ≤ 0 := by rw [hdiff2]; exact mul_nonpos_of_nonpos_of_nonneg hd_le (by linarith)
        linarith
      have hne : u - m ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have hdiff : φ u - φ m = ψ c * (u - m) := by rw [hslope]; field_simp [hne]
      have : φ u - φ m ≤ 0 := by rw [hdiff]; exact mul_nonpos_of_nonpos_of_nonneg hψc_np (by linarith)
      linarith
  dsimp only [φ] at hφ_le
  linarith

private lemma taylor2_signed_upper_bound {fm fp δ h V1 U2 : ℝ}
    (_hh : 0 ≤ h) (hV1_nn : 0 ≤ V1) (hfp : |fp| ≤ V1) (hd1 : -h ≤ δ) (hd2 : δ ≤ h) :
    (U2 < 0 → fm + fp * δ + (U2 / 2) * δ ^ 2 ≤ fm + min (V1 * h) (V1 ^ 2 / (2 * (-U2)))) ∧
    (U2 ≤ 0 → fm + fp * δ + (U2 / 2) * δ ^ 2 ≤ fm + V1 * h) ∧
    (0 ≤ U2 → fm + fp * δ + (U2 / 2) * δ ^ 2 ≤ fm + V1 * h + (U2 / 2) * h ^ 2) := by
  have hlin : fp * δ ≤ V1 * h := by
    have h1 : fp * δ ≤ |fp * δ| := le_abs_self _
    have h2 : |δ| ≤ h := abs_le.mpr ⟨hd1, hd2⟩
    rw [abs_mul] at h1
    exact h1.trans (mul_le_mul hfp h2 (abs_nonneg _) hV1_nn)
  have hsq_le : δ ^ 2 ≤ h ^ 2 := by nlinarith
  refine ⟨fun hU => ?_, fun hU => ?_, fun hU => ?_⟩
  · have hM : 0 < -U2 := neg_pos.mpr hU
    have h1 : fp * δ + (U2 / 2) * δ ^ 2 ≤ V1 * h := by
      have : (U2 / 2) * δ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg δ)
      linarith
    have h2 : fp * δ + (U2 / 2) * δ ^ 2 ≤ V1 ^ 2 / (2 * (-U2)) := by
      have hsq_fp : fp ^ 2 ≤ V1 ^ 2 := by
        rw [← sq_abs fp]; exact pow_le_pow_left₀ (abs_nonneg _) hfp 2
      have hcomp : fp * δ + (U2 / 2) * δ ^ 2 ≤ fp ^ 2 / (2 * (-U2)) := by
        rw [le_div_iff₀ (by linarith)]
        have hnn : 0 ≤ ((-U2) * δ - fp) ^ 2 := sq_nonneg _
        nlinarith
      have hdiv : fp ^ 2 / (2 * (-U2)) ≤ V1 ^ 2 / (2 * (-U2)) :=
        div_le_div_of_nonneg_right hsq_fp (by linarith)
      linarith
    have hmin : fp * δ + (U2 / 2) * δ ^ 2 ≤ min (V1 * h) (V1 ^ 2 / (2 * (-U2))) := le_min h1 h2
    linarith
  · have : (U2 / 2) * δ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg δ)
    linarith
  · have : (U2 / 2) * δ ^ 2 ≤ (U2 / 2) * h ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by linarith)
    linarith

private lemma abs_le_of_checkPolySubFast48_aux {margin : Int}
    {poly dpoly ddpoly : List DIv} {rs : List ℝ}
    (hlen : poly.length = rs.length)
    (hpoly : ∀ i (hi : i < poly.length), (poly[i]).Mem S48 (rs[i]'(hlen ▸ hi)))
    (hdlen : dpoly.length = (rsDeriv rs).length)
    (hdpoly : ∀ i (hi : i < dpoly.length), (dpoly[i]).Mem S48 ((rsDeriv rs)[i]'(hdlen ▸ hi)))
    (hddlen : ddpoly.length = (rsDeriv (rsDeriv rs)).length)
    (hddpoly : ∀ i (hi : i < ddpoly.length), (ddpoly[i]).Mem S48 ((rsDeriv (rsDeriv rs))[i]'(hddlen ▸ hi)))
    {y B : ℝ} (hB : (B48_lo_lit : ℝ) / (S48 : ℝ) ≤ B) :
    ∀ (dep : ℕ) (loU hiU : Int), loU ≤ hiU →
      checkPolySubFast48 margin poly dpoly ddpoly loU hiU dep = true →
      ∀ {u : ℝ}, (loU : ℝ) / (S48 : ℝ) ≤ u → u ≤ (hiU : ℝ) / (S48 : ℝ) →
      |y - ∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i| ≤ (margin : ℝ) / (S48 : ℝ) →
      |y| ≤ B
  | 0, _, _, _, hchk, _, _, _, _ => by simp [checkPolySubFast48] at hchk
  | dep + 1, loU, hiU, hlh, hchk, u, hlo, hhi, hrem => by
    unfold checkPolySubFast48 at hchk
    simp only [forceInt_eq, withDIvLo_eq] at hchk
    have hS : (0 : Int) < S48 := S48_pos_lo
    have hSR : (0 : ℝ) < (S48 : ℝ) := by exact_mod_cast hS
    set mid : Int := Int.ediv (Int.add loU hiU) 2
    set hI : Int := imax (Int.sub mid loU) (Int.sub hiU mid)
    have hlo_mid : loU ≤ mid := by
      have hm := Int.mul_ediv_add_emod (loU + hiU) 2
      have hnn := Int.emod_nonneg (loU + hiU) (by decide : (2 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos (loU + hiU) (by decide : (0 : Int) < 2)
      change loU ≤ (loU + hiU) / 2; omega
    have hmid_hi : mid ≤ hiU := by
      have hm := Int.mul_ediv_add_emod (loU + hiU) 2
      have hnn := Int.emod_nonneg (loU + hiU) (by decide : (2 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos (loU + hiU) (by decide : (0 : Int) < 2)
      change (loU + hiU) / 2 ≤ hiU; omega
    split_ifs at hchk with hub
    · have hI_l : mid - loU ≤ hI := by dsimp only [hI]; rw [imax_eq]; exact le_max_left _ _
      have hI_r : hiU - mid ≤ hI := by dsimp only [hI]; rw [imax_eq]; exact le_max_right _ _
      have hI_nn : 0 ≤ hI := by omega
      have hlo_midR : (loU : ℝ) / (S48 : ℝ) ≤ (mid : ℝ) / (S48 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlo_mid) hSR.le
      have hmid_hiR : (mid : ℝ) / (S48 : ℝ) ≤ (hiU : ℝ) / (S48 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmid_hi) hSR.le
      have hlR : (mid : ℝ) / (S48 : ℝ) - (loU : ℝ) / (S48 : ℝ) ≤ (hI : ℝ) / (S48 : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hI_l) hSR.le
      have hrR : (hiU : ℝ) / (S48 : ℝ) - (mid : ℝ) / (S48 : ℝ) ≤ (hI : ℝ) / (S48 : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hI_r) hSR.le
      have hhR : (0 : ℝ) ≤ (hI : ℝ) / (S48 : ℝ) := div_nonneg (by exact_mod_cast hI_nn) hSR.le
      have hd1 : -((hI : ℝ) / (S48 : ℝ)) ≤ u - (mid : ℝ) / (S48 : ℝ) := by linarith
      have hd2 : u - (mid : ℝ) / (S48 : ℝ) ≤ (hI : ℝ) / (S48 : ℝ) := by linarith
      let P : ℝ → ℝ := fun t => ∑ i ∈ Finset.range rs.length, rs.getD i 0 * t ^ i
      let P' : ℝ → ℝ := fun t => ∑ i ∈ Finset.range (rsDeriv rs).length, (rsDeriv rs).getD i 0 * t ^ i
      let P'' : ℝ → ℝ := fun t => ∑ i ∈ Finset.range (rsDeriv (rsDeriv rs)).length, (rsDeriv (rsDeriv rs)).getD i 0 * t ^ i
      set v0 : DIv := fevalPolyPt S48 mid poly
      set v1 : DIv := fevalPolyPt S48 mid dpoly
      set v2 : DIv := fevalPolyStrictLo S48 ⟨loU, hiU⟩ ddpoly
      have hv0 : v0.Mem S48 (P ((mid : ℝ) / (S48 : ℝ))) := mem_fevalPolyPt hS poly rs hlen hpoly
      have hv1 : v1.Mem S48 (P' ((mid : ℝ) / (S48 : ℝ))) := mem_fevalPolyPt hS dpoly (rsDeriv rs) hdlen hdpoly
      have hv2_mem : ∀ ξ, (loU : ℝ) / (S48 : ℝ) ≤ ξ → ξ ≤ (hiU : ℝ) / (S48 : ℝ) → v2.Mem S48 (P'' ξ) := by
        intro ξ hξ1 hξ2
        dsimp only [v2]; rw [fevalPolyStrictLo_eq, fevalPoly_eq]
        exact DIv.mem_evalPoly hS ⟨hξ1, hξ2⟩ ddpoly (rsDeriv (rsDeriv rs)) hddlen hddpoly
      set v1abs : Int := fabsHi v1
      have hv1_abs : |P' ((mid : ℝ) / (S48 : ℝ))| ≤ (v1abs : ℝ) / (S48 : ℝ) := by
        dsimp only [v1abs]; rw [fabsHi_eq]; exact DIv.abs_le_absHi hS hv1
      have hv1_nnR : (0 : ℝ) ≤ (v1abs : ℝ) / (S48 : ℝ) := (abs_nonneg _).trans hv1_abs
      set lin : Int := cdivPos (Int.mul v1abs hI) S48
      have hlin_le : ((v1abs : ℝ) / (S48 : ℝ)) * ((hI : ℝ) / (S48 : ℝ)) ≤ (lin : ℝ) / (S48 : ℝ) := by
        have h := div_sq_le_cdivPos hS (Int.mul v1abs hI)
        convert h using 1
        change _ = ((v1abs * hI : Int) : ℝ) / ((S48 : ℝ) * (S48 : ℝ))
        push_cast; ring
      set h2 : Int := cdivPos (Int.mul hI hI) S48
      have hh2_le : ((hI : ℝ) / (S48 : ℝ)) ^ 2 ≤ (h2 : ℝ) / (S48 : ℝ) := by
        have h := div_sq_le_cdivPos hS (Int.mul hI hI)
        convert h using 1
        change ((hI : ℝ) / (S48 : ℝ)) ^ 2 = ((hI * hI : Int) : ℝ) / ((S48 : ℝ) * (S48 : ℝ))
        push_cast; ring
      have hqCap_le : ∀ (M : Int), 0 < M →
          ((v1abs : ℝ) / (S48 : ℝ)) ^ 2 / (2 * ((M : ℝ) / (S48 : ℝ))) ≤
          (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 M) : ℝ) / (S48 : ℝ) := by
        intro M hM
        have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have h2M : (0 : Int) < Int.mul 2 M := by change 0 < 2 * M; omega
        have hleI : (v1abs : ℝ) * (v1abs : ℝ) ≤ (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 M) : ℝ) * (2 * (M : ℝ)) := by
          have h : v1abs * v1abs ≤ cdivPos (Int.mul v1abs v1abs) (Int.mul 2 M) * (2 * M) :=
            le_cdivPos_mul h2M (Int.mul v1abs v1abs)
          exact_mod_cast h
        have hLHS : ((v1abs : ℝ) / (S48 : ℝ)) ^ 2 / (2 * ((M : ℝ) / (S48 : ℝ))) =
            ((v1abs : ℝ) * (v1abs : ℝ)) / (2 * (M : ℝ) * (S48 : ℝ)) := by
          field_simp [hSR.ne', hMR.ne']
        rw [hLHS, div_le_div_iff₀ (by positivity) hSR]
        nlinarith
      have hqPos_le : ∀ (K : Int), 0 ≤ K →
          (((K : ℝ) / (S48 : ℝ)) / 2) * ((hI : ℝ) / (S48 : ℝ)) ^ 2 ≤
          (cdivPos (Int.mul K h2) (Int.mul 2 S48) : ℝ) / (S48 : ℝ) := by
        intro K hK
        have hKR : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have h2S : (0 : Int) < Int.mul 2 S48 := by change 0 < 2 * S48; omega
        have hleI : (K : ℝ) * (h2 : ℝ) ≤ (cdivPos (Int.mul K h2) (Int.mul 2 S48) : ℝ) * (2 * (S48 : ℝ)) := by
          have h : K * h2 ≤ cdivPos (Int.mul K h2) (Int.mul 2 S48) * (2 * S48) :=
            le_cdivPos_mul h2S (Int.mul K h2)
          exact_mod_cast h
        calc (((K : ℝ) / (S48 : ℝ)) / 2) * ((hI : ℝ) / (S48 : ℝ)) ^ 2
            ≤ (((K : ℝ) / (S48 : ℝ)) / 2) * ((h2 : ℝ) / (S48 : ℝ)) :=
              mul_le_mul_of_nonneg_left hh2_le (by positivity)
          _ = ((K : ℝ) * (h2 : ℝ)) / (2 * (S48 : ℝ) * (S48 : ℝ)) := by ring
          _ ≤ (cdivPos (Int.mul K h2) (Int.mul 2 S48) : ℝ) / (S48 : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hSR]; nlinarith
      set ubPos : Int := calcUbPos v0 v2 v1abs lin h2
      set ubNeg : Int := calcUbNeg v0 v2 v1abs lin h2
      have hPu_up : P u ≤ (ubPos : ℝ) / (S48 : ℝ) := by
        have htay := poly_le_of_taylor2_upper (hasDerivAt_polyEval rs) (hasDerivAt_polyEval (rsDeriv rs))
          hlo_midR hmid_hiR hlo hhi (fun ξ h1 h2 => (hv2_mem ξ h1 h2).2)
        have htb := taylor2_signed_upper_bound (fm := P ((mid : ℝ) / (S48 : ℝ))) (fp := P' ((mid : ℝ) / (S48 : ℝ)))
          (δ := u - (mid : ℝ) / (S48 : ℝ)) (h := (hI : ℝ) / (S48 : ℝ))
          (V1 := (v1abs : ℝ) / (S48 : ℝ)) (U2 := (v2.hi : ℝ) / (S48 : ℝ))
          hhR hv1_nnR hv1_abs hd1 hd2
        dsimp only [ubPos]; unfold calcUbPos
        split_ifs with hneg hz
        · have hv2_neg : v2.hi ≤ -1 := (ile_eq_true_iff _ _).mp hneg
          have hM_pos : 0 < Int.neg v2.hi := by change 0 < -v2.hi; omega
          have hU2_neg : (v2.hi : ℝ) / (S48 : ℝ) < 0 :=
            div_neg_of_neg_of_pos (by exact_mod_cast (by omega : v2.hi < 0)) hSR
          have h1 := htay.trans (htb.1 hU2_neg)
          have hnegR : -((v2.hi : ℝ) / (S48 : ℝ)) = ((Int.neg v2.hi : Int) : ℝ) / (S48 : ℝ) := by
            change -((v2.hi : ℝ) / (S48 : ℝ)) = ((-v2.hi : Int) : ℝ) / (S48 : ℝ); push_cast; rw [neg_div]
          rw [hnegR] at h1
          have hmin : min (((v1abs : ℝ) / (S48 : ℝ)) * ((hI : ℝ) / (S48 : ℝ)))
              (((v1abs : ℝ) / (S48 : ℝ)) ^ 2 / (2 * (((Int.neg v2.hi : Int) : ℝ) / (S48 : ℝ)))) ≤
              ((imin lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 (Int.neg v2.hi))) : Int) : ℝ) / (S48 : ℝ) := by
            rw [imin_eq]
            rcases le_total lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 (Int.neg v2.hi))) with hle | hle
            · rw [min_eq_left hle]; exact (min_le_left _ _).trans hlin_le
            · rw [min_eq_right hle]; exact (min_le_right _ _).trans (hqCap_le (Int.neg v2.hi) hM_pos)
          have hcast : ((Int.add v0.hi (imin lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 (Int.neg v2.hi)))) : Int) : ℝ) / (S48 : ℝ) =
              (v0.hi : ℝ) / (S48 : ℝ) + ((imin lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 (Int.neg v2.hi))) : Int) : ℝ) / (S48 : ℝ) := by
            change ((v0.hi + _ : Int) : ℝ) / (S48 : ℝ) = _; push_cast; rw [add_div]
          rw [hcast]; linarith [hv0.2, h1, hmin]
        · have hv2_le0 : v2.hi ≤ 0 := (ile_eq_true_iff _ _).mp hz
          have hU2_le0 : (v2.hi : ℝ) / (S48 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hv2_le0) hSR.le
          have h1 := htay.trans (htb.2.1 hU2_le0)
          have hcast : ((Int.add (Int.add v0.hi lin) 0 : Int) : ℝ) / (S48 : ℝ) =
              (v0.hi : ℝ) / (S48 : ℝ) + (lin : ℝ) / (S48 : ℝ) := by
            change ((v0.hi + lin + 0 : Int) : ℝ) / (S48 : ℝ) = _; push_cast; rw [add_zero, add_div]
          rw [hcast]; linarith [hv0.2, h1, hlin_le]
        · have hv2_pos : 0 ≤ v2.hi := by
            have : ¬ (v2.hi ≤ 0) := fun h => hz ((ile_eq_true_iff _ _).mpr h); omega
          have hU2_nn : 0 ≤ (v2.hi : ℝ) / (S48 : ℝ) :=
            div_nonneg (by exact_mod_cast hv2_pos) hSR.le
          have h1 := htay.trans (htb.2.2 hU2_nn)
          have hq := hqPos_le v2.hi hv2_pos
          have hcast : ((Int.add (Int.add v0.hi lin) (cdivPos (Int.mul v2.hi h2) (Int.mul 2 S48)) : Int) : ℝ) / (S48 : ℝ) =
              (v0.hi : ℝ) / (S48 : ℝ) + (lin : ℝ) / (S48 : ℝ) + (cdivPos (Int.mul v2.hi h2) (Int.mul 2 S48) : ℝ) / (S48 : ℝ) := by
            change ((v0.hi + lin + _ : Int) : ℝ) / (S48 : ℝ) = _; push_cast; rw [add_div, add_div]
          rw [hcast]; linarith [hv0.2, h1, hlin_le, hq]
      have hPu_dn : -P u ≤ (ubNeg : ℝ) / (S48 : ℝ) := by
        have htay := poly_le_of_taylor2_upper
          (f := fun t => -P t) (f' := fun t => -P' t) (f'' := fun t => -P'' t)
          (fun t => (hasDerivAt_polyEval rs t).neg) (fun t => (hasDerivAt_polyEval (rsDeriv rs) t).neg)
          hlo_midR hmid_hiR hlo hhi (fun ξ h1 h2 => neg_le_neg (hv2_mem ξ h1 h2).1)
        have htb := taylor2_signed_upper_bound (fm := -P ((mid : ℝ) / (S48 : ℝ))) (fp := -P' ((mid : ℝ) / (S48 : ℝ)))
          (δ := u - (mid : ℝ) / (S48 : ℝ)) (h := (hI : ℝ) / (S48 : ℝ))
          (V1 := (v1abs : ℝ) / (S48 : ℝ)) (U2 := -((v2.lo : ℝ) / (S48 : ℝ)))
          hhR hv1_nnR (by rwa [abs_neg]) hd1 hd2
        have hv0_neg : -P ((mid : ℝ) / (S48 : ℝ)) ≤ ((Int.neg v0.lo : Int) : ℝ) / (S48 : ℝ) := by
          change -P ((mid : ℝ) / (S48 : ℝ)) ≤ ((-v0.lo : Int) : ℝ) / (S48 : ℝ)
          push_cast; rw [neg_div]; exact neg_le_neg hv0.1
        dsimp only [ubNeg]; unfold calcUbNeg
        split_ifs with hpos hz
        · have hv2_pos : 1 ≤ v2.lo := (ile_eq_true_iff _ _).mp hpos
          have hM_pos : 0 < v2.lo := by omega
          have hU2_neg : -((v2.lo : ℝ) / (S48 : ℝ)) < 0 :=
            neg_lt_zero.mpr (div_pos (by exact_mod_cast hM_pos) hSR)
          have h1 := htay.trans (htb.1 hU2_neg)
          rw [neg_neg] at h1
          have hmin : min (((v1abs : ℝ) / (S48 : ℝ)) * ((hI : ℝ) / (S48 : ℝ)))
              (((v1abs : ℝ) / (S48 : ℝ)) ^ 2 / (2 * ((v2.lo : ℝ) / (S48 : ℝ)))) ≤
              ((imin lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 v2.lo)) : Int) : ℝ) / (S48 : ℝ) := by
            rw [imin_eq]
            rcases le_total lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 v2.lo)) with hle | hle
            · rw [min_eq_left hle]; exact (min_le_left _ _).trans hlin_le
            · rw [min_eq_right hle]; exact (min_le_right _ _).trans (hqCap_le v2.lo hM_pos)
          have hcast : ((Int.add (Int.neg v0.lo) (imin lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 v2.lo))) : Int) : ℝ) / (S48 : ℝ) =
              ((Int.neg v0.lo : Int) : ℝ) / (S48 : ℝ) + ((imin lin (cdivPos (Int.mul v1abs v1abs) (Int.mul 2 v2.lo)) : Int) : ℝ) / (S48 : ℝ) := by
            change ((Int.neg v0.lo + _ : Int) : ℝ) / (S48 : ℝ) = _; push_cast; rw [add_div]
          rw [hcast]; linarith [hv0_neg, h1, hmin]
        · have hv2_nn : 0 ≤ v2.lo := (ile_eq_true_iff _ _).mp hz
          have hU2_le0 : -((v2.lo : ℝ) / (S48 : ℝ)) ≤ 0 :=
            neg_nonpos.mpr (div_nonneg (by exact_mod_cast hv2_nn) hSR.le)
          have h1 := htay.trans (htb.2.1 hU2_le0)
          have hcast : ((Int.add (Int.add (Int.neg v0.lo) lin) 0 : Int) : ℝ) / (S48 : ℝ) =
              ((Int.neg v0.lo : Int) : ℝ) / (S48 : ℝ) + (lin : ℝ) / (S48 : ℝ) := by
            change ((Int.neg v0.lo + lin + 0 : Int) : ℝ) / (S48 : ℝ) = _; push_cast; rw [add_zero, add_div]
          rw [hcast]; linarith [hv0_neg, h1, hlin_le]
        · have hv2_neg : 0 ≤ Int.neg v2.lo := by
            have : ¬ (0 ≤ v2.lo) := fun h => hz ((ile_eq_true_iff _ _).mpr h)
            change 0 ≤ -v2.lo; omega
          have hnegR : -((v2.lo : ℝ) / (S48 : ℝ)) = ((Int.neg v2.lo : Int) : ℝ) / (S48 : ℝ) := by
            change -((v2.lo : ℝ) / (S48 : ℝ)) = ((-v2.lo : Int) : ℝ) / (S48 : ℝ); push_cast; rw [neg_div]
          have hU2_nn : 0 ≤ -((v2.lo : ℝ) / (S48 : ℝ)) := by
            rw [hnegR]; exact div_nonneg (by exact_mod_cast hv2_neg) hSR.le
          have h1 := htay.trans (htb.2.2 hU2_nn)
          rw [hnegR] at h1
          have hq := hqPos_le (Int.neg v2.lo) hv2_neg
          have hcast : ((Int.add (Int.add (Int.neg v0.lo) lin) (cdivPos (Int.mul (Int.neg v2.lo) h2) (Int.mul 2 S48)) : Int) : ℝ) / (S48 : ℝ) =
              ((Int.neg v0.lo : Int) : ℝ) / (S48 : ℝ) + (lin : ℝ) / (S48 : ℝ) + (cdivPos (Int.mul (Int.neg v2.lo) h2) (Int.mul 2 S48) : ℝ) / (S48 : ℝ) := by
            change ((Int.neg v0.lo + lin + _ : Int) : ℝ) / (S48 : ℝ) = _; push_cast; rw [add_div, add_div]
          rw [hcast]; linarith [hv0_neg, h1, hlin_le, hq]
      have hPu : |P u| ≤ (imax ubPos ubNeg : ℝ) / (S48 : ℝ) := by
        rw [abs_le, imax_eq]
        have h1 : (ubPos : ℝ) / (S48 : ℝ) ≤ ((max ubPos ubNeg : Int) : ℝ) / (S48 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast le_max_left ubPos ubNeg) hSR.le
        have h2 : (ubNeg : ℝ) / (S48 : ℝ) ≤ ((max ubPos ubNeg : Int) : ℝ) / (S48 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast le_max_right ubPos ubNeg) hSR.le
        exact ⟨by linarith, hPu_up.trans h1⟩
      have hub_le : (imax ubPos ubNeg : ℝ) / (S48 : ℝ) + (margin : ℝ) / (S48 : ℝ) ≤ (B48_lo_lit : ℝ) / (S48 : ℝ) := by
        have hleI : Int.add (imax ubPos ubNeg) margin ≤ B48_lo_lit := (ile_eq_true_iff _ _).mp hub
        have hleR : ((Int.add (imax ubPos ubNeg) margin : Int) : ℝ) / (S48 : ℝ) ≤ (B48_lo_lit : ℝ) / (S48 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hleI) hSR.le
        have hcast : ((Int.add (imax ubPos ubNeg) margin : Int) : ℝ) / (S48 : ℝ) =
            (imax ubPos ubNeg : ℝ) / (S48 : ℝ) + (margin : ℝ) / (S48 : ℝ) := by
          change ((imax ubPos ubNeg + margin : Int) : ℝ) / (S48 : ℝ) = _; push_cast; rw [add_div]
        rwa [hcast] at hleR
      have htri : |y| ≤ |P u| + |y - P u| := by
        have := abs_add_le (P u) (y - P u); simpa [add_sub_cancel] using this
      linarith
    · simp only [Bool.and_eq_true] at hchk
      by_cases hum : u ≤ (mid : ℝ) / (S48 : ℝ)
      · exact abs_le_of_checkPolySubFast48_aux hlen hpoly hdlen hdpoly hddlen hddpoly hB
          dep loU mid hlo_mid hchk.1 hlo hum hrem
      · exact abs_le_of_checkPolySubFast48_aux hlen hpoly hdlen hdpoly hddlen hddpoly hB
          dep mid hiU hmid_hi hchk.2 (le_of_not_ge hum) hhi hrem

private lemma abs_le_of_checkPolySubFast48_from108 {margin : Int}
    {poly : List DIv} {rs : List ℝ} (hlen : poly.length = rs.length)
    (hpoly : ∀ i (hi : i < poly.length), (poly[i]).Mem S108 (rs[i]'(hlen ▸ hi)))
    {y B : ℝ} (hB : (B48_lo_lit : ℝ) / (S48 : ℝ) ≤ B)
    (dep : ℕ) (loU hiU : Int) (hlh : loU ≤ hiU)
    (hchk : let p48 := downPoly60 poly
      checkPolySubFast48 (cdivPos margin SH60) p48 (polyDeriv p48) (polyDeriv (polyDeriv p48)) loU hiU dep = true)
    {u : ℝ} (hlo : (loU : ℝ) / (S48 : ℝ) ≤ u) (hhi : u ≤ (hiU : ℝ) / (S48 : ℝ))
    (hrem : |y - ∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i| ≤ (margin : ℝ) / (S108 : ℝ)) :
    |y| ≤ B := by
  have hlen48 : (downPoly60 poly).length = rs.length := (downPoly60_length poly).trans hlen
  have hpoly48 := mem_downPoly60 poly rs hlen hpoly
  obtain ⟨hdlen, hdpoly⟩ := mem_polyDeriv hlen48 hpoly48
  obtain ⟨hddlen, hddpoly⟩ := mem_polyDeriv hdlen hdpoly
  have hrem48 : |y - ∑ i ∈ Finset.range rs.length, (rs.getD i 0) * u ^ i| ≤
      (cdivPos margin SH60 : ℝ) / (S48 : ℝ) := by
    refine hrem.trans ?_
    have hSH_R : (0 : ℝ) < (SH60 : ℝ) := by exact_mod_cast SH60_pos
    have hS48_R : (0 : ℝ) < (S48 : ℝ) := by exact_mod_cast S48_pos_lo
    have hS108_R : (S108 : ℝ) = (SH60 : ℝ) * (S48 : ℝ) := by exact_mod_cast S108_eq_SH60_mul_S48
    have hm_le : (margin : ℝ) ≤ (cdivPos margin SH60 : ℝ) * (SH60 : ℝ) := by
      exact_mod_cast le_cdivPos_mul SH60_pos margin
    rw [hS108_R, div_le_div_iff₀ (mul_pos hSH_R hS48_R) hS48_R]; nlinarith
  exact abs_le_of_checkPolySubFast48_aux hlen48 hpoly48 hdlen hdpoly hddlen hddpoly hB
    dep loU hiU hlh hchk hlo hhi hrem48

private lemma jumpMk_inj : ∀ k1 k2 : Fin certK,
    jumpMkArr.getD k1.val 0 = jumpMkArr.getD k2.val 0 → k1 = k2 := by decide

private lemma abs_mul_rem_le {S : Int} (hS : 0 < S) {c r : ℝ} {C : DIv} {rI : Int}
    (hC : C.Mem S c) (hr0 : 0 ≤ r) (hr : r ≤ (rI : ℝ) / (S : ℝ)) :
    |c| * r ≤ ((fmul S ⟨0, fabsHi C⟩ ⟨0, rI⟩).hi : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hc : (⟨0, fabsHi C⟩ : DIv).Mem S |c| := ⟨by simp, by rw [fabsHi_eq]; exact DIv.abs_le_absHi hS hC⟩
  have hrm : (⟨0, rI⟩ : DIv).Mem S r := ⟨by simp [hr0], hr⟩
  have hm := DIv.mem_mul hS hc hrm
  rw [← fmul_eq] at hm
  exact hm.2

private noncomputable def termFullLo (x : ℝ) (k : Fin certK) : ℝ :=
  -(1 / Real.pi) * c97aCert.a k * (Si (48 * Real.pi * (c97aCert.y k + x)) + Si (48 * Real.pi * (c97aCert.y k - x))) +
  c97aCert.a k * (if |x| < c97aCert.y k then (1 : ℝ) else 0)

private noncomputable def termJumpLo (x : ℝ) (k : Fin certK) : ℝ :=
  -(1 / Real.pi) * c97aCert.a k * Si (48 * Real.pi * (c97aCert.y k + x))

private lemma hstep_cmp_lo {m : ℕ} {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (k : Fin certK) (hne : m ≠ jumpMkArr.getD k.val 0) :
    (if |((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64| < c97aCert.y k then (1 : ℝ) else 0) =
      if m < jumpMkArr.getD k.val 0 then (1 : ℝ) else 0 := by
  set x : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64
  have hx_nn : 0 ≤ x := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp only [x]; push_cast; linarith
  have hyb := jumpMk_bounds k
  have hy_eq : c97aCert.y k = (yNumArr.getD k.val 0 : ℝ) / (certDP : ℝ) := by
    rw [yNumArr_getD_eq k]; rfl
  have h64 : (certDP64 : ℝ) = (certDP : ℝ) / 64 := by unfold certDP64 certDP; norm_num
  have hlo_y : (jumpMkArr.getD k.val 0 : ℝ) / 32 < c97aCert.y k := by
    rw [hy_eq, div_lt_div_iff₀ (by norm_num) certDP_pos]
    have h1 : (2 * (jumpMkArr.getD k.val 0 : Int) * certDP64 : ℝ) < (yNumArr.getD k.val 0 : ℝ) := by
      exact_mod_cast hyb.2.1
    rw [show (2 * (jumpMkArr.getD k.val 0 : Int) * certDP64 : ℝ) =
        (jumpMkArr.getD k.val 0 : ℝ) * (certDP : ℝ) / 32 by push_cast; rw [h64]; ring] at h1
    linarith
  have hhi_y : c97aCert.y k < ((jumpMkArr.getD k.val 0 + 1 : ℕ) : ℝ) / 32 := by
    rw [hy_eq, div_lt_div_iff₀ certDP_pos (by norm_num)]
    have h1 : (yNumArr.getD k.val 0 : ℝ) < ((2 * (jumpMkArr.getD k.val 0 : Int) + 2) * certDP64 : ℝ) := by
      exact_mod_cast hyb.2.2
    rw [show ((2 * (jumpMkArr.getD k.val 0 : Int) + 2) * certDP64 : ℝ) =
        ((jumpMkArr.getD k.val 0 + 1 : ℕ) : ℝ) * (certDP : ℝ) / 32 by push_cast; rw [h64]; ring] at h1
    linarith
  rw [abs_of_nonneg hx_nn]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    have hge : jumpMkArr.getD k.val 0 + 1 ≤ m := by omega
    have hgeR : ((jumpMkArr.getD k.val 0 + 1 : ℕ) : ℝ) / 32 ≤ x := by
      have : ((jumpMkArr.getD k.val 0 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      dsimp only [x]; push_cast at this ⊢; linarith
    linarith
  · exfalso
    have hle : m + 1 ≤ jumpMkArr.getD k.val 0 := by omega
    have hleR : x ≤ (jumpMkArr.getD k.val 0 : ℝ) / 32 := by
      have : (m : ℝ) + 1 ≤ (jumpMkArr.getD k.val 0 : ℝ) := by exact_mod_cast hle
      dsimp only [x]; push_cast; linarith
    linarith
  · rfl

private def SiStateValid (m : ℕ) : ℕ → List (DIv × DIv) → Prop
  | k, [] => k = certK
  | k, (curP, curM) :: rest =>
    ∃ hk : k < certK,
      curP.Mem S108 (Si (48 * Real.pi * (c97aCert.y ⟨k, hk⟩ + (m : ℝ) / 32))) ∧
      curM.Mem S108 (Si (48 * Real.pi * (c97aCert.y ⟨k, hk⟩ - (m : ℝ) / 32))) ∧
      SiStateValid m (k + 1) rest

private lemma initSiState_valid {b : ℕ} (hb : b ≤ 80) :
    SiStateValid (4 * b) 0 (initSiState b) := by
  have haux : ∀ (rem k : ℕ), k + rem = certK → SiStateValid (4 * b) k (initSiStateAux b rem k) := by
    intro rem
    induction rem with
    | zero => intro k hk; unfold initSiStateAux SiStateValid; omega
    | succ rem ih =>
      intro k hk
      unfold initSiStateAux SiStateValid
      refine ⟨by omega, ?_, ?_, ih (k + 1) (by omega)⟩
      · exact siPlusBdy_mem ⟨k, by omega⟩ b hb
      · exact siMinusBdy_mem ⟨k, by omega⟩ b hb
  exact haux certK 0 rfl

private lemma stepSiPlus_spec (k : Fin certK) (m : ℕ) {curP : DIv}
    (hcurP : curP.Mem S108 (Si (48 * Real.pi * (c97aCert.y k + (m : ℝ) / 32))))
    (hok : (stepSiPlus k.val m curP).1 = true) :
    let res := stepSiPlus k.val m curP
    res.2.1.Mem S108 (Si (48 * Real.pi * (c97aCert.y k + ((m + 1 : ℕ) : ℝ) / 32))) ∧
    ∃ Pr : List ℝ, ∃ hlenP : res.2.2.1.length = Pr.length,
      (∀ i (hi : i < res.2.2.1.length), (res.2.2.1[i]).Mem S108 (Pr[i]'(hlenP ▸ hi))) ∧
      ∀ u : ℝ, |u| ≤ 1 →
        |Si (48 * Real.pi * (c97aCert.y k + (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64))) -
          ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i| ≤ (res.2.2.2 : ℝ) / (S108 : ℝ) := by
  unfold stepSiPlus at hok ⊢
  simp only [withDIvLo_eq, forceBool_eq, withProd_eq, siStepUpFullStrict_eq, forcePolyLo_eq, forceInt_eq, siRemOne108Hi_eq] at hok ⊢
  have hnz : 0 < (v0Plus108 k.val m).lo ∨ (v0Plus108 k.val m).hi < 0 := nz_of_ile_or hok
  have hcur' : curP.Mem S108 (Si (48 * Real.pi * (c97aCert.y k + ((2 * m + 1 : ℕ) : ℝ) / 64) - 3 * Real.pi / 4)) := by
    convert hcurP using 2; push_cast; ring
  have hst := mem_siStepUpFull (mem_v0Plus108 k m) hnz (cosSin_v0Plus_mem k m) hcur'
  have hnext : (siStepUpFull (v0Plus108 k.val m)
      (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) ((m + jumpMkArr.getD k.val 0 + 1) % 4)) curP).1.Mem S108
      (Si (48 * Real.pi * (c97aCert.y k + ((m + 1 : ℕ) : ℝ) / 32))) := by
    convert hst.1 using 2; push_cast; ring
  obtain ⟨Pr, hlen, hPm, hrem⟩ := si_taylor_trunc_bound
    (48 * Real.pi * (c97aCert.y k + ((2 * m + 1 : ℕ) : ℝ) / 64)) 1 (Or.inl rfl)
    hst.2.1 hst.2.2.1 hst.2.2.2
  simp only [↓reduceIte, one_mul] at hlen hPm hrem
  refine ⟨hnext, Pr, hlen, hPm, fun u hu => ?_⟩
  have harg : 48 * Real.pi * (c97aCert.y k + (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64)) =
      48 * Real.pi * (c97aCert.y k + ((2 * m + 1 : ℕ) : ℝ) / 64) + 3 * Real.pi / 4 * u := by ring
  rw [harg]; exact hrem u hu

private lemma stepSiMinus_spec (k : Fin certK) (m : ℕ) (hne : m ≠ jumpMkArr.getD k.val 0) {curM : DIv}
    (hcurM : curM.Mem S108 (Si (48 * Real.pi * (c97aCert.y k - (m : ℝ) / 32))))
    (hok : (stepSiMinus k.val m curM).1 = true) :
    let res := stepSiMinus k.val m curM
    res.2.1.Mem S108 (Si (48 * Real.pi * (c97aCert.y k - ((m + 1 : ℕ) : ℝ) / 32))) ∧
    ∃ Pr : List ℝ, ∃ hlenP : res.2.2.1.length = Pr.length,
      (∀ i (hi : i < res.2.2.1.length), (res.2.2.1[i]).Mem S108 (Pr[i]'(hlenP ▸ hi))) ∧
      ∀ u : ℝ, |u| ≤ 1 →
        |Si (48 * Real.pi * (c97aCert.y k - (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64))) -
          ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i| ≤ (res.2.2.2 : ℝ) / (S108 : ℝ) := by
  unfold stepSiMinus at hok ⊢
  simp only [withDIvLo_eq, forceBool_eq, withProd_eq, siStepDownFullStrict_eq, forcePolyLo_eq, forceInt_eq, siRemOne108Hi_eq] at hok ⊢
  have hnz : 0 < (v0Minus108 k.val m).lo ∨ (v0Minus108 k.val m).hi < 0 := nz_of_ile_or hok
  have hcur' : curM.Mem S108 (Si (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64) + 3 * Real.pi / 4)) := by
    convert hcurM using 2; push_cast; ring
  set rIdx := if m < jumpMkArr.getD k.val 0 then (jumpMkArr.getD k.val 0 - m) % 4
              else (4 - (m - jumpMkArr.getD k.val 0) % 4) % 4
  have hcs : (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) rIdx).Mem S108
      (Real.cos (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64)))
      (Real.sin (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64))) := by
    dsimp only [rIdx]
    split_ifs with hlt
    · exact cosSin_v0Minus_lt_mem k hlt
    · exact cosSin_v0Minus_gt_mem k (by omega)
  have hst := mem_siStepDownFull (mem_v0Minus108 k m) hnz hcs hcur'
  have hnext : (siStepDownFull (v0Minus108 k.val m)
      (rotN (vMkCosSinArr.getD k.val (⟨0, 0⟩, ⟨0, 0⟩)) rIdx) curM).1.Mem S108
      (Si (48 * Real.pi * (c97aCert.y k - ((m + 1 : ℕ) : ℝ) / 32))) := by
    convert hst.1 using 2; push_cast; ring
  obtain ⟨Pr, hlen, hPm, hrem⟩ := si_taylor_trunc_bound
    (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64)) (-1) (Or.inr rfl)
    hst.2.1 hst.2.2.1 hst.2.2.2
  have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
  simp only [hne1, ↓reduceIte] at hlen hPm hrem
  refine ⟨hnext, Pr, hlen, hPm, fun u hu => ?_⟩
  have harg : 48 * Real.pi * (c97aCert.y k - (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64)) =
      48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64) + (-1) * (3 * Real.pi / 4) * u := by ring
  rw [harg]; exact hrem u hu

private lemma mem_addSiLoopState {m : ℕ} {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    ∀ (curSt : List (DIv × DIv)) (aL aDPL : List DIv) (aDPAbsL : List Int)
      (k : ℕ) (poly : List DIv) (rem : Int) (jk : Option ℕ)
      (Pr : List ℝ) (target : ℝ),
      k + curSt.length = certK →
      (haL : aL.length = curSt.length) →
      (haDPL : aDPL.length = curSt.length) →
      (haAbsL : aDPAbsL.length = curSt.length) →
      (∀ j (hj : j < curSt.length),
        aL[j]'(haL ▸ hj) = a108At (k + j) ∧
        aDPL[j]'(haDPL ▸ hj) = aDivPi108At (k + j) ∧
        aDPAbsL[j]'(haAbsL ▸ hj) = fabsHi (aDivPi108At (k + j))) →
      SiStateValid m k curSt →
      (∀ kj, jk = some kj → kj < k ∧ jumpMkArr.getD kj 0 = m) →
      (jk = none → ∀ j < k, jumpMkArr.getD j 0 ≠ m) →
      (hlen : poly.length = Pr.length) →
      (∀ i (hi : i < poly.length), (poly[i]).Mem S108 (Pr[i]'(hlen ▸ hi))) →
      |target - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i| ≤ (rem : ℝ) / (S108 : ℝ) →
      (addSiLoopState m k curSt aL aDPL aDPAbsL poly rem jk).1 = true →
      let res := addSiLoopState m k curSt aL aDPL aDPAbsL poly rem jk
      SiStateValid (m + 1) k res.2.2.2.2 ∧
      ∃ Pr' : List ℝ, ∃ hlen' : res.2.1.length = Pr'.length,
        (∀ i (hi : i < res.2.1.length), (res.2.1[i]).Mem S108 (Pr'[i]'(hlen' ▸ hi))) ∧
        (∀ kj, res.2.2.2.1 = some kj → kj < certK ∧ jumpMkArr.getD kj 0 = m) ∧
        (res.2.2.2.1 = none → ∀ j : Fin certK, jumpMkArr.getD j.val 0 ≠ m) ∧
        |target + (∑ j ∈ Finset.range curSt.length, if h : k + j < certK then
            if m = jumpMkArr.getD (k + j) 0 then termJumpLo (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) ⟨k + j, h⟩
            else termFullLo (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) ⟨k + j, h⟩ else 0) -
          ∑ i ∈ Finset.range Pr'.length, Pr'.getD i 0 * u ^ i| ≤ (res.2.2.1 : ℝ) / (S108 : ℝ) := by
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
  set x : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64
  intro curSt
  induction curSt with
  | nil =>
    intro aL aDPL aDPAbsL k poly rem jk Pr target hkc _ _ _ _ hst hjkS hjkN hlen hPm hrem _
    dsimp only [addSiLoopState, SiStateValid] at hst ⊢
    refine ⟨hst, Pr, hlen, hPm, fun kj h => by obtain ⟨h1, h2⟩ := hjkS kj h; exact ⟨by omega, h2⟩,
      fun h j => hjkN h j.val (by omega), by simpa using hrem⟩
  | cons st0 restSt ih =>
    rcases st0 with ⟨curP, curM⟩
    intro aL aDPL aDPAbsL k poly rem jk Pr target hkc haL haDPL haAbsL hlists hst hjkS hjkN hlen hPm hrem hok
    cases aL with
    | nil => simp at haL
    | cons a restA =>
    cases aDPL with
    | nil => simp at haDPL
    | cons aDP restADP =>
    cases aDPAbsL with
    | nil => simp at haAbsL
    | cons aDPAbs restAbs =>
    have haL' : restA.length = restSt.length := by simpa using haL
    have haDPL' : restADP.length = restSt.length := by simpa using haDPL
    have haAbsL' : restAbs.length = restSt.length := by simpa using haAbsL
    obtain ⟨hklt, hcurP, hcurM, hstRest⟩ := hst
    have hl0 := hlists 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hl0
    obtain ⟨ha_eq, haDP_eq, haAbs_eq⟩ := hl0
    subst ha_eq; subst haDP_eq; subst haAbs_eq
    have hlists' : ∀ j (hj : j < restSt.length),
        restA[j]'(haL' ▸ hj) = a108At (k + 1 + j) ∧
        restADP[j]'(haDPL' ▸ hj) = aDivPi108At (k + 1 + j) ∧
        restAbs[j]'(haAbsL' ▸ hj) = fabsHi (aDivPi108At (k + 1 + j)) := by
      intro j hj
      have h := hlists (j + 1) (by simp; exact hj)
      simp only [List.getElem_cons_succ] at h
      rwa [show k + (j + 1) = k + 1 + j by omega] at h
    unfold addSiLoopState at hok ⊢
    simp only [withProd_eq, withDIvLo_eq, forceBool_eq, forcePolyLo_eq, forceInt_eq, polySubScaledStrict_eq] at hok ⊢
    obtain ⟨pP, hP_eq⟩ : ∃ v, stepSiPlus k m curP = v := ⟨stepSiPlus k m curP, rfl⟩
    rcases pP with ⟨okP, nextP, polyP, remP⟩
    simp only [hP_eq] at hok ⊢
    by_cases hjm : m = jumpMkArr.getD k 0
    · have hjm_t : (m = jumpMkArr.getD k 0) = True := propext ⟨fun _ => trivial, fun _ => hjm⟩
      simp only [hjm_t, ↓reduceIte, Bool.and_eq_true] at hok ⊢
      have hP_spec := stepSiPlus_spec ⟨k, hklt⟩ m hcurP (by change (stepSiPlus k m curP).1 = true; rw [hP_eq]; exact hok.1)
      dsimp only at hP_spec; simp only [hP_eq] at hP_spec
      obtain ⟨hnextP, Pp, hPpLen, hPpM, hPpRem⟩ := hP_spec
      obtain ⟨Pr1, hP1Len, hP1M, hP1Sum⟩ := mem_polySubScaled S108_pos (mem_aDivPi108At ⟨k, hklt⟩)
        poly polyP Pr Pp hlen hPpLen hPm hPpM
      have hr1 : |target + termJumpLo x ⟨k, hklt⟩ - ∑ i ∈ Finset.range Pr1.length, Pr1.getD i 0 * u ^ i| ≤
          ((Int.add rem (fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remP⟩).hi : Int) : ℝ) / (S108 : ℝ) := by
        rw [hP1Sum u]
        have hmul := abs_mul_rem_le S108_pos (mem_aDivPi108At ⟨k, hklt⟩) (abs_nonneg _) (hPpRem u hu_abs)
        have hrew : target + termJumpLo x ⟨k, hklt⟩ - ((∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) -
            (1 / Real.pi) * c97aCert.a ⟨k, hklt⟩ * (∑ i ∈ Finset.range Pp.length, Pp.getD i 0 * u ^ i)) =
            (target - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) -
            ((1 / Real.pi) * c97aCert.a ⟨k, hklt⟩) * (Si (48 * Real.pi * (c97aCert.y ⟨k, hklt⟩ + x)) -
              ∑ i ∈ Finset.range Pp.length, Pp.getD i 0 * u ^ i) := by unfold termJumpLo; ring
        rw [hrew]
        have hcast : ((Int.add rem (fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remP⟩).hi : Int) : ℝ) / (S108 : ℝ) =
            (rem : ℝ) / (S108 : ℝ) + ((fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remP⟩).hi : ℝ) / (S108 : ℝ) := by
          change ((rem + _ : Int) : ℝ) / (S108 : ℝ) = _; push_cast; rw [add_div]
        rw [hcast]
        calc |(target - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) -
                ((1 / Real.pi) * c97aCert.a ⟨k, hklt⟩) * (Si (48 * Real.pi * (c97aCert.y ⟨k, hklt⟩ + x)) -
                  ∑ i ∈ Finset.range Pp.length, Pp.getD i 0 * u ^ i)|
            ≤ |target - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i| +
              |((1 / Real.pi) * c97aCert.a ⟨k, hklt⟩) * (Si (48 * Real.pi * (c97aCert.y ⟨k, hklt⟩ + x)) -
                ∑ i ∈ Finset.range Pp.length, Pp.getD i 0 * u ^ i)| := abs_sub _ _
          _ = |target - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i| +
              |(1 / Real.pi) * c97aCert.a ⟨k, hklt⟩| * |Si (48 * Real.pi * (c97aCert.y ⟨k, hklt⟩ + x)) -
                ∑ i ∈ Finset.range Pp.length, Pp.getD i 0 * u ^ i| := by rw [abs_mul]
          _ ≤ _ := add_le_add hrem hmul
      obtain ⟨hSt', Pr', hLen', hM', hS', hN', hRem'⟩ :=
        ih restA restADP restAbs (k + 1) _ _ (some k) Pr1 (target + termJumpLo x ⟨k, hklt⟩)
          (by simp at hkc; omega) haL' haDPL' haAbsL' hlists' hstRest
          (fun kj h => by injection h with h; subst h; exact ⟨by omega, hjm.symm⟩)
          (fun h => by simp at h) hP1Len hP1M hr1 hok.2
      have hnextM : (siRArr.getD k ⟨0, 0⟩).Mem S108 (Si (48 * Real.pi * (c97aCert.y ⟨k, hklt⟩ - ((m + 1 : ℕ) : ℝ) / 32))) := by
        have hs := siR_mem ⟨k, hklt⟩
        rwa [← hjm] at hs
      refine ⟨⟨hklt, hnextP, hnextM, hSt'⟩, Pr', hLen', hM', hS', hN', ?_⟩
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero, hklt, dite_true, hjm_t, ite_true]
      have hsh : ∑ j ∈ Finset.range restSt.length, (if h : k + (j + 1) < certK then
            if m = jumpMkArr.getD (k + (j + 1)) 0 then termJumpLo x ⟨k + (j + 1), h⟩ else termFullLo x ⟨k + (j + 1), h⟩ else 0) =
          ∑ j ∈ Finset.range restSt.length, (if h : k + 1 + j < certK then
            if m = jumpMkArr.getD (k + 1 + j) 0 then termJumpLo x ⟨k + 1 + j, h⟩ else termFullLo x ⟨k + 1 + j, h⟩ else 0) := by
        apply Finset.sum_congr rfl; intro j _
        have heq : k + (j + 1) = k + 1 + j := by omega
        simp only [heq]
      rw [hsh]; convert hRem' using 2; ring
    · simp only [hjm, ↓reduceIte] at hok ⊢
      obtain ⟨pM, hM_eq⟩ : ∃ v, stepSiMinus k m curM = v := ⟨stepSiMinus k m curM, rfl⟩
      rcases pM with ⟨okM, nextM, polyM, remM⟩
      simp only [hM_eq] at hok ⊢
      simp only [Bool.and_eq_true] at hok
      have hP_spec := stepSiPlus_spec ⟨k, hklt⟩ m hcurP (by change (stepSiPlus k m curP).1 = true; rw [hP_eq]; exact hok.1.1)
      dsimp only at hP_spec; simp only [hP_eq] at hP_spec
      obtain ⟨hnextP, Pp, hPpLen, hPpM, hPpRem⟩ := hP_spec
      have hM_spec := stepSiMinus_spec ⟨k, hklt⟩ m hjm hcurM (by change (stepSiMinus k m curM).1 = true; rw [hM_eq]; exact hok.1.2)
      dsimp only at hM_spec; simp only [hM_eq] at hM_spec
      obtain ⟨hnextM, Pm, hPmLen, hPmM, hPmRem⟩ := hM_spec
      obtain ⟨Pr1, hP1Len, hP1M, hP1Sum⟩ := mem_polySubScaled S108_pos (mem_aDivPi108At ⟨k, hklt⟩)
        poly polyP Pr Pp hlen hPpLen hPm hPpM
      obtain ⟨Pr2, hP2Len, hP2M, hP2Sum⟩ := mem_polySubScaled S108_pos (mem_aDivPi108At ⟨k, hklt⟩)
        (polySubScaled S108 (aDivPi108At k) poly polyP) polyM
        Pr1 Pm hP1Len hPmLen hP1M hPmM
      set poly2 := polySubScaled S108 (aDivPi108At k) (polySubScaled S108 (aDivPi108At k) poly polyP) polyM
      have hP3 : ∃ Pr3 : List ℝ, ∃ h3L : (if m < jumpMkArr.getD k 0 then polyAddConst (a108At k) poly2 else poly2).length = Pr3.length,
          (∀ i (hi : i < (if m < jumpMkArr.getD k 0 then polyAddConst (a108At k) poly2 else poly2).length),
            ((if m < jumpMkArr.getD k 0 then polyAddConst (a108At k) poly2 else poly2)[i]).Mem S108 (Pr3[i]'(h3L ▸ hi))) ∧
          (∑ i ∈ Finset.range Pr3.length, Pr3.getD i 0 * u ^ i) =
            (∑ i ∈ Finset.range Pr2.length, Pr2.getD i 0 * u ^ i) +
            c97aCert.a ⟨k, hklt⟩ * (if m < jumpMkArr.getD k 0 then (1 : ℝ) else 0) := by
        split_ifs with hltm
        · obtain ⟨Pr3, h3L, h3M, h3S⟩ := mem_polyAddConst (mem_a108At ⟨k, hklt⟩) poly2 Pr2 hP2Len hP2M
          exact ⟨Pr3, h3L, h3M, by simpa using h3S u⟩
        · exact ⟨Pr2, hP2Len, hP2M, by simp⟩
      obtain ⟨Pr3, hP3Len, hP3M, hP3Sum⟩ := hP3
      have hr2 : |target + termFullLo x ⟨k, hklt⟩ - ∑ i ∈ Finset.range Pr3.length, Pr3.getD i 0 * u ^ i| ≤
          ((Int.add (Int.add rem (fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remP⟩).hi)
            (fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remM⟩).hi : Int) : ℝ) / (S108 : ℝ) := by
        rw [hP3Sum, hP2Sum u, hP1Sum u]
        have hmulP := abs_mul_rem_le S108_pos (mem_aDivPi108At ⟨k, hklt⟩) (abs_nonneg _) (hPpRem u hu_abs)
        have hmulM := abs_mul_rem_le S108_pos (mem_aDivPi108At ⟨k, hklt⟩) (abs_nonneg _) (hPmRem u hu_abs)
        have hsc := hstep_cmp_lo hu1 hu2 ⟨k, hklt⟩ hjm
        have hrew : target + termFullLo x ⟨k, hklt⟩ - (((∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) -
            (1 / Real.pi) * c97aCert.a ⟨k, hklt⟩ * (∑ i ∈ Finset.range Pp.length, Pp.getD i 0 * u ^ i)) -
            (1 / Real.pi) * c97aCert.a ⟨k, hklt⟩ * (∑ i ∈ Finset.range Pm.length, Pm.getD i 0 * u ^ i) +
            c97aCert.a ⟨k, hklt⟩ * (if m < jumpMkArr.getD k 0 then (1 : ℝ) else 0)) =
            (target - ∑ i ∈ Finset.range Pr.length, Pr.getD i 0 * u ^ i) -
            ((1 / Real.pi) * c97aCert.a ⟨k, hklt⟩) * (Si (48 * Real.pi * (c97aCert.y ⟨k, hklt⟩ + x)) -
              ∑ i ∈ Finset.range Pp.length, Pp.getD i 0 * u ^ i) -
            ((1 / Real.pi) * c97aCert.a ⟨k, hklt⟩) * (Si (48 * Real.pi * (c97aCert.y ⟨k, hklt⟩ - x)) -
              ∑ i ∈ Finset.range Pm.length, Pm.getD i 0 * u ^ i) := by
          unfold termFullLo; dsimp only [x]; rw [hsc]; ring
        rw [hrew]
        have hcast : ((Int.add (Int.add rem (fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remP⟩).hi)
            (fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remM⟩).hi : Int) : ℝ) / (S108 : ℝ) =
            (rem : ℝ) / (S108 : ℝ) +
            ((fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remP⟩).hi : ℝ) / (S108 : ℝ) +
            ((fmul S108 ⟨0, fabsHi (aDivPi108At k)⟩ ⟨0, remM⟩).hi : ℝ) / (S108 : ℝ) := by
          change ((rem + _ + _ : Int) : ℝ) / (S108 : ℝ) = _; push_cast; rw [add_div, add_div]
        rw [hcast]
        have htri : ∀ z1 z2 z3 : ℝ, |z1 - z2 - z3| ≤ |z1| + |z2| + |z3| := fun z1 z2 z3 =>
          (abs_sub (z1 - z2) z3).trans (add_le_add (abs_sub z1 z2) (le_refl |z3|))
        refine (htri _ _ _).trans ?_
        rw [abs_mul ((1 / Real.pi) * c97aCert.a ⟨k, hklt⟩), abs_mul ((1 / Real.pi) * c97aCert.a ⟨k, hklt⟩)]
        exact add_le_add (add_le_add hrem hmulP) hmulM
      obtain ⟨hSt', Pr', hLen', hM', hS', hN', hRem'⟩ :=
        ih restA restADP restAbs (k + 1) _ _ jk Pr3 (target + termFullLo x ⟨k, hklt⟩)
          (by simp at hkc; omega) haL' haDPL' haAbsL' hlists' hstRest
          (fun kj h => by obtain ⟨h1, h2⟩ := hjkS kj h; exact ⟨by omega, h2⟩)
          (fun h j hj => if heq : j = k then heq ▸ Ne.symm hjm else hjkN h j (by omega))
          hP3Len hP3M hr2 hok.2
      refine ⟨⟨hklt, hnextP, hnextM, hSt'⟩, Pr', hLen', hM', hS', hN', ?_⟩
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero, hklt, dite_true, hjm, ite_false]
      have hsh : ∑ j ∈ Finset.range restSt.length, (if h : k + (j + 1) < certK then
            if m = jumpMkArr.getD (k + (j + 1)) 0 then termJumpLo x ⟨k + (j + 1), h⟩ else termFullLo x ⟨k + (j + 1), h⟩ else 0) =
          ∑ j ∈ Finset.range restSt.length, (if h : k + 1 + j < certK then
            if m = jumpMkArr.getD (k + 1 + j) 0 then termJumpLo x ⟨k + 1 + j, h⟩ else termFullLo x ⟨k + 1 + j, h⟩ else 0) := by
        apply Finset.sum_congr rfl; intro j _
        have heq : k + (j + 1) = k + 1 + j := by omega
        simp only [heq]
      rw [hsh]; convert hRem' using 2; ring

private lemma abs_hTotal_le_B_jump_case {m kj : ℕ} (hkj_lt : kj < certK)
    (hkj_eq : jumpMkArr.getD kj 0 = m)
    {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hne_y : ∀ k : Fin certK, ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64 ≠ c97aCert.y k)
    {poly1 : List DIv} {rem1 : Int} {Pr1 : List ℝ}
    (hP1Len : poly1.length = Pr1.length)
    (hP1M : ∀ i (hi : i < poly1.length), (poly1[i]).Mem S108 (Pr1[i]'(hP1Len ▸ hi)))
    (hRem1 : |c97aCert.hCore (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) +
        (∑ j ∈ Finset.range certK, if h : 0 + j < certK then
          if m = jumpMkArr.getD (0 + j) 0 then termJumpLo (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) ⟨0 + j, h⟩
          else termFullLo (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) ⟨0 + j, h⟩ else 0) -
        ∑ i ∈ Finset.range Pr1.length, Pr1.getD i 0 * u ^ i| ≤ (rem1 : ℝ) / (S108 : ℝ))
    (htot_eq : c97aCert.hTotal (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) =
        c97aCert.hCore (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) +
        ∑ k : Fin certK, termFullLo (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) k)
    {siPoly : List DIv} (hsi_eq : siMaclaurinPolyU S108 Delta108 (v0Minus108 kj m) 24 = siPoly)
    {uj48 : DIv} (huj_eq : downDIv60 (DIv.ofRat S108 (Int.sub (Int.mul 64 (yNumArr.getD kj 0)) (Int.mul (Int.ofNat (2 * m + 1)) certDP)) certDP.toNat) = uj48)
    (hlo_chk : -S48 ≤ uj48.lo) (hhi_chk : uj48.hi ≤ S48)
    (hchkL : let pL := downPoly60 (polyAddConst (a108At kj) (polySubScaled S108 (aDivPi108At kj) poly1 siPoly))
      checkPolySubFast48
        (cdivPos (Int.add rem1 (fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi) SH60)
        pL (polyDeriv pL) (polyDeriv (polyDeriv pL)) (-S48) uj48.hi 16 = true)
    (hchkR : let pR := downPoly60 (polySubScaled S108 (aDivPi108At kj) poly1 siPoly)
      checkPolySubFast48
        (cdivPos (Int.add rem1 (fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi) SH60)
        pR (polyDeriv pR) (polyDeriv (polyDeriv pR)) uj48.lo S48 16 = true) :
    |c97aCert.hTotal (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64)| ≤ B_bound := by
  set x : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
  have hx_nn : 0 ≤ x := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp only [x]; push_cast; linarith
  have hSR : (S108 : ℝ) ≠ 0 := by exact_mod_cast S108_pos.ne'
  let fkj : Fin certK := ⟨kj, hkj_lt⟩
  have hsum_split : (∑ j ∈ Finset.range certK, if h : 0 + j < certK then
        if m = jumpMkArr.getD (0 + j) 0 then termJumpLo x ⟨0 + j, h⟩ else termFullLo x ⟨0 + j, h⟩ else 0) =
      (∑ k : Fin certK, termFullLo x k) -
      (-(1 / Real.pi) * c97aCert.a fkj * Si (48 * Real.pi * (c97aCert.y fkj - x)) +
       c97aCert.a fkj * (if |x| < c97aCert.y fkj then (1 : ℝ) else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hdiff : ∀ k : Fin certK,
        (if h : 0 + k.val < certK then
          if m = jumpMkArr.getD (0 + k.val) 0 then termJumpLo x ⟨0 + k.val, h⟩ else termFullLo x ⟨0 + k.val, h⟩ else 0) =
        termFullLo x k - if k = fkj then
          (-(1 / Real.pi) * c97aCert.a fkj * Si (48 * Real.pi * (c97aCert.y fkj - x)) +
           c97aCert.a fkj * (if |x| < c97aCert.y fkj then (1 : ℝ) else 0)) else 0 := by
      intro k
      simp only [Nat.zero_add, k.isLt, dite_true]
      by_cases hk : k = fkj
      · subst hk; dsimp only [fkj]; simp only [hkj_eq.symm, ite_true]; unfold termJumpLo termFullLo; ring
      · have hne : m ≠ jumpMkArr.getD k.val 0 := by
          intro heq; exact hk (jumpMk_inj k fkj (by rw [← heq, hkj_eq]))
        simp only [hne, hk, ite_false, sub_zero]
    simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set v₀ : ℝ := 48 * Real.pi * (c97aCert.y fkj - ((2 * m + 1 : ℕ) : ℝ) / 64)
  obtain ⟨SiPr, hSiLen, hSiM, hSiRem⟩ := mem_siMaclaurinPolyU S108_pos mem_Delta108 (mem_v0Minus108 ⟨kj, hkj_lt⟩ m) (terms := 24) (by decide)
  simp only [hsi_eq] at hSiLen hSiM
  have hv_lt5 : |v₀ - (3 * Real.pi / 4) * u| ≤ 5 := by
    have hyb := jumpMk_bounds fkj
    have hy_eq : c97aCert.y fkj = (yNumArr.getD kj 0 : ℝ) / (certDP : ℝ) := by
      rw [yNumArr_getD_eq fkj]; rfl
    have h64 : (certDP64 : ℝ) = (certDP : ℝ) / 64 := by unfold certDP64 certDP; norm_num
    have h1 : (2 * (m : Int) * certDP64 : ℝ) < (yNumArr.getD kj 0 : ℝ) := by rw [← hkj_eq]; exact_mod_cast hyb.2.1
    have h2 : (yNumArr.getD kj 0 : ℝ) < ((2 * (m : Int) + 2) * certDP64 : ℝ) := by rw [← hkj_eq]; exact_mod_cast hyb.2.2
    have hyl : (m : ℝ) / 32 < c97aCert.y fkj := by
      rw [hy_eq, div_lt_div_iff₀ (by norm_num) certDP_pos]
      rw [show (2 * (m : Int) * certDP64 : ℝ) = (m : ℝ) * (certDP : ℝ) / 32 by push_cast; rw [h64]; ring] at h1; linarith
    have hyu : c97aCert.y fkj < ((m : ℝ) + 1) / 32 := by
      rw [hy_eq, div_lt_div_iff₀ certDP_pos (by norm_num)]
      rw [show ((2 * (m : Int) + 2) * certDP64 : ℝ) = ((m : ℝ) + 1) * (certDP : ℝ) / 32 by push_cast; rw [h64]; ring] at h2; linarith
    have hpi4 : Real.pi < 32 / 10 := by
      have hlt := pi_lt_108
      have hnum : (pi108_hi : ℝ) / (scale108 : ℝ) < 32 / 10 := by unfold pi108_hi scale108; norm_num
      linarith
    have hv0_abs : |v₀| ≤ 3 * Real.pi / 4 := by
      dsimp only [v₀]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 48 * Real.pi)]
      have hd : |c97aCert.y fkj - ((2 * m + 1 : ℕ) : ℝ) / 64| ≤ 1 / 64 := by
        rw [abs_le]; push_cast; constructor <;> linarith only [hyl, hyu]
      calc 48 * Real.pi * |c97aCert.y fkj - ((2 * m + 1 : ℕ) : ℝ) / 64|
          ≤ 48 * Real.pi * (1 / 64) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = 3 * Real.pi / 4 := by ring
    have hdu_abs : |(3 * Real.pi / 4) * u| ≤ 3 * Real.pi / 4 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi / 4)]
      exact mul_le_of_le_one_right (by positivity) hu_abs
    exact (abs_sub _ _).trans (by linarith only [hv0_abs, hdu_abs, hpi4])
  have hSiRem_u : |Si (48 * Real.pi * (c97aCert.y fkj - x)) -
      ∑ i ∈ Finset.range SiPr.length, SiPr.getD i 0 * u ^ i| ≤ (siJumpRem108.hi : ℝ) / (S108 : ℝ) := by
    have harg : 48 * Real.pi * (c97aCert.y fkj - x) = v₀ - (3 * Real.pi / 4) * u := by
      dsimp only [v₀, x]; ring
    rw [harg]
    refine (hSiRem u).trans ?_
    have hpow : |v₀ - (3 * Real.pi / 4) * u| ^ 49 ≤ (5 : ℝ) ^ 49 := pow_le_pow_left₀ (abs_nonneg _) hv_lt5 49
    exact (div_le_div_of_nonneg_right hpow (by positivity)).trans mem_siJumpRem108.2
  obtain ⟨PrR, hPrRLen, hPrRM, hPrRSum⟩ := mem_polySubScaled S108_pos (mem_aDivPi108At fkj)
    poly1 siPoly Pr1 SiPr hP1Len hSiLen hP1M hSiM
  obtain ⟨PrL, hPrLLen, hPrLM, hPrLSum⟩ := mem_polyAddConst (mem_a108At fkj) _ PrR hPrRLen hPrRM
  have huj_mem : uj48.Mem S48 (64 * (c97aCert.y fkj - ((2 * m + 1 : ℕ) : ℝ) / 64)) := by
    rw [← huj_eq]
    apply mem_downDIv60
    have h := DIv.mem_ofRat S108_pos (Int.sub (Int.mul 64 (yNumArr.getD kj 0)) (Int.mul (Int.ofNat (2 * m + 1)) certDP))
      (q := certDP.toNat) (by decide)
    convert h using 1
    have hy : c97aCert.y fkj = (yNumArr.getD kj 0 : ℝ) / (certDP : ℝ) := by
      rw [yNumArr_getD_eq fkj]; rfl
    have hdp : ((certDP.toNat : ℕ) : ℝ) = (certDP : ℝ) := by unfold certDP; norm_num
    rw [hy, hdp]; change _ = ((64 * yNumArr.getD kj 0 - ((2 * m + 1 : ℕ) : Int) * certDP : Int) : ℝ) / (certDP : ℝ)
    push_cast; field_simp [certDP_pos.ne']
  have hS48R : (S48 : ℝ) ≠ 0 := by exact_mod_cast S48_pos_lo.ne'
  have hmulJ := abs_mul_rem_le S108_pos (mem_aDivPi108At fkj) (abs_nonneg _) hSiRem_u
  have hcastRem : ((Int.add rem1 (fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi : Int) : ℝ) / (S108 : ℝ) =
      (rem1 : ℝ) / (S108 : ℝ) + ((fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi : ℝ) / (S108 : ℝ) := by
    change ((rem1 + _ : Int) : ℝ) / (S108 : ℝ) = _; push_cast; rw [add_div]
  rcases lt_or_gt_of_ne (hne_y fkj) with hx_lt | hx_gt
  · have hu_le_uj : u ≤ (uj48.hi : ℝ) / (S48 : ℝ) := by
      have hlt : u < 64 * (c97aCert.y fkj - ((2 * m + 1 : ℕ) : ℝ) / 64) := by dsimp only [x] at hx_lt; linarith
      exact hlt.le.trans huj_mem.2
    have hremL : |c97aCert.hTotal x - ∑ i ∈ Finset.range PrL.length, PrL.getD i 0 * u ^ i| ≤
        ((Int.add rem1 (fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi : Int) : ℝ) / (S108 : ℝ) := by
      rw [hPrLSum u, hPrRSum u, htot_eq, hcastRem]
      rw [hsum_split] at hRem1
      have hstep1 : (if |x| < c97aCert.y fkj then (1 : ℝ) else 0) = 1 := by
        simp only [abs_of_nonneg hx_nn, hx_lt, ↓reduceIte]
      rw [hstep1, mul_one] at hRem1
      have hrew : c97aCert.hCore x + ∑ k : Fin certK, termFullLo x k -
          ((∑ i ∈ Finset.range Pr1.length, Pr1.getD i 0 * u ^ i) -
            (1 / Real.pi) * c97aCert.a fkj * (∑ i ∈ Finset.range SiPr.length, SiPr.getD i 0 * u ^ i) + c97aCert.a fkj) =
          (c97aCert.hCore x + ((∑ k : Fin certK, termFullLo x k) -
            (-(1 / Real.pi) * c97aCert.a fkj * Si (48 * Real.pi * (c97aCert.y fkj - x)) + c97aCert.a fkj)) -
            ∑ i ∈ Finset.range Pr1.length, Pr1.getD i 0 * u ^ i) -
          ((1 / Real.pi) * c97aCert.a fkj) * (Si (48 * Real.pi * (c97aCert.y fkj - x)) -
            ∑ i ∈ Finset.range SiPr.length, SiPr.getD i 0 * u ^ i) := by ring
      rw [hrew]
      exact (abs_sub _ _).trans (by rw [abs_mul]; linarith [hRem1, hmulJ])
    have huj_lh : uj48.lo ≤ uj48.hi := div_le_of_mem S48_pos_lo huj_mem
    exact abs_le_of_checkPolySubFast48_from108 hPrLLen hPrLM B48_lo_lit_le_B 16 (-S48) uj48.hi
      (le_trans hlo_chk huj_lh) hchkL
      (by push_cast; rw [neg_div, div_self hS48R]; exact hu1)
      hu_le_uj hremL
  · have huj_le_u : (uj48.lo : ℝ) / (S48 : ℝ) ≤ u := by
      have hgt : 64 * (c97aCert.y fkj - ((2 * m + 1 : ℕ) : ℝ) / 64) < u := by dsimp only [x] at hx_gt; linarith
      exact huj_mem.1.trans hgt.le
    have hremR : |c97aCert.hTotal x - ∑ i ∈ Finset.range PrR.length, PrR.getD i 0 * u ^ i| ≤
        ((Int.add rem1 (fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi : Int) : ℝ) / (S108 : ℝ) := by
      rw [hPrRSum u, htot_eq, hcastRem]
      rw [hsum_split] at hRem1
      have hstep0 : (if |x| < c97aCert.y fkj then (1 : ℝ) else 0) = 0 := by
        simp only [abs_of_nonneg hx_nn, not_lt.mpr hx_gt.le, ↓reduceIte]
      rw [hstep0, mul_zero, add_zero] at hRem1
      have hrew : c97aCert.hCore x + ∑ k : Fin certK, termFullLo x k -
          ((∑ i ∈ Finset.range Pr1.length, Pr1.getD i 0 * u ^ i) -
            (1 / Real.pi) * c97aCert.a fkj * (∑ i ∈ Finset.range SiPr.length, SiPr.getD i 0 * u ^ i)) =
          (c97aCert.hCore x + ((∑ k : Fin certK, termFullLo x k) -
            (-(1 / Real.pi) * c97aCert.a fkj * Si (48 * Real.pi * (c97aCert.y fkj - x)))) -
            ∑ i ∈ Finset.range Pr1.length, Pr1.getD i 0 * u ^ i) -
          ((1 / Real.pi) * c97aCert.a fkj) * (Si (48 * Real.pi * (c97aCert.y fkj - x)) -
            ∑ i ∈ Finset.range SiPr.length, SiPr.getD i 0 * u ^ i) := by ring
      rw [hrew]
      exact (abs_sub _ _).trans (by rw [abs_mul]; linarith [hRem1, hmulJ])
    have huj_lh : uj48.lo ≤ uj48.hi := div_le_of_mem S48_pos_lo huj_mem
    exact abs_le_of_checkPolySubFast48_from108 hPrRLen hPrRM B48_lo_lit_le_B 16 uj48.lo S48
      (le_trans huj_lh hhi_chk) hchkR huj_le_u
      (by rw [div_self hS48R]; exact hu2)
      hremR

private lemma SiStateValid_length {m : ℕ} :
    ∀ (k : ℕ) (st : List (DIv × DIv)), SiStateValid m k st → k + st.length = certK
  | k, [], h => by dsimp only [SiStateValid] at h; simp [h]
  | k, (_, _) :: rest, ⟨_, _, _, hrest⟩ => by
    have h := SiStateValid_length (k + 1) rest hrest
    simp; omega

private lemma checkLoCellAux_some_eq (m kj : ℕ) (hkj : kj < certK) (poly1 : List DIv) (rem1 : Int)
    {siPoly : List DIv} (hsi : siMaclaurinPolyU S108 Delta108 (v0Minus108 kj m) 24 = siPoly)
    {uj48 : DIv} (huj : downDIv60 (DIv.ofRat S108 (Int.sub (Int.mul 64 (yNumArr.getD kj 0)) (Int.mul (Int.ofNat (2 * m + 1)) certDP)) certDP.toNat) = uj48)
    (hchk : checkLoCellAux m true poly1 rem1 (some kj) = true) :
    (-S48 ≤ uj48.lo ∧ uj48.hi ≤ S48) ∧
    (let pL := downPoly60 (polyAddConst (a108At kj) (polySubScaled S108 (aDivPi108At kj) poly1 siPoly))
     checkPolySubFast48
       (cdivPos (Int.add rem1 (fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi) SH60)
       pL (polyDeriv pL) (polyDeriv (polyDeriv pL)) (-S48) uj48.hi 16 = true) ∧
    (let pR := downPoly60 (polySubScaled S108 (aDivPi108At kj) poly1 siPoly)
     checkPolySubFast48
       (cdivPos (Int.add rem1 (fmul S108 ⟨0, fabsHi (aDivPi108At kj)⟩ ⟨0, siJumpRem108.hi⟩).hi) SH60)
       pR (polyDeriv pR) (polyDeriv (polyDeriv pR)) uj48.lo S48 16 = true) := by
  unfold checkLoCellAux at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rw [aDivPi108ArrLit_getD_eq ⟨kj, hkj⟩, a108ArrLit_getD_eq ⟨kj, hkj⟩,
      Delta108Lit_eq, loScalars_eq.2.2.2.2,
      withDIvLo_eq, siMaclaurinPolyUStrict_eq, hsi, forcePolyLo_eq,
      polySubScaledStrict_eq, forcePolyLo_eq, forceInt_eq, forcePolyLo_eq,
      huj, withDIvLo_eq, forceInt_eq, forcePolyLo_eq, forcePolyLo_eq,
      forcePolyLo_eq, forcePolyLo_eq, forcePolyLo_eq, forcePolyLo_eq] at hchk
  simp only [Bool.and_eq_true, ile_eq_true_iff] at hchk
  exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩

private lemma abs_hTotal_le_B_of_checkLoCellState {m : ℕ} (hm : m < 320)
    {ngCS : NgGridLo CBall} {siState : List (DIv × DIv)}
    (hng : NgGridLo.ForallRows (fun i z => ∀ (hi60 : i < 60), z.Mem S108
      (Real.cos (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))
      (Real.sin (2 * Real.pi * (((2 * m + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))) 0 60 ngCS)
    (hst : SiStateValid m 0 siState)
    (hchk : (checkLoCellState m ngCS siState).1 = true) :
    SiStateValid (m + 1) 0 (checkLoCellState m ngCS siState).2 ∧
    ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
      let x := ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64
      (∀ k : Fin certK, x ≠ c97aCert.y k) →
      |c97aCert.hTotal x| ≤ B_bound := by
  have hcore := mem_buildCellPolyLo hm hng
  obtain ⟨poly0, hp0_eq⟩ : ∃ p, buildCellPolyLo m ngCS = p := ⟨buildCellPolyLo m ngCS, rfl⟩
  obtain ⟨loopRes, hloop_eq⟩ : ∃ r,
      addSiLoopState m 0 siState a108ListLit aDivPi108ListLit aDivPiAbs108ListLit poly0 rem20_108HiLit none = r :=
    ⟨_, rfl⟩
  rcases loopRes with ⟨okSi, poly1, rem1, jkOpt, nextSt⟩
  have hcell_eq := checkLoCellState_eq m ngCS siState hp0_eq hloop_eq
  rw [hcell_eq] at hchk ⊢
  dsimp only at hchk ⊢
  have hokSi : okSi = true := by
    cases okSi
    · simp [checkLoCellAux] at hchk
    · rfl
  subst hokSi
  have hst_len : siState.length = certK := by have h := SiStateValid_length 0 siState hst; omega
  have hlists : ∀ j (hj : j < siState.length),
      a108ListLit[j]'(by rw [a108ListLit_len, ← hst_len]; exact hj) = a108At (0 + j) ∧
      aDivPi108ListLit[j]'(by rw [aDivPi108ListLit_len, ← hst_len]; exact hj) = aDivPi108At (0 + j) ∧
      aDivPiAbs108ListLit[j]'(by rw [aDivPiAbs108ListLit_len, ← hst_len]; exact hj) = fabsHi (aDivPi108At (0 + j)) := by
    intro j hj
    have h := loALists_spec j (by omega)
    simp only [Nat.zero_add]
    exact h
  let Pr0 : List ℝ := List.ofFn (fun n : Fin 21 => cellA m n.val)
  have hPr0_len : poly0.length = Pr0.length := by rw [← hp0_eq]; simp [Pr0, hcore.1]
  have hPr0_m : ∀ i (hi : i < poly0.length), (poly0[i]).Mem S108 (Pr0[i]'(hPr0_len ▸ hi)) := by
    intro i hi; simp only [Pr0, List.getElem_ofFn]
    have hi21 : i < 21 := by rw [← hp0_eq, hcore.1] at hi; exact hi
    exact mem_getElem_of_eq_lo hp0_eq.symm i hi (by rw [hcore.1]; exact hi21) (hcore.2 i hi21)
  have hcore_rem_fn : ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
      |c97aCert.hCore (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64) - ∑ i ∈ Finset.range Pr0.length, Pr0.getD i 0 * u ^ i| ≤
        (rem20_108HiLit : ℝ) / (S108 : ℝ) := by
    intro u hu1 hu2
    rw [loScalars_eq.2.2.2.1]
    have hsum : ∑ i ∈ Finset.range Pr0.length, Pr0.getD i 0 * u ^ i =
        ∑ n ∈ Finset.range 21, cellA m n * u ^ n := by
      simp only [Pr0, List.length_ofFn]
      apply Finset.sum_congr rfl; intro n hn
      simp only [Finset.mem_range] at hn
      have hg : (List.ofFn (fun n : Fin 21 => cellA m n.val)).getD n 0 = cellA m n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hn)]
        simp only [Option.getD_some, List.getElem_ofFn]
      rw [hg]
    rw [hsum]
    exact (abs_hCore_sub_cellA_le m 20 (abs_le.mpr ⟨hu1, hu2⟩)).trans mem_rem20_108.2
  have hnextSt : SiStateValid (m + 1) 0 nextSt := by
    have h0 := mem_addSiLoopState (m := m) (u := 0) (by norm_num) (by norm_num)
      siState a108ListLit aDivPi108ListLit aDivPiAbs108ListLit 0 poly0 rem20_108HiLit none
      Pr0 (c97aCert.hCore (((2 * m + 1 : ℕ) : ℝ) / 64 + (0 : ℝ) / 64))
      (by omega) (by rw [a108ListLit_len, hst_len]) (by rw [aDivPi108ListLit_len, hst_len])
      (by rw [aDivPiAbs108ListLit_len, hst_len]) hlists hst
      (fun _ h => by simp at h) (fun _ _ h => by omega)
      hPr0_len hPr0_m (hcore_rem_fn 0 (by norm_num) (by norm_num))
      (by rw [hloop_eq])
    simp only [hloop_eq] at h0
    exact h0.1
  refine ⟨hnextSt, fun u hu1 hu2 hne_y => ?_⟩
  set x : ℝ := ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64
  have hmain := mem_addSiLoopState (m := m) hu1 hu2
    siState a108ListLit aDivPi108ListLit aDivPiAbs108ListLit 0 poly0 rem20_108HiLit none
    Pr0 (c97aCert.hCore x)
    (by omega) (by rw [a108ListLit_len, hst_len]) (by rw [aDivPi108ListLit_len, hst_len])
    (by rw [aDivPiAbs108ListLit_len, hst_len]) hlists hst
    (fun _ h => by simp at h) (fun _ _ h => by omega)
    hPr0_len hPr0_m (hcore_rem_fn u hu1 hu2)
    (by rw [hloop_eq])
  simp only [hloop_eq, hst_len] at hmain
  obtain ⟨_, Pr1, hP1Len, hP1M, hjkS, hjkN, hRem1⟩ := hmain
  have htot_eq : c97aCert.hTotal x = c97aCert.hCore x + ∑ k : Fin certK, termFullLo x k := by
    rw [c97aCert.hTotal_eq x]
    unfold DualCert.hSiTail DualCert.hStep
    rw [c97aCert_T]
    have h48 : ∀ y : ℝ, 2 * Real.pi * 24 * y = 48 * Real.pi * y := fun _ => by ring
    simp_rw [h48]
    rw [Finset.mul_sum, sub_eq_add_neg, add_assoc]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; unfold termFullLo; ring
  have hS48R : (S48 : ℝ) ≠ 0 := by exact_mod_cast S48_pos_lo.ne'
  cases jkOpt with
  | none =>
    unfold checkLoCellAux at hchk
    dsimp only at hchk
    rw [forcePolyLo_eq, forceInt_eq, forcePolyLo_eq, forcePolyLo_eq] at hchk
    have hsum_all : ∑ j ∈ Finset.range certK, (if h : 0 + j < certK then
          if m = jumpMkArr.getD (0 + j) 0 then termJumpLo x ⟨0 + j, h⟩ else termFullLo x ⟨0 + j, h⟩ else 0) =
        ∑ k : Fin certK, termFullLo x k := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro k _
      have hne : m ≠ jumpMkArr.getD k.val 0 := Ne.symm (hjkN rfl k)
      simp only [Nat.zero_add, k.isLt, dite_true, hne, ite_false]
    rw [hsum_all, ← htot_eq] at hRem1
    exact abs_le_of_checkPolySubFast48_from108 hP1Len hP1M B48_lo_lit_le_B 16 (-S48) S48
      (by have := S48_pos_lo; omega) hchk
      (by push_cast; rw [neg_div, div_self hS48R]; exact hu1)
      (by rw [div_self hS48R]; exact hu2)
      hRem1
  | some kj =>
    obtain ⟨hkj_lt, hkj_eq⟩ := hjkS kj rfl
    obtain ⟨siPoly, hsi_eq⟩ : ∃ p, siMaclaurinPolyU S108 Delta108 (v0Minus108 kj m) 24 = p :=
      ⟨siMaclaurinPolyU S108 Delta108 (v0Minus108 kj m) 24, rfl⟩
    obtain ⟨uj48, huj_eq⟩ : ∃ v : DIv,
        downDIv60 (DIv.ofRat S108 (Int.sub (Int.mul 64 (yNumArr.getD kj 0)) (Int.mul (Int.ofNat (2 * m + 1)) certDP)) certDP.toNat) = v :=
      ⟨_, rfl⟩
    obtain ⟨⟨hlo, hhi⟩, hchkL, hchkR⟩ := checkLoCellAux_some_eq m kj hkj_lt poly1 rem1 hsi_eq huj_eq hchk
    exact abs_hTotal_le_B_jump_case hkj_lt hkj_eq hu1 hu2 hne_y hP1Len hP1M hRem1 htot_eq
      hsi_eq huj_eq hlo hhi hchkL hchkR

private lemma abs_hTotal_le_B_of_checkLoStepsState :
    ∀ (cnt m0 : ℕ) (ngCS : NgGridLo CBall) (siState : List (DIv × DIv)),
      m0 + cnt ≤ 320 →
      NgGridLo.ForallRows (fun i z => ∀ (hi60 : i < 60), z.Mem S108
        (Real.cos (2 * Real.pi * (((2 * m0 + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))
        (Real.sin (2 * Real.pi * (((2 * m0 + 1 : ℕ) : ℝ) / 64) * c97aCert.t (ngFin ⟨i, hi60⟩)))) 0 60 ngCS →
      SiStateValid m0 0 siState →
      checkLoStepsState cnt m0 ngCS siState = true →
      ∀ m, m0 ≤ m → m < m0 + cnt →
        ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
          (∀ k : Fin certK, ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64 ≠ c97aCert.y k) →
          |c97aCert.hTotal (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64)| ≤ B_bound
  | 0, _, _, _, _, _, _, _, _, h1, h2 => by omega
  | cnt + 1, m0, ngCS, siState, hle, hng, hst, hchk, m, hm1, hm2 => by
      unfold checkLoStepsState at hchk
      simp only [withProd_eq, forceGridCBLo_eq, forceSiState_eq, Bool.and_eq_true] at hchk
      have hcell_spec := abs_hTotal_le_B_of_checkLoCellState (by omega) hng hst hchk.1
      by_cases heq : m = m0
      · subst heq; exact hcell_spec.2
      · have hcnt_ne : cnt ≠ 0 := by omega
        have hrest := hchk.2
        simp only [hcnt_ne, ite_false] at hrest
        have hngNext := mem_ngStepGrid108 ngCS ngStepPowGrid108 0 60 (le_refl 60) hng ngStepPowGrid108_spec
        exact abs_hTotal_le_B_of_checkLoStepsState cnt (m0 + 1)
          (ngStepGrid108 ngCS ngStepPowGrid108) (checkLoCellState m0 ngCS siState).2
          (by omega) hngNext hcell_spec.1 hrest m (by omega) (by omega)

lemma abs_hTotal_le_B_of_checkLoBlock4 {b : ℕ} (hb : b < 80)
    (hchk : checkLoBlock4 b = true) :
    ∀ m, 4 * b ≤ m → m < 4 * b + 4 →
      ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
        (∀ k : Fin certK, ((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64 ≠ c97aCert.y k) →
        |c97aCert.hTotal (((2 * m + 1 : ℕ) : ℝ) / 64 + u / 64)| ≤ B_bound := by
  unfold checkLoBlock4 at hchk
  rw [forceGridCBLo_eq, forceSiState_eq] at hchk
  exact abs_hTotal_le_B_of_checkLoStepsState 4 (4 * b) (ngEvalGrid108 (4 * b)) (initSiState b)
    (by omega) (mem_ngEvalGrid108 (by omega)) (initSiState_valid (by omega)) hchk

end ErdosC97a
