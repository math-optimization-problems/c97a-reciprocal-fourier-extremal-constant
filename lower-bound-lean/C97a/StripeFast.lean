module

public import C97a.StripeFFT
import C97a.TailBoundA


@[expose] public section

open Real Finset

namespace ErdosC97a


def zip2CBallFast (g : CBall → CBall → CBall) :
    (n : ℕ) → DyadicVec CBall n → DyadicVec CBall n → DyadicVec CBall n
  | 0, a, b =>
    match a, b with
    | ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ =>
      match g ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ with
      | ⟨r, i, d⟩ => ⟨r, i, d⟩
  | n + 1, (l1, r1), (l2, r2) =>
    (zip2CBallFast g n l1 l2, zip2CBallFast g n r1 r2)

lemma zip2CBallFast_eq (g : CBall → CBall → CBall) :
    ∀ (n : ℕ) (t1 t2 : DyadicVec CBall n),
      zip2CBallFast g n t1 t2 = zip2CBall g n t1 t2
  | 0, a, b => by
      cases a; cases b; simp only [zip2CBallFast, zip2CBall]; rfl
  | n + 1, (l1, r1), (l2, r2) => by
      simp only [zip2CBallFast, zip2CBall, zip2CBallFast_eq g n l1 l2, zip2CBallFast_eq g n r1 r2]; rfl

def butterflyCBallFast (S : Int) :
    (n : ℕ) → DyadicVec CBall n → DyadicVec CBall n → DyadicVec CBall n → DyadicVec CBall n × DyadicVec CBall n
  | 0, e, o, w =>
    match e, o, w with
    | ⟨ere, eim, erad⟩, ⟨ore, oim, orad⟩, ⟨wre, wim, wrad⟩ =>
      match cbMulUnit S ⟨ore, oim, orad⟩ ⟨wre, wim, wrad⟩ with
      | ⟨tre, tim, trad⟩ =>
        match cbAdd ⟨ere, eim, erad⟩ ⟨tre, tim, trad⟩,
              cbSub ⟨ere, eim, erad⟩ ⟨tre, tim, trad⟩ with
        | ⟨a1, a2, a3⟩, ⟨s1, s2, s3⟩ => (⟨a1, a2, a3⟩, ⟨s1, s2, s3⟩)
  | n + 1, (el, er), (ol, or_), (wl, wr) =>
    match butterflyCBallFast S n el ol wl, butterflyCBallFast S n er or_ wr with
    | (lol, hil), (lor, hir) => ((lol, lor), (hil, hir))

lemma butterflyCBallFast_eq (S : Int) :
    ∀ (n : ℕ) (E O W : DyadicVec CBall n),
      butterflyCBallFast S n E O W = butterflyCBall S n E O W
  | 0, e, o, w => by
      cases e; cases o; cases w; simp only [butterflyCBallFast, butterflyCBall]
  | n + 1, (el, er), (ol, or_), (wl, wr) => by
      simp only [butterflyCBallFast, butterflyCBall,
        butterflyCBallFast_eq S n el ol wl, butterflyCBallFast_eq S n er or_ wr]

def fftCBallFast (S : Int) : (n : ℕ) → DyadicVec CBall n → CBallStack n → DyadicVec CBall n
  | 0, z, _ => z
  | n + 1, (even, odd), (tw, prev) =>
    match butterflyCBallFast S n (fftCBallFast S n even prev) (fftCBallFast S n odd prev) tw with
    | (lo, hi) => (lo, hi)

lemma fftCBallFast_eq (S : Int) :
    ∀ (n : ℕ) (inp : DyadicVec CBall n) (stk : CBallStack n),
      fftCBallFast S n inp stk = fftCBall S n inp stk
  | 0, _, _ => rfl
  | n + 1, (even, odd), (tw, prev) => by
      simp only [fftCBallFast, fftCBall,
        fftCBallFast_eq S n even prev, fftCBallFast_eq S n odd prev, butterflyCBallFast_eq]; rfl


private lemma dvec_ext_getLSB {α : Type} :
    ∀ (d : ℕ) {t1 t2 : DyadicVec α d},
      (∀ r < 2 ^ d, DyadicVec.getLSB d t1 r = DyadicVec.getLSB d t2 r) → t1 = t2
  | 0, a, b, h => h 0 (by decide)
  | d + 1, (l1, r1), (l2, r2), h => by
      congr 1
      · apply dvec_ext_getLSB d
        intro k hk
        have h2 := h (2 * k) (by rw [pow_succ']; omega)
        simpa [DyadicVec.getLSB, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)] using h2
      · apply dvec_ext_getLSB d
        intro k hk
        have h2 := h (2 * k + 1) (by rw [pow_succ']; omega)
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simpa [DyadicVec.getLSB, hm, hd] using h2

private lemma dvec_ext_getMSB {α : Type} :
    ∀ (d : ℕ) {t1 t2 : DyadicVec α d},
      (∀ m < 2 ^ d, DyadicVec.getMSB d t1 m = DyadicVec.getMSB d t2 m) → t1 = t2
  | 0, a, b, h => h 0 (by decide)
  | d + 1, (l1, r1), (l2, r2), h => by
      congr 1
      · apply dvec_ext_getMSB d
        intro m hm
        have h1 := h m (by rw [pow_succ']; omega)
        simpa [DyadicVec.getMSB, hm] using h1
      · apply dvec_ext_getMSB d
        intro m hm
        have h2 := h (m + 2 ^ d) (by rw [pow_succ']; omega)
        have hnot : ¬ (m + 2 ^ d < 2 ^ d) := by omega
        have hsub : m + 2 ^ d - 2 ^ d = m := by omega
        simpa [DyadicVec.getMSB, hnot, hsub] using h2

def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    match splitEvenOdd rest with
    | (es, os) => (x :: es, y :: os)

private lemma splitEvenOdd_spec {α : Type} (d0 : α) :
    ∀ (xs : List α),
      (∀ k, (splitEvenOdd xs).1.getD k d0 = xs.getD (2 * k) d0) ∧
      (∀ k, (splitEvenOdd xs).2.getD k d0 = xs.getD (2 * k + 1) d0)
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [x] => by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · cases k <;> rfl
      · cases k <;> rfl
  | x :: y :: rest => by
      have ih := splitEvenOdd_spec d0 rest
      cases hsp : splitEvenOdd rest with
      | mk es os =>
        rw [hsp] at ih
        refine ⟨fun k => ?_, fun k => ?_⟩
        · cases k with
          | zero => simp [splitEvenOdd, hsp]
          | succ k =>
            have h1 := ih.1 k
            simpa [splitEvenOdd, hsp, Nat.mul_succ] using h1
        · cases k with
          | zero => simp [splitEvenOdd, hsp]
          | succ k =>
            have h2 := ih.2 k
            simpa [splitEvenOdd, hsp, Nat.mul_succ] using h2

def listToDVecLSB : (d : ℕ) → List CBall → DyadicVec CBall d
  | 0, x :: _ => x
  | 0, [] => ⟨0, 0, 0⟩
  | d + 1, xs =>
    match splitEvenOdd xs with
    | (es, os) => (listToDVecLSB d es, listToDVecLSB d os)

private lemma getLSB_listToDVecLSB :
    ∀ (d : ℕ) (xs : List CBall) (r : ℕ), r < 2 ^ d →
      DyadicVec.getLSB d (listToDVecLSB d xs) r = xs.getD r ⟨0, 0, 0⟩
  | 0, [], r, hr => by
      have hr0 : r = 0 := by omega
      subst hr0; rfl
  | 0, x :: _, r, hr => by
      have hr0 : r = 0 := by omega
      subst hr0; rfl
  | d + 1, xs, r, hr => by
      have hsp := splitEvenOdd_spec ⟨0, 0, 0⟩ xs
      unfold listToDVecLSB
      cases h : splitEvenOdd xs with
      | mk es os =>
        rw [h] at hsp
        simp only [DyadicVec.getLSB]
        split_ifs with hmod
        · rw [getLSB_listToDVecLSB d es (r / 2) (by rw [pow_succ'] at hr; omega), hsp.1 (r / 2)]
          have heq : 2 * (r / 2) = r := by omega
          rw [heq]
        · rw [getLSB_listToDVecLSB d os (r / 2) (by rw [pow_succ'] at hr; omega), hsp.2 (r / 2)]
          have heq : 2 * (r / 2) + 1 = r := by omega
          rw [heq]

def listToDVecMSBAux : (d : ℕ) → List CBall → DyadicVec CBall d × List CBall
  | 0, x :: xs => (x, xs)
  | 0, [] => (⟨0, 0, 0⟩, [])
  | d + 1, xs =>
    match listToDVecMSBAux d xs with
    | (l, xs1) =>
      match listToDVecMSBAux d xs1 with
      | (r, xs2) => ((l, r), xs2)

private lemma listToDVecMSBAux_spec :
    ∀ (d : ℕ) (xs : List CBall),
      (∀ m < 2 ^ d, DyadicVec.getMSB d (listToDVecMSBAux d xs).1 m = xs.getD m ⟨0, 0, 0⟩) ∧
      (listToDVecMSBAux d xs).2 = xs.drop (2 ^ d)
  | 0, [] => by
      refine ⟨fun m hm => ?_, rfl⟩
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | 0, x :: xs => by
      refine ⟨fun m hm => ?_, rfl⟩
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | d + 1, xs => by
      have ih1 := listToDVecMSBAux_spec d xs
      unfold listToDVecMSBAux
      cases h1 : listToDVecMSBAux d xs with
      | mk l xs1 =>
        rw [h1] at ih1
        dsimp only
        have ih2 := listToDVecMSBAux_spec d xs1
        cases h2 : listToDVecMSBAux d xs1 with
        | mk r xs2 =>
          rw [h2] at ih2
          dsimp only at ih1 ih2 ⊢
          have hxs1 : xs1 = xs.drop (2 ^ d) := ih1.2
          refine ⟨fun m hm => ?_, ?_⟩
          · simp only [DyadicVec.getMSB]
            split_ifs with hlt
            · exact ih1.1 m hlt
            · rw [ih2.1 (m - 2 ^ d) (by rw [pow_succ'] at hm; omega), hxs1]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
              have hadd : 2 ^ d + (m - 2 ^ d) = m := by omega
              rw [hadd]
          · rw [ih2.2, hxs1, List.drop_drop, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by rw [pow_succ']; omega]

def mkCBallStackVec (eVec : DyadicVec CBall 6) : (n : ℕ) → CBallStack n
  | 0 => PUnit.unit
  | n + 1 =>
    let stride := 64 / (2 ^ (n + 1))
    (DyadicVec.ofFnMSB n (fun m => DyadicVec.getMSB 6 eVec (m * stride)), mkCBallStackVec eVec n)

private lemma mkCBallStackVec_eq (eArr : Array CBall) (eVec : DyadicVec CBall 6)
    (hVec : ∀ j < 64, DyadicVec.getMSB 6 eVec j = eArr.getD j ⟨0, 0, 0⟩) :
    ∀ n ≤ 6, mkCBallStackVec eVec n = mkCBallStack eArr 64 n
  | 0, _ => rfl
  | n + 1, hn => by
      unfold mkCBallStackVec mkCBallStack
      dsimp only
      congr 1
      · apply dvec_ext_getMSB n
        intro m hm
        rw [DyadicVec.getMSB_ofFnMSB n _ m hm, DyadicVec.getMSB_ofFnMSB n _ m hm]
        apply hVec
        have hpow : 2 ^ (n + 1) ≤ 64 := by
          have : n + 1 ≤ 6 := hn
          calc 2 ^ (n + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) this
            _ = 64 := by decide
        have hmul : m * (64 / 2 ^ (n + 1)) < 2 ^ n * (64 / 2 ^ (n + 1)) := by
          have hq : 0 < 64 / 2 ^ (n + 1) := Nat.div_pos hpow (by positivity)
          exact Nat.mul_lt_mul_of_pos_right hm hq
        have hdiv : 2 ^ (n + 1) * (64 / 2 ^ (n + 1)) ≤ 64 := Nat.mul_div_le 64 _
        have h2 : 2 * (2 ^ n * (64 / 2 ^ (n + 1))) ≤ 64 := by
          calc 2 * (2 ^ n * (64 / 2 ^ (n + 1)))
              = (2 * 2 ^ n) * (64 / 2 ^ (n + 1)) := (mul_assoc _ _ _).symm
            _ = 2 ^ (n + 1) * (64 / 2 ^ (n + 1)) := by rw [pow_succ']
            _ ≤ 64 := hdiv
        omega
      · exact mkCBallStackVec_eq eArr eVec hVec n (by omega)


private def addTri (a b : Int × Int × Int) : Int × Int × Int :=
  (Int.add a.1 b.1, Int.add a.2.1 b.2.1, Int.add a.2.2 b.2.2)

private lemma addTri_assoc (a b c : Int × Int × Int) :
    addTri (addTri a b) c = addTri a (addTri b c) := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  simp only [addTri, Prod.mk.injEq]
  exact ⟨Int.add_assoc _ _ _, Int.add_assoc _ _ _, Int.add_assoc _ _ _⟩

private lemma addTri_zero_left (a : Int × Int × Int) : addTri (0, 0, 0) a = a := by
  rcases a with ⟨a1, a2, a3⟩
  simp only [addTri, Prod.mk.injEq]
  exact ⟨Int.zero_add _, Int.zero_add _, Int.zero_add _⟩

private lemma addTri_zero_right (a : Int × Int × Int) : addTri a (0, 0, 0) = a := by
  rcases a with ⟨a1, a2, a3⟩
  simp only [addTri, Prod.mk.injEq]
  exact ⟨Int.add_zero _, Int.add_zero _, Int.add_zero _⟩

private def sumQSeq (f : ℕ → Int × Int × Int) (lo : ℕ) : ℕ → Int × Int × Int
  | 0 => (0, 0, 0)
  | len + 1 => addTri (sumQSeq f lo len) (f (lo + len))

private lemma sumQSeq_split (f : ℕ → Int × Int × Int) (lo len1 : ℕ) :
    ∀ len2 : ℕ, addTri (sumQSeq f lo len1) (sumQSeq f (lo + len1) len2) =
      sumQSeq f lo (len1 + len2)
  | 0 => by simp only [sumQSeq, Nat.add_zero, addTri_zero_right]
  | len2 + 1 => by
      rw [Nat.add_succ]
      simp only [sumQSeq, ← addTri_assoc, sumQSeq_split f lo len1 len2, Nat.add_assoc]
      rfl

private lemma sumQAux_eq_sumQSeq (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (s n pow2048n r : ℕ) :
    ∀ (dep lo hi : ℕ), hi - lo ≤ 2 ^ dep →
      sumQAux S kapLoArr e64Arr s n pow2048n r lo hi dep =
        sumQSeq (sumQLeaf S kapLoArr e64Arr s n pow2048n r) lo (hi - lo)
  | 0, lo, hi, hspan => by
      unfold sumQAux
      split_ifs with hlt
      · have h1 : hi - lo = 1 := by omega
        rw [h1]; simp only [sumQSeq, Nat.add_zero, addTri_zero_left]
      · have h0 : hi - lo = 0 := by omega
        rw [h0]; rfl
  | dep + 1, lo, hi, hspan => by
      unfold sumQAux
      split_ifs with hle h1
      · have h0 : hi - lo = 0 := by omega
        rw [h0]; rfl
      · have hd1 : hi - lo = 1 := by omega
        rw [hd1]; simp only [sumQSeq, Nat.add_zero, addTri_zero_left]
      · dsimp only
        have hm1 : (lo + hi) / 2 - lo ≤ 2 ^ dep := by rw [pow_succ'] at hspan; omega
        have hm2 : hi - (lo + hi) / 2 ≤ 2 ^ dep := by rw [pow_succ'] at hspan; omega
        rw [sumQAux_eq_sumQSeq S kapLoArr e64Arr s n pow2048n r dep lo ((lo + hi) / 2) hm1,
            sumQAux_eq_sumQSeq S kapLoArr e64Arr s n pow2048n r dep ((lo + hi) / 2) hi hm2]
        have hlo_mid : lo + ((lo + hi) / 2 - lo) = (lo + hi) / 2 := by omega
        have htot : ((lo + hi) / 2 - lo) + (hi - (lo + hi) / 2) = hi - lo := by omega
        have hsp := sumQSeq_split (sumQLeaf S kapLoArr e64Arr s n pow2048n r) lo
          ((lo + hi) / 2 - lo) (hi - (lo + hi) / 2)
        rw [hlo_mid, htot] at hsp
        cases hA : sumQSeq (sumQLeaf S kapLoArr e64Arr s n pow2048n r) lo ((lo + hi) / 2 - lo) with
        | mk re1 p1 =>
          cases p1 with | mk im1 e1 =>
          cases hB : sumQSeq (sumQLeaf S kapLoArr e64Arr s n pow2048n r) ((lo + hi) / 2) (hi - (lo + hi) / 2) with
          | mk re2 p2 =>
            cases p2 with | mk im2 e2 =>
            rw [hA, hB] at hsp
            simpa only [forceInt_eq, addTri] using hsp

def kapShapeOkAux : ℕ → List (Array Int) → Bool
  | 0, [last] => Nat.beq last.size 1
  | m + 1, c :: cs => Nat.beq c.size 64 && kapShapeOkAux m cs
  | _, _ => false

def kapShapeOk (kapLoArr : Array (Array Int)) : Bool :=
  kapShapeOkAux 23 kapLoArr.toList

private lemma kapShapeOkAux_spec :
    ∀ (m : ℕ) (cs : List (Array Int)),
      kapShapeOkAux m cs = true →
      cs.length = m + 1 ∧
      (∀ i < m, (cs.getD i #[]).size = 64) ∧
      (cs.getD m #[]).size = 1
  | 0, [], h => by simp [kapShapeOkAux] at h
  | 0, [last], h => by
      simp only [kapShapeOkAux, Nat.beq_eq] at h
      exact ⟨rfl, fun i hi => by omega, h⟩
  | 0, _ :: _ :: _, h => by simp [kapShapeOkAux] at h
  | m + 1, [], h => by simp [kapShapeOkAux] at h
  | m + 1, c :: cs, h => by
      simp only [kapShapeOkAux, Bool.and_eq_true, Nat.beq_eq] at h
      have ih := kapShapeOkAux_spec m cs h.2
      refine ⟨by simp [ih.1], fun i hi => ?_, ih.2.2⟩
      cases i with
      | zero => exact h.1
      | succ i => exact ih.2.1 i (by omega)

def sumListChunkSeq (S p2nI : Int) (n : ℕ) (twre twim twrad : Int) :
    ℕ → List Int → List (Int × Int × Int) → List (Int × Int × Int)
  | _, [], acc => acc
  | k, kap :: ks, (reA, imA, errA) :: as =>
    forceInt (if Nat.beq n 0 then kap else Int.ediv (Int.mul kap (Int.ofNat (Nat.pow k n))) p2nI) fun wMid =>
    forceInt (Int.add reA (Int.mul wMid twre)) fun re =>
    forceInt (Int.add imA (Int.mul wMid twim)) fun im =>
    forceInt (Int.add errA (Int.add (Int.mul 2 S) (Int.mul (iabs wMid) twrad))) fun err =>
      (re, im, err) :: sumListChunkSeq S p2nI n twre twim twrad (k + 1) ks as
  | _, _ :: _, [] => []

private def leafFromKap (S : Int) (n pow2048n : ℕ) (tw : CBall) (k : ℕ) (kap : Int) :
    Int × Int × Int :=
  let wMid := Int.ediv (Int.mul kap (Int.ofNat (Nat.pow k n))) (Int.ofNat pow2048n)
  (Int.mul wMid tw.re, Int.mul wMid tw.im, Int.add (Int.mul 2 S) (Int.mul (iabs wMid) tw.rad))

private lemma wMid_fast_eq (kap : Int) (k n : ℕ) :
    (if Nat.beq n 0 then kap
     else Int.ediv (Int.mul kap (Int.ofNat (Nat.pow k n))) (Int.ofNat (Nat.pow 2048 n))) =
    Int.ediv (Int.mul kap (Int.ofNat (Nat.pow k n))) (Int.ofNat (Nat.pow 2048 n)) := by
  cases n with
  | zero =>
    have h0 : Nat.beq 0 0 = true := rfl
    rw [h0]
    simp only [↓reduceIte]
    change kap = (kap * 1) / 1
    simp
  | succ n =>
    have hne : Nat.beq (n + 1) 0 = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

private lemma sumListChunkSeq_spec (S : Int) (n : ℕ) (tw : CBall) :
    ∀ (base : ℕ) (ks : List Int) (acc : List (Int × Int × Int)),
      (sumListChunkSeq S (Int.ofNat (Nat.pow 2048 n)) n tw.re tw.im tw.rad base ks acc).length = acc.length ∧
      ∀ r < acc.length,
        (sumListChunkSeq S (Int.ofNat (Nat.pow 2048 n)) n tw.re tw.im tw.rad base ks acc).getD r (0, 0, 0) =
          if r < ks.length then
            addTri (acc.getD r (0, 0, 0)) (leafFromKap S n (Nat.pow 2048 n) tw (base + r) (ks.getD r 0))
          else
            acc.getD r (0, 0, 0)
  | _, [], acc => by
      refine ⟨rfl, fun r _ => ?_⟩
      simp [sumListChunkSeq]
  | _, _ :: _, [] => by
      refine ⟨rfl, fun r hr => by simp at hr⟩
  | base, kap :: ks, (reA, imA, errA) :: as => by
      have ih := sumListChunkSeq_spec S n tw (base + 1) ks as
      refine ⟨by simp only [sumListChunkSeq, forceInt_eq, List.length_cons]; rw [ih.1], fun r hr => ?_⟩
      cases r with
      | zero =>
        simp only [sumListChunkSeq, forceInt_eq, List.getD_cons_zero, List.length_cons,
          Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero, addTri, leafFromKap, wMid_fast_eq]
      | succ r =>
        simp only [List.length_cons] at hr
        have hstep := ih.2 r (by omega)
        simp only [sumListChunkSeq, forceInt_eq, List.getD_cons_succ, List.length_cons]
        rw [hstep]
        have hlt : (r + 1 < ks.length + 1) ↔ (r < ks.length) := by omega
        simp only [hlt, show base + 1 + r = base + (r + 1) by omega]

def sumAllChunksSeq (S p2nI : Int) (eVec : DyadicVec CBall 6) (s n : ℕ) :
    ℕ → List (Array Int) → List (Int × Int × Int) → List (Int × Int × Int)
  | _, [], acc => acc
  | lo, ch :: chs, acc =>
    match DyadicVec.getMSB 6 eVec (((2 * s + 1) * lo) % 64) with
    | ⟨twre, twim, twrad⟩ =>
      sumAllChunksSeq S p2nI eVec s n (lo + 1) chs
        (sumListChunkSeq S p2nI n twre twim twrad (64 * lo) ch.toList acc)

private lemma sumAllChunksSeq_spec (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (eVec : DyadicVec CBall 6) (s n : ℕ)
    (hVec : ∀ j < 64, DyadicVec.getMSB 6 eVec j = e64Arr.getD j ⟨0, 0, 0⟩) :
    ∀ (lo : ℕ) (chs : List (Array Int)) (acc : List (Int × Int × Int)),
      acc.length = 64 →
      1 ≤ lo →
      (∀ i < chs.length, chs.getD i #[] = kapLoArr.getD (lo - 1 + i) #[]) →
      (∀ i, i + 1 < chs.length → (chs.getD i #[]).size = 64) →
      ∀ r < 64,
        (sumAllChunksSeq S (Int.ofNat (Nat.pow 2048 n)) eVec s n lo chs acc).getD r (0, 0, 0) =
          match chs with
          | [] => acc.getD r (0, 0, 0)
          | _ =>
            let fullCnt := chs.length - 1
            let lastLen := (chs.getD fullCnt #[]).size
            let tot := fullCnt + (if r < lastLen then 1 else 0)
            addTri (acc.getD r (0, 0, 0))
              (sumQSeq (sumQLeaf S kapLoArr e64Arr s n (Nat.pow 2048 n) r) lo tot)
  | _, [], acc, _, _, _, _, r, _ => rfl
  | lo, ch :: chs, acc, haccLen, hlo1, hmatch, hfull, r, hr => by
      have htw_eq : DyadicVec.getMSB 6 eVec (((2 * s + 1) * lo) % 64) =
          e64Arr.getD (((2 * s + 1) * lo) % 64) ⟨0, 0, 0⟩ :=
        hVec _ (Nat.mod_lt _ (by decide))
      set tw := e64Arr.getD (((2 * s + 1) * lo) % 64) ⟨0, 0, 0⟩
      have hstep := sumListChunkSeq_spec S n tw (64 * lo) ch.toList acc
      have hch_eq : ch = kapLoArr.getD (lo - 1) #[] := by
        simpa using hmatch 0 (by simp)
      have hkap_elem : r < ch.toList.length →
          ch.toList.getD r 0 = chunkGetInt kapLoArr (64 * lo + r - 64) := by
        intro hrl
        have hdiv : (64 * lo + r - 64) / 64 = lo - 1 := by omega
        have hmod : (64 * lo + r - 64) % 64 = r := by omega
        unfold chunkGetInt
        rw [hdiv, hmod, ← hch_eq]
        have hr_sz : r < ch.size := by simpa using hrl
        simp only [Array.getD, hr_sz, dite_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hrl, Option.getD_some]
        rfl
      have hleaf_eq : r < ch.toList.length →
          leafFromKap S n (Nat.pow 2048 n) tw (64 * lo + r) (ch.toList.getD r 0) =
          sumQLeaf S kapLoArr e64Arr s n (Nat.pow 2048 n) r lo := by
        intro hrl
        unfold leafFromKap sumQLeaf
        rw [hkap_elem hrl]
        simp only [forceInt_eq, tw]
      cases chs with
      | nil =>
        unfold sumAllChunksSeq
        rw [htw_eq]
        cases htw : tw with
        | mk twre twim twrad =>
          simp only [sumAllChunksSeq]
          have hs := hstep.2 r (by omega)
          rw [htw] at hs
          rw [hs]
          have hlen_eq : ch.toList.length = ch.size := rfl
          simp only [List.length_cons, List.length_nil, Nat.sub_self, List.getD_cons_zero,
            Nat.zero_add, hlen_eq]
          split_ifs with hrl
          · rw [← htw, hleaf_eq (by simpa [hlen_eq] using hrl)]
            simp only [sumQSeq, Nat.add_zero, addTri_zero_left]
          · simp only [sumQSeq, addTri_zero_right]
      | cons ch2 chs2 =>
        have hch_sz : ch.size = 64 := hfull 0 (by simp)
        have hch_len : ch.toList.length = 64 := hch_sz
        have hrl : r < ch.toList.length := by omega
        unfold sumAllChunksSeq
        rw [htw_eq]
        cases htw : tw with
        | mk twre twim twrad =>
          dsimp only
          set acc1 := sumListChunkSeq S (Int.ofNat (Nat.pow 2048 n)) n twre twim twrad (64 * lo) ch.toList acc
          have hacc1_len : acc1.length = 64 := by
            have h1 := hstep.1; rw [htw] at h1; exact h1.trans haccLen
          have hacc1_r : acc1.getD r (0, 0, 0) =
              addTri (acc.getD r (0, 0, 0)) (sumQLeaf S kapLoArr e64Arr s n (Nat.pow 2048 n) r lo) := by
            have hs := hstep.2 r (by omega)
            rw [htw] at hs
            rw [show acc1 = _ from rfl, hs]
            simp only [hrl, ↓reduceIte]
            rw [← htw, hleaf_eq hrl]
          have hmatch' : ∀ i < (ch2 :: chs2).length, (ch2 :: chs2).getD i #[] = kapLoArr.getD (lo + 1 - 1 + i) #[] := by
            intro i hi
            have hm := hmatch (i + 1) (by simp at hi ⊢; omega)
            simpa [show lo - 1 + (i + 1) = lo + 1 - 1 + i by omega] using hm
          have hfull' : ∀ i, i + 1 < (ch2 :: chs2).length → ((ch2 :: chs2).getD i #[]).size = 64 := by
            intro i hi
            exact hfull (i + 1) (by simp at hi ⊢; omega)
          have hih := sumAllChunksSeq_spec S kapLoArr e64Arr eVec s n hVec
            (lo + 1) (ch2 :: chs2) acc1 hacc1_len (by omega) hmatch' hfull' r hr
          rw [hih, hacc1_r]
          simp only [List.length_cons, Nat.add_sub_cancel]
          set lastLen := ((ch2 :: chs2).getD chs2.length #[]).size
          have hlast_eq : (ch :: ch2 :: chs2).getD (chs2.length + 1) #[] = (ch2 :: chs2).getD chs2.length #[] := rfl
          rw [hlast_eq]
          set tailCnt := chs2.length + (if r < lastLen then 1 else 0)
          have htot : (chs2.length + 1) + (if r < lastLen then 1 else 0) = 1 + tailCnt := by omega
          rw [htot, addTri_assoc]
          congr 1
          have h1 : sumQLeaf S kapLoArr e64Arr s n (Nat.pow 2048 n) r lo =
              sumQSeq (sumQLeaf S kapLoArr e64Arr s n (Nat.pow 2048 n) r) lo 1 := by
            simp only [sumQSeq, Nat.add_zero, addTri_zero_left]
          rw [h1]
          exact sumQSeq_split (sumQLeaf S kapLoArr e64Arr s n (Nat.pow 2048 n) r) lo 1 tailCnt

def finListSeq (S : Int) : List (Int × Int × Int) → List CBall
  | [] => []
  | (reAcc, imAcc, errAcc) :: xs =>
    forceInt (Int.ediv reAcc S) fun re =>
    forceInt (Int.ediv imAcc S) fun im =>
    forceInt (Int.add (Int.ediv errAcc S) 2) fun rad =>
      ⟨re, im, rad⟩ :: finListSeq S xs

private lemma finListSeq_getD (S : Int) :
    ∀ (xs : List (Int × Int × Int)) (r : ℕ), r < xs.length →
      (finListSeq S xs).getD r ⟨0, 0, 0⟩ =
        match xs.getD r (0, 0, 0) with
        | (reAcc, imAcc, errAcc) => ⟨Int.ediv reAcc S, Int.ediv imAcc S, Int.add (Int.ediv errAcc S) 2⟩
  | [], _, hr => by simp at hr
  | (reAcc, imAcc, errAcc) :: xs, r, hr => by
      cases r with
      | zero => simp [finListSeq, forceInt_eq]
      | succ r =>
        simp only [List.length_cons] at hr
        simpa [finListSeq, forceInt_eq] using finListSeq_getD S xs r (by omega)

def evalStripe64Seq (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (p2Arr : Array (Array CBall)) (s n : ℕ) : DyadicVec CBall 6 :=
  forceInt (Int.ofNat (Nat.pow 2048 n)) fun p2nI =>
  match listToDVecMSBAux 6 e64Arr.toList with
  | (eVec, _) =>
    match chunkGetCB p2Arr (6 * s), chunkGetCB p2Arr (6 * s + 1),
          chunkGetCB p2Arr (6 * s + 2), chunkGetCB p2Arr (6 * s + 3),
          chunkGetCB p2Arr (6 * s + 4), chunkGetCB p2Arr (6 * s + 5) with
    | ⟨r0, i0, d0⟩, ⟨r1, i1, d1⟩, ⟨r2, i2, d2⟩, ⟨r3, i3, d3⟩, ⟨r4, i4, d4⟩, ⟨r5, i5, d5⟩ =>
      let e4096 := powVecAux S ⟨S, 0, 0⟩
        [⟨r0, i0, d0⟩, ⟨r1, i1, d1⟩, ⟨r2, i2, d2⟩, ⟨r3, i3, d3⟩, ⟨r4, i4, d4⟩, ⟨r5, i5, d5⟩] 6
      let sums := sumAllChunksSeq S p2nI eVec s n 1 kapLoArr.toList (List.replicate 64 (0, 0, 0))
      let qVec := listToDVecLSB 6 (finListSeq S sums)
      let inp := zip2CBallFast (cbMulUnit S) 6 qVec e4096
      fftCBallFast S 6 inp (mkCBallStackVec eVec 6)

private lemma e64_list_getD_eq (e64Arr : Array CBall) (j : ℕ) :
    e64Arr.toList.getD j ⟨0, 0, 0⟩ = e64Arr.getD j ⟨0, 0, 0⟩ := by
  by_cases hlt : j < e64Arr.size
  · have hlt' : j < e64Arr.toList.length := hlt
    simp only [Array.getD, hlt, dite_true, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt', Option.getD_some]
    rfl
  · have hge : e64Arr.toList.length ≤ j := by rw [Array.length_toList]; omega
    simp only [Array.getD, hlt, dite_false, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hge, Option.getD_none]

private lemma sumListChunkSeq_length (S p2nI : Int) (n : ℕ) (twre twim twrad : Int) :
    ∀ (base : ℕ) (ks : List Int) (acc : List (Int × Int × Int)),
      (sumListChunkSeq S p2nI n twre twim twrad base ks acc).length = acc.length
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | base, kap :: ks, (reA, imA, errA) :: as => by
      simp only [sumListChunkSeq, forceInt_eq, List.length_cons]
      exact congrArg Nat.succ (sumListChunkSeq_length S p2nI n twre twim twrad (base + 1) ks as)

private lemma sumAllChunksSeq_length (S p2nI : Int) (eVec : DyadicVec CBall 6) (s n : ℕ) :
    ∀ (lo : ℕ) (chs : List (Array Int)) (acc : List (Int × Int × Int)),
      (sumAllChunksSeq S p2nI eVec s n lo chs acc).length = acc.length
  | _, [], _ => rfl
  | lo, ch :: chs, acc => by
      unfold sumAllChunksSeq
      cases DyadicVec.getMSB 6 eVec (((2 * s + 1) * lo) % 64) with
      | mk twre twim twrad =>
        dsimp only
        rw [sumAllChunksSeq_length S p2nI eVec s n (lo + 1) chs,
            sumListChunkSeq_length]

private lemma evalStripe64Seq_eq (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (p2Arr : Array (Array CBall)) (s n : ℕ)
    (hshape : kapShapeOk kapLoArr = true) :
    evalStripe64Seq S kapLoArr e64Arr p2Arr s n =
      evalStripe64 S kapLoArr e64Arr p2Arr s n := by
  have hkap := kapShapeOkAux_spec 23 kapLoArr.toList hshape
  unfold evalStripe64Seq evalStripe64
  rw [forceInt_eq]
  have heVec := (listToDVecMSBAux_spec 6 e64Arr.toList).1
  cases hm : listToDVecMSBAux 6 e64Arr.toList with
  | mk eVec rest =>
    rw [hm] at heVec
    have hVec : ∀ j < 64, DyadicVec.getMSB 6 eVec j = e64Arr.getD j ⟨0, 0, 0⟩ := by
      intro j hj
      rw [heVec j (by simpa using hj), e64_list_getD_eq]
    cases chunkGetCB p2Arr (6 * s)
    cases chunkGetCB p2Arr (6 * s + 1)
    cases chunkGetCB p2Arr (6 * s + 2)
    cases chunkGetCB p2Arr (6 * s + 3)
    cases chunkGetCB p2Arr (6 * s + 4)
    cases chunkGetCB p2Arr (6 * s + 5)
    dsimp only
    rw [fftCBallFast_eq, zip2CBallFast_eq, mkCBallStackVec_eq e64Arr eVec hVec 6 (le_refl _)]
    congr 2
    apply dvec_ext_getLSB 6
    intro r hr
    have hr64 : r < 64 := by simpa using hr
    rw [DyadicVec.getLSB_ofFnLSB 6 _ r hr, getLSB_listToDVecLSB 6 _ r hr]
    set sums := sumAllChunksSeq S (Int.ofNat (Nat.pow 2048 n)) eVec s n 1 kapLoArr.toList (List.replicate 64 (0, 0, 0))
    have hsums_len : sums.length = 64 := by
      simpa [sums] using sumAllChunksSeq_length S (Int.ofNat (Nat.pow 2048 n)) eVec s n 1 kapLoArr.toList (List.replicate 64 (0, 0, 0))
    rw [finListSeq_getD S sums r (by omega)]
    have hmatch : ∀ i < kapLoArr.toList.length, kapLoArr.toList.getD i #[] = kapLoArr.getD (1 - 1 + i) #[] := by
      intro i hi
      have hlt : i < kapLoArr.size := hi
      simp only [Nat.sub_self, Nat.zero_add, Array.getD, hlt, dite_true,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rfl
    have hfull : ∀ i, i + 1 < kapLoArr.toList.length → (kapLoArr.toList.getD i #[]).size = 64 := by
      intro i hi
      exact hkap.2.1 i (by omega)
    have hsum_r := sumAllChunksSeq_spec S kapLoArr e64Arr eVec s n hVec 1 kapLoArr.toList
      (List.replicate 64 (0, 0, 0)) (List.length_replicate) (le_refl _) hmatch hfull r hr64
    have hnonempty : ∃ c cs, kapLoArr.toList = c :: cs := by
      cases hc : kapLoArr.toList with
      | nil => simp [hc] at hkap
      | cons c cs => exact ⟨c, cs, rfl⟩
    rcases hnonempty with ⟨c0, cs0, hlist⟩
    rw [hlist] at hsum_r
    dsimp only at hsum_r
    have hlen_cs : (c0 :: cs0).length = 24 := by rw [← hlist]; exact hkap.1
    have hlast_sz : ((c0 :: cs0).getD 23 #[]).size = 1 := by
      rw [← hlist]; exact hkap.2.2
    have hrep : (List.replicate 64 ((0 : Int), (0 : Int), (0 : Int))).getD r (0, 0, 0) = (0, 0, 0) := by
      have hlen_rep : r < (List.replicate 64 ((0 : Int), (0 : Int), (0 : Int))).length := by
        simp [hr64]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_rep,
        Option.getD_some, List.getElem_replicate]
    rw [hrep, addTri_zero_left, hlen_cs] at hsum_r
    rw [show 24 - 1 = 23 from rfl, hlast_sz] at hsum_r
    have htot_eq : 23 + (if r < 1 then 1 else 0) = (if r = 0 then 25 else 24) - 1 := by
      cases r <;> simp
    rw [htot_eq] at hsum_r
    have hsums_eq : sums.getD r (0, 0, 0) =
        sumQAux S kapLoArr e64Arr s n (Nat.pow 2048 n) r 1 (if r = 0 then 25 else 24) 5 := by
      dsimp only [sums]
      rw [hlist, hsum_r]
      exact (sumQAux_eq_sumQSeq S kapLoArr e64Arr s n (Nat.pow 2048 n) r 5 1
        (if r = 0 then 25 else 24) (by split_ifs <;> decide)).symm
    rw [hsums_eq]
    unfold evalR
    cases sumQAux S kapLoArr e64Arr s n (Nat.pow 2048 n) r 1 (if r = 0 then 25 else 24) 5 with
    | mk reAcc p =>
      cases p with | mk imAcc errAcc =>
      simp only [forceInt_eq]


def checkDVecMSBAux (n M_lo count : ℕ) (rad : Int) :
    (d : ℕ) → DyadicVec CBall d → ℕ → List Int → Bool × List Int
  | 0, z, M, ms =>
    if Nat.ble M_lo M && Nat.blt M (M_lo + count) then
      match ms with
      | m :: rest =>
        match extractMod4 n z with
        | (v, r) =>
          (ile (Int.sub m rad) (Int.sub v r) && ile (Int.add v r) (Int.add m rad), rest)
      | [] =>
        match extractMod4 n z with
        | (v, r) =>
          (ile (Int.sub 0 rad) (Int.sub v r) && ile (Int.add v r) (Int.add 0 rad), [])
    else (true, ms)
  | d + 1, (l, r), M, ms =>
    if Nat.ble (M + 2 ^ (d + 1)) M_lo || Nat.ble (M_lo + count) M then (true, ms)
    else
      match checkDVecMSBAux n M_lo count rad d l M ms with
      | (true, ms1) => checkDVecMSBAux n M_lo count rad d r (M + 2 ^ d) ms1
      | (false, ms1) => (false, ms1)

private def overlapCount (M_lo count base len : ℕ) : ℕ :=
  min (base + len) (M_lo + count) - max base M_lo

private lemma checkDVecMSBAux_spec (n M_lo count : ℕ) (rad : Int) :
    ∀ (d : ℕ) (t : DyadicVec CBall d) (base : ℕ) (ms : List Int),
      (checkDVecMSBAux n M_lo count rad d t base ms).1 = true →
      (checkDVecMSBAux n M_lo count rad d t base ms).2 = ms.drop (overlapCount M_lo count base (2 ^ d)) ∧
      ∀ idx < count, base ≤ M_lo + idx → M_lo + idx < base + 2 ^ d →
        let vr := extractMod4 n (DyadicVec.getMSB d t (M_lo + idx - base))
        let m := ms.getD (M_lo + idx - max base M_lo) 0
        ile (Int.sub m rad) (Int.sub vr.1 vr.2) = true ∧
        ile (Int.add vr.1 vr.2) (Int.add m rad) = true
  | 0, z, base, ms, h => by
      unfold checkDVecMSBAux at h ⊢
      by_cases hin : M_lo ≤ base ∧ base < M_lo + count
      · have hcond : (Nat.ble M_lo base && Nat.blt base (M_lo + count)) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact hin
        simp only [hcond, ↓reduceIte] at h ⊢
        have hov : overlapCount M_lo count base (2 ^ 0) = 1 := by
          unfold overlapCount; omega
        cases ms with
        | nil =>
          cases hvr : extractMod4 n z with
          | mk v r =>
            rw [hvr] at h
            dsimp only at h ⊢
            refine ⟨by rw [hov]; rfl, fun idx hidx hlo hhi => ?_⟩
            have hM : M_lo + idx = base := by omega
            simp only [hM, DyadicVec.getMSB, hvr, List.getD_nil]
            simpa only [Bool.and_eq_true] using h
        | cons m rest =>
          cases hvr : extractMod4 n z with
          | mk v r =>
            rw [hvr] at h
            dsimp only at h ⊢
            refine ⟨by rw [hov]; rfl, fun idx hidx hlo hhi => ?_⟩
            have hM : M_lo + idx = base := by omega
            simp only [hM, DyadicVec.getMSB, hvr, show base - max base M_lo = 0 by omega, List.getD_cons_zero]
            simpa only [Bool.and_eq_true] using h
      · have hcond : (Nat.ble M_lo base && Nat.blt base (M_lo + count)) = false := by
          cases hb : (Nat.ble M_lo base && Nat.blt base (M_lo + count))
          · rfl
          · exfalso; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb; exact hin hb
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hov : overlapCount M_lo count base (2 ^ 0) = 0 := by
          unfold overlapCount; omega
        exact ⟨by rw [hov]; rfl, fun idx hidx hlo hhi => by omega⟩
  | d + 1, (l, r), base, ms, h => by
      dsimp only [checkDVecMSBAux] at h ⊢
      by_cases hdisj : base + 2 ^ (d + 1) ≤ M_lo ∨ M_lo + count ≤ base
      · have hcond : (Nat.ble (base + 2 ^ (d + 1)) M_lo || Nat.ble (M_lo + count) base) = true := by
          simp only [Bool.or_eq_true, Nat.ble_eq]; exact hdisj
        simp only [hcond, ↓reduceIte] at h ⊢
        have hov : overlapCount M_lo count base (2 ^ (d + 1)) = 0 := by
          unfold overlapCount; omega
        exact ⟨by rw [hov]; rfl, fun idx hidx hlo hhi => by omega⟩
      · have hcond : (Nat.ble (base + 2 ^ (d + 1)) M_lo || Nat.ble (M_lo + count) base) = false := by
          cases hb : (Nat.ble (base + 2 ^ (d + 1)) M_lo || Nat.ble (M_lo + count) base)
          · rfl
          · exfalso; simp only [Bool.or_eq_true, Nat.ble_eq] at hb; exact hdisj hb
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hl : checkDVecMSBAux n M_lo count rad d l base ms with
        | mk bl ms1 =>
          rw [hl] at h
          cases bl with
          | false => simp at h
          | true =>
            dsimp only at h ⊢
            have ihl := checkDVecMSBAux_spec n M_lo count rad d l base ms (by rw [hl])
            rw [hl] at ihl
            have ihr := checkDVecMSBAux_spec n M_lo count rad d r (base + 2 ^ d) ms1 h
            have hadd_ov : overlapCount M_lo count base (2 ^ d) +
                overlapCount M_lo count (base + 2 ^ d) (2 ^ d) =
                overlapCount M_lo count base (2 ^ (d + 1)) := by
              unfold overlapCount; rw [pow_succ']; omega
            refine ⟨?_, fun idx hidx hlo hhi => ?_⟩
            · dsimp only at ihr ihl ⊢
              rw [ihr.1, ihl.1, List.drop_drop, hadd_ov]
            · simp only [DyadicVec.getMSB]
              split_ifs with hlt
              · exact ihl.2 idx hidx hlo (by omega)
              · have hsub : M_lo + idx - base - 2 ^ d = M_lo + idx - (base + 2 ^ d) := by omega
                rw [hsub]
                have hr_res := ihr.2 idx hidx (by omega) (by rw [pow_succ'] at hhi; omega)
                dsimp only at ihl
                rw [ihl.1] at hr_res
                have hdrop_get : (ms.drop (overlapCount M_lo count base (2 ^ d))).getD
                    (M_lo + idx - max (base + 2 ^ d) M_lo) 0 =
                    ms.getD (M_lo + idx - max base M_lo) 0 := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
                  congr 2
                  have hge : base + 2 ^ d ≤ M_lo + idx := by omega
                  have hle_cnt : base + 2 ^ d ≤ M_lo + count := by omega
                  unfold overlapCount
                  rw [min_eq_left hle_cnt]
                  rcases le_or_gt M_lo base with h1 | h1
                  · rw [max_eq_left h1, max_eq_left (by omega : M_lo ≤ base + 2 ^ d)]; omega
                  · rcases le_or_gt M_lo (base + 2 ^ d) with h2 | h2
                    · rw [max_eq_right h1.le, max_eq_left h2]; omega
                    · rw [max_eq_right h1.le, max_eq_right h2.le]; omega
                simpa only [hdrop_get] using hr_res

def checkStripeFast (S : Int) (kapLoArr : Array (Array Int)) (e64Arr : Array CBall)
    (p2Arr : Array (Array CBall)) (s n M_lo count : ℕ) (mids : Array Int) (rad : Int) : Bool :=
  if kapShapeOk kapLoArr then
    (checkDVecMSBAux n M_lo count rad 6 (evalStripe64Seq S kapLoArr e64Arr p2Arr s n) 0 mids.toList).1
  else false

private lemma checkStripeRangeAux_true (out : DyadicVec CBall 6) (n M_lo count : ℕ)
    (mids : Array Int) (rad : Int)
    (hall : ∀ idx < count,
      let vr := extractMod4 n (DyadicVec.getMSB 6 out (M_lo + idx))
      let m := mids.getD idx 0
      ile (Int.sub m rad) (Int.sub vr.1 vr.2) = true ∧
      ile (Int.add vr.1 vr.2) (Int.add m rad) = true) :
    ∀ (dep lo hi : ℕ), hi ≤ count → hi - lo ≤ 2 ^ dep →
      checkStripeRangeAux out n M_lo mids rad lo hi (dep + 1) = true
  | 0, lo, hi, hhi, hspan => by
      unfold checkStripeRangeAux
      split_ifs with h1 h2
      · rfl
      · have hlt : lo < count := by omega
        simpa only [Bool.and_eq_true] using hall lo hlt
      · omega
  | dep + 1, lo, hi, hhi, hspan => by
      unfold checkStripeRangeAux
      split_ifs with h1 h2
      · rfl
      · have hlt : lo < count := by omega
        simpa only [Bool.and_eq_true] using hall lo hlt
      · simp only [Bool.and_eq_true]
        have hmid1 : (lo + hi) / 2 - lo ≤ 2 ^ dep := by rw [pow_succ'] at hspan; omega
        have hmid2 : hi - (lo + hi) / 2 ≤ 2 ^ dep := by rw [pow_succ'] at hspan; omega
        exact ⟨checkStripeRangeAux_true out n M_lo count mids rad hall dep lo ((lo + hi) / 2) (by omega) hmid1,
               checkStripeRangeAux_true out n M_lo count mids rad hall dep ((lo + hi) / 2) hi hhi hmid2⟩

lemma checkStripe_of_checkStripeFast {S : Int} {kapLoArr : Array (Array Int)}
    {e64Arr : Array CBall} {p2Arr : Array (Array CBall)}
    {s n M_lo count : ℕ} (hbound : M_lo + count ≤ 64)
    {mids : Array Int} {rad : Int}
    (hchk : checkStripeFast S kapLoArr e64Arr p2Arr s n M_lo count mids rad = true) :
    checkStripe S kapLoArr e64Arr p2Arr s n M_lo count mids rad = true := by
  unfold checkStripeFast at hchk
  cases hsh : kapShapeOk kapLoArr with
  | false => simp [hsh] at hchk
  | true =>
    simp only [hsh, ↓reduceIte] at hchk
    rw [evalStripe64Seq_eq S kapLoArr e64Arr p2Arr s n hsh] at hchk
    unfold checkStripe checkStripeRange
    refine checkStripeRangeAux_true _ n M_lo count mids rad ?_ 6 0 count (le_refl _) (by omega)
    intro idx hidx
    have h := (checkDVecMSBAux_spec n M_lo count rad 6
      (evalStripe64 S kapLoArr e64Arr p2Arr s n) 0 mids.toList hchk).2 idx hidx (Nat.zero_le _) (by omega)
    have hmx : M_lo + idx - max 0 M_lo = idx := by omega
    have hmids_eq : mids.toList.getD idx 0 = mids.getD idx 0 := by
      by_cases hlt : idx < mids.size
      · have hlt' : idx < mids.toList.length := hlt
        simp only [Array.getD, hlt, dite_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt', Option.getD_some]
        rfl
      · have hge : mids.toList.length ≤ idx := by rw [Array.length_toList]; omega
        simp only [Array.getD, hlt, dite_false, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none hge, Option.getD_none]
    simpa only [Nat.sub_zero, hmx, hmids_eq] using h

theorem mem_of_checkStripeFast {S : Int} (hS : 0 < S) {kapLoArr : Array (Array Int)}
    {e64Arr : Array CBall} {p2Arr : Array (Array CBall)} {kapReal : ℕ → ℝ}
    (hkap : ∀ k, 64 ≤ k → k ≤ 1536 →
      ((chunkGetInt kapLoArr (k - 64) : Int) : ℝ) / (S : ℝ) ≤ kapReal k ∧
      kapReal k ≤ (((chunkGetInt kapLoArr (k - 64) + 1 : Int)) : ℝ) / (S : ℝ))
    (he64 : ∀ j < 64, (e64Arr.getD j ⟨0, 0, 0⟩).Mem S
      (Real.cos (2 * Real.pi * (j : ℝ) / 64))
      (Real.sin (2 * Real.pi * (j : ℝ) / 64)))
    (s n M_lo count : ℕ) (hbound : M_lo + count ≤ 64)
    (hp2 : ∀ b < 6, (chunkGetCB p2Arr (6 * s + b)).Mem S
      (Real.cos ((2 ^ b : ℕ) * (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096)))
      (Real.sin ((2 ^ b : ℕ) * (2 * Real.pi * ((2 * s + 1 : ℕ) : ℝ) / 4096))))
    {mids : Array Int} {rad : Int}
    (hchk : checkStripeFast S kapLoArr e64Arr p2Arr s n M_lo count mids rad = true) :
    ∀ idx < count,
      let M := M_lo + idx
      let c_m : ℝ := ((2 * (32 * M + s) + 1 : ℕ) : ℝ) / 64
      DIv.Mem S
        (∑ k ∈ Finset.Icc 64 1536,
          kapReal k * ((k : ℝ) / 2048) ^ n *
            Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)))
        ⟨mids.getD idx 0 - rad, mids.getD idx 0 + rad⟩ :=
  mem_of_checkStripe hS hkap he64 s n M_lo count hbound hp2
    (checkStripe_of_checkStripeFast hbound hchk)

end ErdosC97a
