module

public import C97a.SiMarchFull
public import C97a.SiMarchData0
public import C97a.SiMarchData1
public import C97a.SiMarchData2


@[expose] public section

open Real Finset

namespace ErdosC97a

def siPlusBdyArr : Array (Array DIv) := #[siPlusBdy_0, siPlusBdy_1, siPlusBdy_2, siPlusBdy_3, siPlusBdy_4, siPlusBdy_5, siPlusBdy_6, siPlusBdy_7, siPlusBdy_8, siPlusBdy_9, siPlusBdy_10, siPlusBdy_11, siPlusBdy_12, siPlusBdy_13]
def siMinusBdyArr : Array (Array DIv) := #[siMinusBdy_0, siMinusBdy_1, siMinusBdy_2, siMinusBdy_3, siMinusBdy_4, siMinusBdy_5, siMinusBdy_6, siMinusBdy_7, siMinusBdy_8, siMinusBdy_9, siMinusBdy_10, siMinusBdy_11, siMinusBdy_12, siMinusBdy_13]

@[inline] def getSiPlusBdy (k b : ℕ) : DIv := (siPlusBdyArr.getD k #[]).getD b ⟨0, 0⟩
@[inline] def getSiMinusBdy (k b : ℕ) : DIv := (siMinusBdyArr.getD k #[]).getD b ⟨0, 0⟩


def checkAnchors (k : ℕ) : Bool :=
  let mk := jumpMkArr.getD k 0
  let cs := DIv.cosSin108 (v0Minus108 k mk)
  let tgt := vMkCosSinArr.getD k (⟨0, 0⟩, ⟨0, 0⟩)
  let sL := DIv.siMaclaurin S108 24 (vEdgeMinus108 k mk)
  let sR := DIv.siMaclaurin S108 24 (vEdgeMinus108 k (mk + 1))
  checkDIvSub cs.1 tgt.1 && checkDIvSub cs.2 tgt.2 &&
  checkDIvSub sL (siLArr.getD k ⟨0, 0⟩) && checkDIvSub sR (siRArr.getD k ⟨0, 0⟩)


def marchPlus (k : ℕ) : ℕ → ℕ → DIv → Bool × DIv
  | 0, _, cur => (true, cur)
  | steps + 1, m, cur =>
    let mk := jumpMkArr.getD k 0
    let v0 := v0Plus108 k m
    if ile 1 v0.lo || ile v0.hi (-1) then
      let cs := rotN (vMkCosSinArr.getD k (⟨0, 0⟩, ⟨0, 0⟩)) ((m + mk + 1) % 4)
      marchPlus k steps (m + 1) (siStepUpFast v0 cs cur)
    else (false, cur)

def marchMinusDown (k : ℕ) : ℕ → ℕ → DIv → Bool × DIv
  | 0, _, cur => (true, cur)
  | steps + 1, mTop, cur =>
    let m := mTop - 1
    let mk := jumpMkArr.getD k 0
    let v0 := v0Minus108 k m
    if ile 1 v0.lo || ile v0.hi (-1) then
      let cs := rotN (vMkCosSinArr.getD k (⟨0, 0⟩, ⟨0, 0⟩)) ((mk - m) % 4)
      marchMinusDown k steps m (siStepUpFast v0 cs cur)
    else (false, cur)

def marchMinusUp (k : ℕ) : ℕ → ℕ → DIv → Bool × DIv
  | 0, _, cur => (true, cur)
  | steps + 1, m, cur =>
    let mk := jumpMkArr.getD k 0
    let v0 := v0Minus108 k m
    if ile 1 v0.lo || ile v0.hi (-1) then
      let cs := rotN (vMkCosSinArr.getD k (⟨0, 0⟩, ⟨0, 0⟩)) ((4 - (m - mk) % 4) % 4)
      marchMinusUp k steps (m + 1) (siStepDownFast v0 cs cur)
    else (false, cur)

lemma nz_of_ile_or {vlo vhi : Int} (h : (ile 1 vlo || ile vhi (-1)) = true) :
    0 < vlo ∨ vhi < 0 := by
  simp only [Bool.or_eq_true, ile_eq_true_iff] at h
  omega


def checkPlusBlock (k b : ℕ) : Bool :=
  match marchPlus k 4 (4 * b) (getSiPlusBdy k b) with
  | (ok, fin) => ok && checkDIvSub fin (getSiPlusBdy k (b + 1))

def checkPlusRange (k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, b => checkPlusBlock k b && checkPlusRange k cnt (b + 1)

def checkMinusDownBlock (k b : ℕ) : Bool :=
  match marchMinusDown k 4 (4 * (b + 1)) (getSiMinusBdy k (b + 1)) with
  | (ok, fin) => ok && checkDIvSub fin (getSiMinusBdy k b)

def checkMinusDownRange (k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, b => checkMinusDownBlock k b && checkMinusDownRange k cnt (b + 1)

def checkMinusUpBlock (k b : ℕ) : Bool :=
  match marchMinusUp k 4 (4 * b) (getSiMinusBdy k b) with
  | (ok, fin) => ok && checkDIvSub fin (getSiMinusBdy k (b + 1))

def checkMinusUpRange (k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, b => checkMinusUpBlock k b && checkMinusUpRange k cnt (b + 1)

def checkJumpBdy (k : ℕ) : Bool :=
  let mk := jumpMkArr.getD k 0
  let bk := mk / 4
  match marchMinusDown k (mk - 4 * bk) mk (siLArr.getD k ⟨0, 0⟩),
        marchMinusUp k (4 * (bk + 1) - (mk + 1)) (mk + 1) (siRArr.getD k ⟨0, 0⟩) with
  | (okL, finL), (okR, finR) =>
    okL && checkDIvSub finL (getSiMinusBdy k bk) &&
    okR && checkDIvSub finR (getSiMinusBdy k (bk + 1)) &&
    checkDIvSub (getSiMinusBdy k 0) (getSiPlusBdy k 0)


lemma checkPlusRange_step (k : ℕ) :
    ∀ (cnt b0 : ℕ), checkPlusRange k cnt b0 = true →
      ∀ b, b0 ≤ b → b < b0 + cnt → checkPlusBlock k b = true
  | 0, _, _, _, _, _ => by omega
  | cnt + 1, b0, h, b, hlo, hhi => by
    simp only [checkPlusRange, Bool.and_eq_true] at h
    by_cases heq : b = b0
    · subst heq; exact h.1
    · exact checkPlusRange_step k cnt (b0 + 1) h.2 b (by omega) (by omega)

lemma checkMinusDownRange_step (k : ℕ) :
    ∀ (cnt b0 : ℕ), checkMinusDownRange k cnt b0 = true →
      ∀ b, b0 ≤ b → b < b0 + cnt → checkMinusDownBlock k b = true
  | 0, _, _, _, _, _ => by omega
  | cnt + 1, b0, h, b, hlo, hhi => by
    simp only [checkMinusDownRange, Bool.and_eq_true] at h
    by_cases heq : b = b0
    · subst heq; exact h.1
    · exact checkMinusDownRange_step k cnt (b0 + 1) h.2 b (by omega) (by omega)

lemma checkMinusUpRange_step (k : ℕ) :
    ∀ (cnt b0 : ℕ), checkMinusUpRange k cnt b0 = true →
      ∀ b, b0 ≤ b → b < b0 + cnt → checkMinusUpBlock k b = true
  | 0, _, _, _, _, _ => by omega
  | cnt + 1, b0, h, b, hlo, hhi => by
    simp only [checkMinusUpRange, Bool.and_eq_true] at h
    by_cases heq : b = b0
    · subst heq; exact h.1
    · exact checkMinusUpRange_step k cnt (b0 + 1) h.2 b (by omega) (by omega)

end ErdosC97a
