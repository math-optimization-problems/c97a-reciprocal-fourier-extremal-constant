module

public import C97a.SiMarchCore
import C97a.SiMarch4


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_7 : checkAnchors 7 = true := by decide +kernel
lemma jbdy_ok_7 : checkJumpBdy 7 = true := by decide +kernel

private lemma plus_ok_7_0 : checkPlusRange 7 5 0 = true := by decide +kernel
private lemma plus_ok_7_1 : checkPlusRange 7 5 5 = true := by decide +kernel
private lemma plus_ok_7_2 : checkPlusRange 7 5 10 = true := by decide +kernel
private lemma plus_ok_7_3 : checkPlusRange 7 5 15 = true := by decide +kernel
private lemma plus_ok_7_4 : checkPlusRange 7 5 20 = true := by decide +kernel
private lemma plus_ok_7_5 : checkPlusRange 7 5 25 = true := by decide +kernel
private lemma plus_ok_7_6 : checkPlusRange 7 5 30 = true := by decide +kernel
private lemma plus_ok_7_7 : checkPlusRange 7 5 35 = true := by decide +kernel
private lemma plus_ok_7_8 : checkPlusRange 7 5 40 = true := by decide +kernel
private lemma plus_ok_7_9 : checkPlusRange 7 5 45 = true := by decide +kernel
private lemma plus_ok_7_10 : checkPlusRange 7 5 50 = true := by decide +kernel
private lemma plus_ok_7_11 : checkPlusRange 7 5 55 = true := by decide +kernel
private lemma plus_ok_7_12 : checkPlusRange 7 5 60 = true := by decide +kernel
private lemma plus_ok_7_13 : checkPlusRange 7 5 65 = true := by decide +kernel
private lemma plus_ok_7_14 : checkPlusRange 7 5 70 = true := by decide +kernel
private lemma plus_ok_7_15 : checkPlusRange 7 5 75 = true := by decide +kernel

private lemma mdown_ok_7_0 : checkMinusDownRange 7 5 0 = true := by decide +kernel
private lemma mdown_ok_7_1 : checkMinusDownRange 7 5 5 = true := by decide +kernel
private lemma mdown_ok_7_2 : checkMinusDownRange 7 5 10 = true := by decide +kernel
private lemma mdown_ok_7_3 : checkMinusDownRange 7 5 15 = true := by decide +kernel
private lemma mdown_ok_7_4 : checkMinusDownRange 7 5 20 = true := by decide +kernel

private lemma mup_ok_7_0 : checkMinusUpRange 7 5 26 = true := by decide +kernel
private lemma mup_ok_7_1 : checkMinusUpRange 7 5 31 = true := by decide +kernel
private lemma mup_ok_7_2 : checkMinusUpRange 7 5 36 = true := by decide +kernel
private lemma mup_ok_7_3 : checkMinusUpRange 7 5 41 = true := by decide +kernel
private lemma mup_ok_7_4 : checkMinusUpRange 7 5 46 = true := by decide +kernel
private lemma mup_ok_7_5 : checkMinusUpRange 7 5 51 = true := by decide +kernel
private lemma mup_ok_7_6 : checkMinusUpRange 7 5 56 = true := by decide +kernel
private lemma mup_ok_7_7 : checkMinusUpRange 7 5 61 = true := by decide +kernel
private lemma mup_ok_7_8 : checkMinusUpRange 7 5 66 = true := by decide +kernel
private lemma mup_ok_7_9 : checkMinusUpRange 7 5 71 = true := by decide +kernel
private lemma mup_ok_7_10 : checkMinusUpRange 7 4 76 = true := by decide +kernel

lemma checkPlusBlock_k7 (b : ℕ) (hb : b < 80) : checkPlusBlock 7 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 7 5 0 plus_ok_7_0 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 5 plus_ok_7_1 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 10 plus_ok_7_2 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 15 plus_ok_7_3 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 20 plus_ok_7_4 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 25 plus_ok_7_5 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 30 plus_ok_7_6 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 35 plus_ok_7_7 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 40 plus_ok_7_8 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 45 plus_ok_7_9 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 50 plus_ok_7_10 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 55 plus_ok_7_11 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 60 plus_ok_7_12 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 65 plus_ok_7_13 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 70 plus_ok_7_14 b (by omega) (by omega)
  · exact checkPlusRange_step 7 5 75 plus_ok_7_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k7 (b : ℕ) (hb : b < jumpMkArr.getD 7 0 / 4) :
    checkMinusDownBlock 7 b = true := by
  have hbk : jumpMkArr.getD 7 0 / 4 = 25 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 5 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 7 5 0 mdown_ok_7_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 7 5 5 mdown_ok_7_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 7 5 10 mdown_ok_7_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 7 5 15 mdown_ok_7_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 7 5 20 mdown_ok_7_4 b (by omega) (by omega)

lemma checkMinusUpBlock_k7 (b : ℕ)
    (hb1 : jumpMkArr.getD 7 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 7 b = true := by
  have hbk : jumpMkArr.getD 7 0 / 4 = 25 := by decide
  rw [hbk] at hb1
  have hq : (b - 26) / 5 < 11 := by omega
  interval_cases hq_eq : (b - 26) / 5
  · exact checkMinusUpRange_step 7 5 26 mup_ok_7_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 31 mup_ok_7_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 36 mup_ok_7_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 41 mup_ok_7_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 46 mup_ok_7_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 51 mup_ok_7_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 56 mup_ok_7_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 61 mup_ok_7_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 66 mup_ok_7_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 5 71 mup_ok_7_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 7 4 76 mup_ok_7_10 b (by omega) (by omega)

end ErdosC97a
