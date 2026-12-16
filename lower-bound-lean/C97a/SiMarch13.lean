module

public import C97a.SiMarchCore
import C97a.SiMarch2


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_13 : checkAnchors 13 = true := by decide +kernel
lemma jbdy_ok_13 : checkJumpBdy 13 = true := by decide +kernel

private lemma plus_ok_13_0 : checkPlusRange 13 5 0 = true := by decide +kernel
private lemma plus_ok_13_1 : checkPlusRange 13 5 5 = true := by decide +kernel
private lemma plus_ok_13_2 : checkPlusRange 13 5 10 = true := by decide +kernel
private lemma plus_ok_13_3 : checkPlusRange 13 5 15 = true := by decide +kernel
private lemma plus_ok_13_4 : checkPlusRange 13 5 20 = true := by decide +kernel
private lemma plus_ok_13_5 : checkPlusRange 13 5 25 = true := by decide +kernel
private lemma plus_ok_13_6 : checkPlusRange 13 5 30 = true := by decide +kernel
private lemma plus_ok_13_7 : checkPlusRange 13 5 35 = true := by decide +kernel
private lemma plus_ok_13_8 : checkPlusRange 13 5 40 = true := by decide +kernel
private lemma plus_ok_13_9 : checkPlusRange 13 5 45 = true := by decide +kernel
private lemma plus_ok_13_10 : checkPlusRange 13 5 50 = true := by decide +kernel
private lemma plus_ok_13_11 : checkPlusRange 13 5 55 = true := by decide +kernel
private lemma plus_ok_13_12 : checkPlusRange 13 5 60 = true := by decide +kernel
private lemma plus_ok_13_13 : checkPlusRange 13 5 65 = true := by decide +kernel
private lemma plus_ok_13_14 : checkPlusRange 13 5 70 = true := by decide +kernel
private lemma plus_ok_13_15 : checkPlusRange 13 5 75 = true := by decide +kernel

private lemma mdown_ok_13_0 : checkMinusDownRange 13 5 0 = true := by decide +kernel
private lemma mdown_ok_13_1 : checkMinusDownRange 13 5 5 = true := by decide +kernel
private lemma mdown_ok_13_2 : checkMinusDownRange 13 5 10 = true := by decide +kernel
private lemma mdown_ok_13_3 : checkMinusDownRange 13 5 15 = true := by decide +kernel
private lemma mdown_ok_13_4 : checkMinusDownRange 13 5 20 = true := by decide +kernel
private lemma mdown_ok_13_5 : checkMinusDownRange 13 5 25 = true := by decide +kernel
private lemma mdown_ok_13_6 : checkMinusDownRange 13 5 30 = true := by decide +kernel

private lemma mup_ok_13_0 : checkMinusUpRange 13 5 36 = true := by decide +kernel
private lemma mup_ok_13_1 : checkMinusUpRange 13 5 41 = true := by decide +kernel
private lemma mup_ok_13_2 : checkMinusUpRange 13 5 46 = true := by decide +kernel
private lemma mup_ok_13_3 : checkMinusUpRange 13 5 51 = true := by decide +kernel
private lemma mup_ok_13_4 : checkMinusUpRange 13 5 56 = true := by decide +kernel
private lemma mup_ok_13_5 : checkMinusUpRange 13 5 61 = true := by decide +kernel
private lemma mup_ok_13_6 : checkMinusUpRange 13 5 66 = true := by decide +kernel
private lemma mup_ok_13_7 : checkMinusUpRange 13 5 71 = true := by decide +kernel
private lemma mup_ok_13_8 : checkMinusUpRange 13 4 76 = true := by decide +kernel

lemma checkPlusBlock_k13 (b : ℕ) (hb : b < 80) : checkPlusBlock 13 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 13 5 0 plus_ok_13_0 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 5 plus_ok_13_1 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 10 plus_ok_13_2 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 15 plus_ok_13_3 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 20 plus_ok_13_4 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 25 plus_ok_13_5 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 30 plus_ok_13_6 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 35 plus_ok_13_7 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 40 plus_ok_13_8 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 45 plus_ok_13_9 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 50 plus_ok_13_10 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 55 plus_ok_13_11 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 60 plus_ok_13_12 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 65 plus_ok_13_13 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 70 plus_ok_13_14 b (by omega) (by omega)
  · exact checkPlusRange_step 13 5 75 plus_ok_13_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k13 (b : ℕ) (hb : b < jumpMkArr.getD 13 0 / 4) :
    checkMinusDownBlock 13 b = true := by
  have hbk : jumpMkArr.getD 13 0 / 4 = 35 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 7 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 13 5 0 mdown_ok_13_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 13 5 5 mdown_ok_13_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 13 5 10 mdown_ok_13_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 13 5 15 mdown_ok_13_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 13 5 20 mdown_ok_13_4 b (by omega) (by omega)
  · exact checkMinusDownRange_step 13 5 25 mdown_ok_13_5 b (by omega) (by omega)
  · exact checkMinusDownRange_step 13 5 30 mdown_ok_13_6 b (by omega) (by omega)

lemma checkMinusUpBlock_k13 (b : ℕ)
    (hb1 : jumpMkArr.getD 13 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 13 b = true := by
  have hbk : jumpMkArr.getD 13 0 / 4 = 35 := by decide
  rw [hbk] at hb1
  have hq : (b - 36) / 5 < 9 := by omega
  interval_cases hq_eq : (b - 36) / 5
  · exact checkMinusUpRange_step 13 5 36 mup_ok_13_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 5 41 mup_ok_13_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 5 46 mup_ok_13_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 5 51 mup_ok_13_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 5 56 mup_ok_13_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 5 61 mup_ok_13_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 5 66 mup_ok_13_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 5 71 mup_ok_13_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 13 4 76 mup_ok_13_8 b (by omega) (by omega)

end ErdosC97a
