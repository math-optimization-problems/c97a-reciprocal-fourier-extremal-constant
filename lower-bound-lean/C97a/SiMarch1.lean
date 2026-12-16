module

public import C97a.SiMarchCore
import C97a.SiMarch6


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_1 : checkAnchors 1 = true := by decide +kernel
lemma jbdy_ok_1 : checkJumpBdy 1 = true := by decide +kernel

private lemma plus_ok_1_0 : checkPlusRange 1 5 0 = true := by decide +kernel
private lemma plus_ok_1_1 : checkPlusRange 1 5 5 = true := by decide +kernel
private lemma plus_ok_1_2 : checkPlusRange 1 5 10 = true := by decide +kernel
private lemma plus_ok_1_3 : checkPlusRange 1 5 15 = true := by decide +kernel
private lemma plus_ok_1_4 : checkPlusRange 1 5 20 = true := by decide +kernel
private lemma plus_ok_1_5 : checkPlusRange 1 5 25 = true := by decide +kernel
private lemma plus_ok_1_6 : checkPlusRange 1 5 30 = true := by decide +kernel
private lemma plus_ok_1_7 : checkPlusRange 1 5 35 = true := by decide +kernel
private lemma plus_ok_1_8 : checkPlusRange 1 5 40 = true := by decide +kernel
private lemma plus_ok_1_9 : checkPlusRange 1 5 45 = true := by decide +kernel
private lemma plus_ok_1_10 : checkPlusRange 1 5 50 = true := by decide +kernel
private lemma plus_ok_1_11 : checkPlusRange 1 5 55 = true := by decide +kernel
private lemma plus_ok_1_12 : checkPlusRange 1 5 60 = true := by decide +kernel
private lemma plus_ok_1_13 : checkPlusRange 1 5 65 = true := by decide +kernel
private lemma plus_ok_1_14 : checkPlusRange 1 5 70 = true := by decide +kernel
private lemma plus_ok_1_15 : checkPlusRange 1 5 75 = true := by decide +kernel

private lemma mdown_ok_1_0 : checkMinusDownRange 1 5 0 = true := by decide +kernel
private lemma mdown_ok_1_1 : checkMinusDownRange 1 4 5 = true := by decide +kernel

private lemma mup_ok_1_0 : checkMinusUpRange 1 5 10 = true := by decide +kernel
private lemma mup_ok_1_1 : checkMinusUpRange 1 5 15 = true := by decide +kernel
private lemma mup_ok_1_2 : checkMinusUpRange 1 5 20 = true := by decide +kernel
private lemma mup_ok_1_3 : checkMinusUpRange 1 5 25 = true := by decide +kernel
private lemma mup_ok_1_4 : checkMinusUpRange 1 5 30 = true := by decide +kernel
private lemma mup_ok_1_5 : checkMinusUpRange 1 5 35 = true := by decide +kernel
private lemma mup_ok_1_6 : checkMinusUpRange 1 5 40 = true := by decide +kernel
private lemma mup_ok_1_7 : checkMinusUpRange 1 5 45 = true := by decide +kernel
private lemma mup_ok_1_8 : checkMinusUpRange 1 5 50 = true := by decide +kernel
private lemma mup_ok_1_9 : checkMinusUpRange 1 5 55 = true := by decide +kernel
private lemma mup_ok_1_10 : checkMinusUpRange 1 5 60 = true := by decide +kernel
private lemma mup_ok_1_11 : checkMinusUpRange 1 5 65 = true := by decide +kernel
private lemma mup_ok_1_12 : checkMinusUpRange 1 5 70 = true := by decide +kernel
private lemma mup_ok_1_13 : checkMinusUpRange 1 5 75 = true := by decide +kernel

lemma checkPlusBlock_k1 (b : ℕ) (hb : b < 80) : checkPlusBlock 1 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 1 5 0 plus_ok_1_0 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 5 plus_ok_1_1 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 10 plus_ok_1_2 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 15 plus_ok_1_3 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 20 plus_ok_1_4 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 25 plus_ok_1_5 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 30 plus_ok_1_6 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 35 plus_ok_1_7 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 40 plus_ok_1_8 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 45 plus_ok_1_9 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 50 plus_ok_1_10 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 55 plus_ok_1_11 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 60 plus_ok_1_12 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 65 plus_ok_1_13 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 70 plus_ok_1_14 b (by omega) (by omega)
  · exact checkPlusRange_step 1 5 75 plus_ok_1_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k1 (b : ℕ) (hb : b < jumpMkArr.getD 1 0 / 4) :
    checkMinusDownBlock 1 b = true := by
  have hbk : jumpMkArr.getD 1 0 / 4 = 9 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 2 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 1 5 0 mdown_ok_1_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 1 4 5 mdown_ok_1_1 b (by omega) (by omega)

lemma checkMinusUpBlock_k1 (b : ℕ)
    (hb1 : jumpMkArr.getD 1 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 1 b = true := by
  have hbk : jumpMkArr.getD 1 0 / 4 = 9 := by decide
  rw [hbk] at hb1
  have hq : (b - 10) / 5 < 14 := by omega
  interval_cases hq_eq : (b - 10) / 5
  · exact checkMinusUpRange_step 1 5 10 mup_ok_1_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 15 mup_ok_1_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 20 mup_ok_1_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 25 mup_ok_1_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 30 mup_ok_1_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 35 mup_ok_1_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 40 mup_ok_1_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 45 mup_ok_1_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 50 mup_ok_1_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 55 mup_ok_1_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 60 mup_ok_1_10 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 65 mup_ok_1_11 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 70 mup_ok_1_12 b (by omega) (by omega)
  · exact checkMinusUpRange_step 1 5 75 mup_ok_1_13 b (by omega) (by omega)

end ErdosC97a
