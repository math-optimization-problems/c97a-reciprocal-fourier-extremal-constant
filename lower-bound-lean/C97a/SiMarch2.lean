module

public import C97a.SiMarchCore
import C97a.SiMarch8


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_2 : checkAnchors 2 = true := by decide +kernel
lemma jbdy_ok_2 : checkJumpBdy 2 = true := by decide +kernel

private lemma plus_ok_2_0 : checkPlusRange 2 5 0 = true := by decide +kernel
private lemma plus_ok_2_1 : checkPlusRange 2 5 5 = true := by decide +kernel
private lemma plus_ok_2_2 : checkPlusRange 2 5 10 = true := by decide +kernel
private lemma plus_ok_2_3 : checkPlusRange 2 5 15 = true := by decide +kernel
private lemma plus_ok_2_4 : checkPlusRange 2 5 20 = true := by decide +kernel
private lemma plus_ok_2_5 : checkPlusRange 2 5 25 = true := by decide +kernel
private lemma plus_ok_2_6 : checkPlusRange 2 5 30 = true := by decide +kernel
private lemma plus_ok_2_7 : checkPlusRange 2 5 35 = true := by decide +kernel
private lemma plus_ok_2_8 : checkPlusRange 2 5 40 = true := by decide +kernel
private lemma plus_ok_2_9 : checkPlusRange 2 5 45 = true := by decide +kernel
private lemma plus_ok_2_10 : checkPlusRange 2 5 50 = true := by decide +kernel
private lemma plus_ok_2_11 : checkPlusRange 2 5 55 = true := by decide +kernel
private lemma plus_ok_2_12 : checkPlusRange 2 5 60 = true := by decide +kernel
private lemma plus_ok_2_13 : checkPlusRange 2 5 65 = true := by decide +kernel
private lemma plus_ok_2_14 : checkPlusRange 2 5 70 = true := by decide +kernel
private lemma plus_ok_2_15 : checkPlusRange 2 5 75 = true := by decide +kernel

private lemma mdown_ok_2_0 : checkMinusDownRange 2 5 0 = true := by decide +kernel
private lemma mdown_ok_2_1 : checkMinusDownRange 2 5 5 = true := by decide +kernel
private lemma mdown_ok_2_2 : checkMinusDownRange 2 2 10 = true := by decide +kernel

private lemma mup_ok_2_0 : checkMinusUpRange 2 5 13 = true := by decide +kernel
private lemma mup_ok_2_1 : checkMinusUpRange 2 5 18 = true := by decide +kernel
private lemma mup_ok_2_2 : checkMinusUpRange 2 5 23 = true := by decide +kernel
private lemma mup_ok_2_3 : checkMinusUpRange 2 5 28 = true := by decide +kernel
private lemma mup_ok_2_4 : checkMinusUpRange 2 5 33 = true := by decide +kernel
private lemma mup_ok_2_5 : checkMinusUpRange 2 5 38 = true := by decide +kernel
private lemma mup_ok_2_6 : checkMinusUpRange 2 5 43 = true := by decide +kernel
private lemma mup_ok_2_7 : checkMinusUpRange 2 5 48 = true := by decide +kernel
private lemma mup_ok_2_8 : checkMinusUpRange 2 5 53 = true := by decide +kernel
private lemma mup_ok_2_9 : checkMinusUpRange 2 5 58 = true := by decide +kernel
private lemma mup_ok_2_10 : checkMinusUpRange 2 5 63 = true := by decide +kernel
private lemma mup_ok_2_11 : checkMinusUpRange 2 5 68 = true := by decide +kernel
private lemma mup_ok_2_12 : checkMinusUpRange 2 5 73 = true := by decide +kernel
private lemma mup_ok_2_13 : checkMinusUpRange 2 2 78 = true := by decide +kernel

lemma checkPlusBlock_k2 (b : ℕ) (hb : b < 80) : checkPlusBlock 2 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 2 5 0 plus_ok_2_0 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 5 plus_ok_2_1 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 10 plus_ok_2_2 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 15 plus_ok_2_3 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 20 plus_ok_2_4 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 25 plus_ok_2_5 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 30 plus_ok_2_6 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 35 plus_ok_2_7 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 40 plus_ok_2_8 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 45 plus_ok_2_9 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 50 plus_ok_2_10 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 55 plus_ok_2_11 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 60 plus_ok_2_12 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 65 plus_ok_2_13 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 70 plus_ok_2_14 b (by omega) (by omega)
  · exact checkPlusRange_step 2 5 75 plus_ok_2_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k2 (b : ℕ) (hb : b < jumpMkArr.getD 2 0 / 4) :
    checkMinusDownBlock 2 b = true := by
  have hbk : jumpMkArr.getD 2 0 / 4 = 12 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 3 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 2 5 0 mdown_ok_2_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 2 5 5 mdown_ok_2_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 2 2 10 mdown_ok_2_2 b (by omega) (by omega)

lemma checkMinusUpBlock_k2 (b : ℕ)
    (hb1 : jumpMkArr.getD 2 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 2 b = true := by
  have hbk : jumpMkArr.getD 2 0 / 4 = 12 := by decide
  rw [hbk] at hb1
  have hq : (b - 13) / 5 < 14 := by omega
  interval_cases hq_eq : (b - 13) / 5
  · exact checkMinusUpRange_step 2 5 13 mup_ok_2_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 18 mup_ok_2_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 23 mup_ok_2_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 28 mup_ok_2_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 33 mup_ok_2_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 38 mup_ok_2_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 43 mup_ok_2_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 48 mup_ok_2_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 53 mup_ok_2_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 58 mup_ok_2_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 63 mup_ok_2_10 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 68 mup_ok_2_11 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 5 73 mup_ok_2_12 b (by omega) (by omega)
  · exact checkMinusUpRange_step 2 2 78 mup_ok_2_13 b (by omega) (by omega)

end ErdosC97a
