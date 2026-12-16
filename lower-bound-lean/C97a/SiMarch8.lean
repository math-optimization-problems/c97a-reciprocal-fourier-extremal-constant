module

public import C97a.SiMarchCore
import C97a.SiMarch11


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_8 : checkAnchors 8 = true := by decide +kernel
lemma jbdy_ok_8 : checkJumpBdy 8 = true := by decide +kernel

private lemma plus_ok_8_0 : checkPlusRange 8 5 0 = true := by decide +kernel
private lemma plus_ok_8_1 : checkPlusRange 8 5 5 = true := by decide +kernel
private lemma plus_ok_8_2 : checkPlusRange 8 5 10 = true := by decide +kernel
private lemma plus_ok_8_3 : checkPlusRange 8 5 15 = true := by decide +kernel
private lemma plus_ok_8_4 : checkPlusRange 8 5 20 = true := by decide +kernel
private lemma plus_ok_8_5 : checkPlusRange 8 5 25 = true := by decide +kernel
private lemma plus_ok_8_6 : checkPlusRange 8 5 30 = true := by decide +kernel
private lemma plus_ok_8_7 : checkPlusRange 8 5 35 = true := by decide +kernel
private lemma plus_ok_8_8 : checkPlusRange 8 5 40 = true := by decide +kernel
private lemma plus_ok_8_9 : checkPlusRange 8 5 45 = true := by decide +kernel
private lemma plus_ok_8_10 : checkPlusRange 8 5 50 = true := by decide +kernel
private lemma plus_ok_8_11 : checkPlusRange 8 5 55 = true := by decide +kernel
private lemma plus_ok_8_12 : checkPlusRange 8 5 60 = true := by decide +kernel
private lemma plus_ok_8_13 : checkPlusRange 8 5 65 = true := by decide +kernel
private lemma plus_ok_8_14 : checkPlusRange 8 5 70 = true := by decide +kernel
private lemma plus_ok_8_15 : checkPlusRange 8 5 75 = true := by decide +kernel

private lemma mdown_ok_8_0 : checkMinusDownRange 8 5 0 = true := by decide +kernel
private lemma mdown_ok_8_1 : checkMinusDownRange 8 5 5 = true := by decide +kernel
private lemma mdown_ok_8_2 : checkMinusDownRange 8 5 10 = true := by decide +kernel
private lemma mdown_ok_8_3 : checkMinusDownRange 8 5 15 = true := by decide +kernel
private lemma mdown_ok_8_4 : checkMinusDownRange 8 5 20 = true := by decide +kernel
private lemma mdown_ok_8_5 : checkMinusDownRange 8 2 25 = true := by decide +kernel

private lemma mup_ok_8_0 : checkMinusUpRange 8 5 28 = true := by decide +kernel
private lemma mup_ok_8_1 : checkMinusUpRange 8 5 33 = true := by decide +kernel
private lemma mup_ok_8_2 : checkMinusUpRange 8 5 38 = true := by decide +kernel
private lemma mup_ok_8_3 : checkMinusUpRange 8 5 43 = true := by decide +kernel
private lemma mup_ok_8_4 : checkMinusUpRange 8 5 48 = true := by decide +kernel
private lemma mup_ok_8_5 : checkMinusUpRange 8 5 53 = true := by decide +kernel
private lemma mup_ok_8_6 : checkMinusUpRange 8 5 58 = true := by decide +kernel
private lemma mup_ok_8_7 : checkMinusUpRange 8 5 63 = true := by decide +kernel
private lemma mup_ok_8_8 : checkMinusUpRange 8 5 68 = true := by decide +kernel
private lemma mup_ok_8_9 : checkMinusUpRange 8 5 73 = true := by decide +kernel
private lemma mup_ok_8_10 : checkMinusUpRange 8 2 78 = true := by decide +kernel

lemma checkPlusBlock_k8 (b : ℕ) (hb : b < 80) : checkPlusBlock 8 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 8 5 0 plus_ok_8_0 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 5 plus_ok_8_1 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 10 plus_ok_8_2 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 15 plus_ok_8_3 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 20 plus_ok_8_4 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 25 plus_ok_8_5 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 30 plus_ok_8_6 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 35 plus_ok_8_7 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 40 plus_ok_8_8 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 45 plus_ok_8_9 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 50 plus_ok_8_10 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 55 plus_ok_8_11 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 60 plus_ok_8_12 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 65 plus_ok_8_13 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 70 plus_ok_8_14 b (by omega) (by omega)
  · exact checkPlusRange_step 8 5 75 plus_ok_8_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k8 (b : ℕ) (hb : b < jumpMkArr.getD 8 0 / 4) :
    checkMinusDownBlock 8 b = true := by
  have hbk : jumpMkArr.getD 8 0 / 4 = 27 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 6 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 8 5 0 mdown_ok_8_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 8 5 5 mdown_ok_8_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 8 5 10 mdown_ok_8_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 8 5 15 mdown_ok_8_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 8 5 20 mdown_ok_8_4 b (by omega) (by omega)
  · exact checkMinusDownRange_step 8 2 25 mdown_ok_8_5 b (by omega) (by omega)

lemma checkMinusUpBlock_k8 (b : ℕ)
    (hb1 : jumpMkArr.getD 8 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 8 b = true := by
  have hbk : jumpMkArr.getD 8 0 / 4 = 27 := by decide
  rw [hbk] at hb1
  have hq : (b - 28) / 5 < 11 := by omega
  interval_cases hq_eq : (b - 28) / 5
  · exact checkMinusUpRange_step 8 5 28 mup_ok_8_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 33 mup_ok_8_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 38 mup_ok_8_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 43 mup_ok_8_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 48 mup_ok_8_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 53 mup_ok_8_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 58 mup_ok_8_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 63 mup_ok_8_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 68 mup_ok_8_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 5 73 mup_ok_8_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 8 2 78 mup_ok_8_10 b (by omega) (by omega)

end ErdosC97a
