module

public import C97a.SiMarchCore
import C97a.SiMarch10


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_5 : checkAnchors 5 = true := by decide +kernel
lemma jbdy_ok_5 : checkJumpBdy 5 = true := by decide +kernel

private lemma plus_ok_5_0 : checkPlusRange 5 5 0 = true := by decide +kernel
private lemma plus_ok_5_1 : checkPlusRange 5 5 5 = true := by decide +kernel
private lemma plus_ok_5_2 : checkPlusRange 5 5 10 = true := by decide +kernel
private lemma plus_ok_5_3 : checkPlusRange 5 5 15 = true := by decide +kernel
private lemma plus_ok_5_4 : checkPlusRange 5 5 20 = true := by decide +kernel
private lemma plus_ok_5_5 : checkPlusRange 5 5 25 = true := by decide +kernel
private lemma plus_ok_5_6 : checkPlusRange 5 5 30 = true := by decide +kernel
private lemma plus_ok_5_7 : checkPlusRange 5 5 35 = true := by decide +kernel
private lemma plus_ok_5_8 : checkPlusRange 5 5 40 = true := by decide +kernel
private lemma plus_ok_5_9 : checkPlusRange 5 5 45 = true := by decide +kernel
private lemma plus_ok_5_10 : checkPlusRange 5 5 50 = true := by decide +kernel
private lemma plus_ok_5_11 : checkPlusRange 5 5 55 = true := by decide +kernel
private lemma plus_ok_5_12 : checkPlusRange 5 5 60 = true := by decide +kernel
private lemma plus_ok_5_13 : checkPlusRange 5 5 65 = true := by decide +kernel
private lemma plus_ok_5_14 : checkPlusRange 5 5 70 = true := by decide +kernel
private lemma plus_ok_5_15 : checkPlusRange 5 5 75 = true := by decide +kernel

private lemma mdown_ok_5_0 : checkMinusDownRange 5 5 0 = true := by decide +kernel
private lemma mdown_ok_5_1 : checkMinusDownRange 5 5 5 = true := by decide +kernel
private lemma mdown_ok_5_2 : checkMinusDownRange 5 5 10 = true := by decide +kernel
private lemma mdown_ok_5_3 : checkMinusDownRange 5 5 15 = true := by decide +kernel
private lemma mdown_ok_5_4 : checkMinusDownRange 5 2 20 = true := by decide +kernel

private lemma mup_ok_5_0 : checkMinusUpRange 5 5 23 = true := by decide +kernel
private lemma mup_ok_5_1 : checkMinusUpRange 5 5 28 = true := by decide +kernel
private lemma mup_ok_5_2 : checkMinusUpRange 5 5 33 = true := by decide +kernel
private lemma mup_ok_5_3 : checkMinusUpRange 5 5 38 = true := by decide +kernel
private lemma mup_ok_5_4 : checkMinusUpRange 5 5 43 = true := by decide +kernel
private lemma mup_ok_5_5 : checkMinusUpRange 5 5 48 = true := by decide +kernel
private lemma mup_ok_5_6 : checkMinusUpRange 5 5 53 = true := by decide +kernel
private lemma mup_ok_5_7 : checkMinusUpRange 5 5 58 = true := by decide +kernel
private lemma mup_ok_5_8 : checkMinusUpRange 5 5 63 = true := by decide +kernel
private lemma mup_ok_5_9 : checkMinusUpRange 5 5 68 = true := by decide +kernel
private lemma mup_ok_5_10 : checkMinusUpRange 5 5 73 = true := by decide +kernel
private lemma mup_ok_5_11 : checkMinusUpRange 5 2 78 = true := by decide +kernel

lemma checkPlusBlock_k5 (b : ℕ) (hb : b < 80) : checkPlusBlock 5 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 5 5 0 plus_ok_5_0 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 5 plus_ok_5_1 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 10 plus_ok_5_2 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 15 plus_ok_5_3 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 20 plus_ok_5_4 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 25 plus_ok_5_5 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 30 plus_ok_5_6 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 35 plus_ok_5_7 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 40 plus_ok_5_8 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 45 plus_ok_5_9 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 50 plus_ok_5_10 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 55 plus_ok_5_11 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 60 plus_ok_5_12 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 65 plus_ok_5_13 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 70 plus_ok_5_14 b (by omega) (by omega)
  · exact checkPlusRange_step 5 5 75 plus_ok_5_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k5 (b : ℕ) (hb : b < jumpMkArr.getD 5 0 / 4) :
    checkMinusDownBlock 5 b = true := by
  have hbk : jumpMkArr.getD 5 0 / 4 = 22 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 5 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 5 5 0 mdown_ok_5_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 5 5 5 mdown_ok_5_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 5 5 10 mdown_ok_5_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 5 5 15 mdown_ok_5_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 5 2 20 mdown_ok_5_4 b (by omega) (by omega)

lemma checkMinusUpBlock_k5 (b : ℕ)
    (hb1 : jumpMkArr.getD 5 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 5 b = true := by
  have hbk : jumpMkArr.getD 5 0 / 4 = 22 := by decide
  rw [hbk] at hb1
  have hq : (b - 23) / 5 < 12 := by omega
  interval_cases hq_eq : (b - 23) / 5
  · exact checkMinusUpRange_step 5 5 23 mup_ok_5_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 28 mup_ok_5_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 33 mup_ok_5_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 38 mup_ok_5_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 43 mup_ok_5_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 48 mup_ok_5_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 53 mup_ok_5_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 58 mup_ok_5_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 63 mup_ok_5_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 68 mup_ok_5_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 5 73 mup_ok_5_10 b (by omega) (by omega)
  · exact checkMinusUpRange_step 5 2 78 mup_ok_5_11 b (by omega) (by omega)

end ErdosC97a
