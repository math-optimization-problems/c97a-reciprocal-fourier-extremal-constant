module

public import C97a.SiMarchCore
import C97a.SiMarch12


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_9 : checkAnchors 9 = true := by decide +kernel
lemma jbdy_ok_9 : checkJumpBdy 9 = true := by decide +kernel

private lemma plus_ok_9_0 : checkPlusRange 9 5 0 = true := by decide +kernel
private lemma plus_ok_9_1 : checkPlusRange 9 5 5 = true := by decide +kernel
private lemma plus_ok_9_2 : checkPlusRange 9 5 10 = true := by decide +kernel
private lemma plus_ok_9_3 : checkPlusRange 9 5 15 = true := by decide +kernel
private lemma plus_ok_9_4 : checkPlusRange 9 5 20 = true := by decide +kernel
private lemma plus_ok_9_5 : checkPlusRange 9 5 25 = true := by decide +kernel
private lemma plus_ok_9_6 : checkPlusRange 9 5 30 = true := by decide +kernel
private lemma plus_ok_9_7 : checkPlusRange 9 5 35 = true := by decide +kernel
private lemma plus_ok_9_8 : checkPlusRange 9 5 40 = true := by decide +kernel
private lemma plus_ok_9_9 : checkPlusRange 9 5 45 = true := by decide +kernel
private lemma plus_ok_9_10 : checkPlusRange 9 5 50 = true := by decide +kernel
private lemma plus_ok_9_11 : checkPlusRange 9 5 55 = true := by decide +kernel
private lemma plus_ok_9_12 : checkPlusRange 9 5 60 = true := by decide +kernel
private lemma plus_ok_9_13 : checkPlusRange 9 5 65 = true := by decide +kernel
private lemma plus_ok_9_14 : checkPlusRange 9 5 70 = true := by decide +kernel
private lemma plus_ok_9_15 : checkPlusRange 9 5 75 = true := by decide +kernel

private lemma mdown_ok_9_0 : checkMinusDownRange 9 5 0 = true := by decide +kernel
private lemma mdown_ok_9_1 : checkMinusDownRange 9 5 5 = true := by decide +kernel
private lemma mdown_ok_9_2 : checkMinusDownRange 9 5 10 = true := by decide +kernel
private lemma mdown_ok_9_3 : checkMinusDownRange 9 5 15 = true := by decide +kernel
private lemma mdown_ok_9_4 : checkMinusDownRange 9 5 20 = true := by decide +kernel
private lemma mdown_ok_9_5 : checkMinusDownRange 9 4 25 = true := by decide +kernel

private lemma mup_ok_9_0 : checkMinusUpRange 9 5 30 = true := by decide +kernel
private lemma mup_ok_9_1 : checkMinusUpRange 9 5 35 = true := by decide +kernel
private lemma mup_ok_9_2 : checkMinusUpRange 9 5 40 = true := by decide +kernel
private lemma mup_ok_9_3 : checkMinusUpRange 9 5 45 = true := by decide +kernel
private lemma mup_ok_9_4 : checkMinusUpRange 9 5 50 = true := by decide +kernel
private lemma mup_ok_9_5 : checkMinusUpRange 9 5 55 = true := by decide +kernel
private lemma mup_ok_9_6 : checkMinusUpRange 9 5 60 = true := by decide +kernel
private lemma mup_ok_9_7 : checkMinusUpRange 9 5 65 = true := by decide +kernel
private lemma mup_ok_9_8 : checkMinusUpRange 9 5 70 = true := by decide +kernel
private lemma mup_ok_9_9 : checkMinusUpRange 9 5 75 = true := by decide +kernel

lemma checkPlusBlock_k9 (b : ℕ) (hb : b < 80) : checkPlusBlock 9 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 9 5 0 plus_ok_9_0 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 5 plus_ok_9_1 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 10 plus_ok_9_2 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 15 plus_ok_9_3 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 20 plus_ok_9_4 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 25 plus_ok_9_5 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 30 plus_ok_9_6 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 35 plus_ok_9_7 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 40 plus_ok_9_8 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 45 plus_ok_9_9 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 50 plus_ok_9_10 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 55 plus_ok_9_11 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 60 plus_ok_9_12 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 65 plus_ok_9_13 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 70 plus_ok_9_14 b (by omega) (by omega)
  · exact checkPlusRange_step 9 5 75 plus_ok_9_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k9 (b : ℕ) (hb : b < jumpMkArr.getD 9 0 / 4) :
    checkMinusDownBlock 9 b = true := by
  have hbk : jumpMkArr.getD 9 0 / 4 = 29 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 6 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 9 5 0 mdown_ok_9_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 9 5 5 mdown_ok_9_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 9 5 10 mdown_ok_9_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 9 5 15 mdown_ok_9_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 9 5 20 mdown_ok_9_4 b (by omega) (by omega)
  · exact checkMinusDownRange_step 9 4 25 mdown_ok_9_5 b (by omega) (by omega)

lemma checkMinusUpBlock_k9 (b : ℕ)
    (hb1 : jumpMkArr.getD 9 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 9 b = true := by
  have hbk : jumpMkArr.getD 9 0 / 4 = 29 := by decide
  rw [hbk] at hb1
  have hq : (b - 30) / 5 < 10 := by omega
  interval_cases hq_eq : (b - 30) / 5
  · exact checkMinusUpRange_step 9 5 30 mup_ok_9_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 35 mup_ok_9_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 40 mup_ok_9_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 45 mup_ok_9_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 50 mup_ok_9_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 55 mup_ok_9_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 60 mup_ok_9_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 65 mup_ok_9_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 70 mup_ok_9_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 9 5 75 mup_ok_9_9 b (by omega) (by omega)

end ErdosC97a
