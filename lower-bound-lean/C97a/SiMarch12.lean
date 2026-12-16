module

public import C97a.SiMarchCore
import C97a.SiMarch3


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_12 : checkAnchors 12 = true := by decide +kernel
lemma jbdy_ok_12 : checkJumpBdy 12 = true := by decide +kernel

private lemma plus_ok_12_0 : checkPlusRange 12 5 0 = true := by decide +kernel
private lemma plus_ok_12_1 : checkPlusRange 12 5 5 = true := by decide +kernel
private lemma plus_ok_12_2 : checkPlusRange 12 5 10 = true := by decide +kernel
private lemma plus_ok_12_3 : checkPlusRange 12 5 15 = true := by decide +kernel
private lemma plus_ok_12_4 : checkPlusRange 12 5 20 = true := by decide +kernel
private lemma plus_ok_12_5 : checkPlusRange 12 5 25 = true := by decide +kernel
private lemma plus_ok_12_6 : checkPlusRange 12 5 30 = true := by decide +kernel
private lemma plus_ok_12_7 : checkPlusRange 12 5 35 = true := by decide +kernel
private lemma plus_ok_12_8 : checkPlusRange 12 5 40 = true := by decide +kernel
private lemma plus_ok_12_9 : checkPlusRange 12 5 45 = true := by decide +kernel
private lemma plus_ok_12_10 : checkPlusRange 12 5 50 = true := by decide +kernel
private lemma plus_ok_12_11 : checkPlusRange 12 5 55 = true := by decide +kernel
private lemma plus_ok_12_12 : checkPlusRange 12 5 60 = true := by decide +kernel
private lemma plus_ok_12_13 : checkPlusRange 12 5 65 = true := by decide +kernel
private lemma plus_ok_12_14 : checkPlusRange 12 5 70 = true := by decide +kernel
private lemma plus_ok_12_15 : checkPlusRange 12 5 75 = true := by decide +kernel

private lemma mdown_ok_12_0 : checkMinusDownRange 12 5 0 = true := by decide +kernel
private lemma mdown_ok_12_1 : checkMinusDownRange 12 5 5 = true := by decide +kernel
private lemma mdown_ok_12_2 : checkMinusDownRange 12 5 10 = true := by decide +kernel
private lemma mdown_ok_12_3 : checkMinusDownRange 12 5 15 = true := by decide +kernel
private lemma mdown_ok_12_4 : checkMinusDownRange 12 5 20 = true := by decide +kernel
private lemma mdown_ok_12_5 : checkMinusDownRange 12 5 25 = true := by decide +kernel
private lemma mdown_ok_12_6 : checkMinusDownRange 12 4 30 = true := by decide +kernel

private lemma mup_ok_12_0 : checkMinusUpRange 12 5 35 = true := by decide +kernel
private lemma mup_ok_12_1 : checkMinusUpRange 12 5 40 = true := by decide +kernel
private lemma mup_ok_12_2 : checkMinusUpRange 12 5 45 = true := by decide +kernel
private lemma mup_ok_12_3 : checkMinusUpRange 12 5 50 = true := by decide +kernel
private lemma mup_ok_12_4 : checkMinusUpRange 12 5 55 = true := by decide +kernel
private lemma mup_ok_12_5 : checkMinusUpRange 12 5 60 = true := by decide +kernel
private lemma mup_ok_12_6 : checkMinusUpRange 12 5 65 = true := by decide +kernel
private lemma mup_ok_12_7 : checkMinusUpRange 12 5 70 = true := by decide +kernel
private lemma mup_ok_12_8 : checkMinusUpRange 12 5 75 = true := by decide +kernel

lemma checkPlusBlock_k12 (b : ℕ) (hb : b < 80) : checkPlusBlock 12 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 12 5 0 plus_ok_12_0 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 5 plus_ok_12_1 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 10 plus_ok_12_2 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 15 plus_ok_12_3 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 20 plus_ok_12_4 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 25 plus_ok_12_5 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 30 plus_ok_12_6 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 35 plus_ok_12_7 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 40 plus_ok_12_8 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 45 plus_ok_12_9 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 50 plus_ok_12_10 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 55 plus_ok_12_11 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 60 plus_ok_12_12 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 65 plus_ok_12_13 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 70 plus_ok_12_14 b (by omega) (by omega)
  · exact checkPlusRange_step 12 5 75 plus_ok_12_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k12 (b : ℕ) (hb : b < jumpMkArr.getD 12 0 / 4) :
    checkMinusDownBlock 12 b = true := by
  have hbk : jumpMkArr.getD 12 0 / 4 = 34 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 7 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 12 5 0 mdown_ok_12_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 12 5 5 mdown_ok_12_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 12 5 10 mdown_ok_12_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 12 5 15 mdown_ok_12_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 12 5 20 mdown_ok_12_4 b (by omega) (by omega)
  · exact checkMinusDownRange_step 12 5 25 mdown_ok_12_5 b (by omega) (by omega)
  · exact checkMinusDownRange_step 12 4 30 mdown_ok_12_6 b (by omega) (by omega)

lemma checkMinusUpBlock_k12 (b : ℕ)
    (hb1 : jumpMkArr.getD 12 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 12 b = true := by
  have hbk : jumpMkArr.getD 12 0 / 4 = 34 := by decide
  rw [hbk] at hb1
  have hq : (b - 35) / 5 < 9 := by omega
  interval_cases hq_eq : (b - 35) / 5
  · exact checkMinusUpRange_step 12 5 35 mup_ok_12_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 40 mup_ok_12_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 45 mup_ok_12_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 50 mup_ok_12_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 55 mup_ok_12_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 60 mup_ok_12_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 65 mup_ok_12_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 70 mup_ok_12_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 12 5 75 mup_ok_12_8 b (by omega) (by omega)

end ErdosC97a
