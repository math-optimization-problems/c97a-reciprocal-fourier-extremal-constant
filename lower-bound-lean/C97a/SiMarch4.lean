module

public import C97a.SiMarchCore
import C97a.SiMarch13


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_4 : checkAnchors 4 = true := by decide +kernel
lemma jbdy_ok_4 : checkJumpBdy 4 = true := by decide +kernel

private lemma plus_ok_4_0 : checkPlusRange 4 5 0 = true := by decide +kernel
private lemma plus_ok_4_1 : checkPlusRange 4 5 5 = true := by decide +kernel
private lemma plus_ok_4_2 : checkPlusRange 4 5 10 = true := by decide +kernel
private lemma plus_ok_4_3 : checkPlusRange 4 5 15 = true := by decide +kernel
private lemma plus_ok_4_4 : checkPlusRange 4 5 20 = true := by decide +kernel
private lemma plus_ok_4_5 : checkPlusRange 4 5 25 = true := by decide +kernel
private lemma plus_ok_4_6 : checkPlusRange 4 5 30 = true := by decide +kernel
private lemma plus_ok_4_7 : checkPlusRange 4 5 35 = true := by decide +kernel
private lemma plus_ok_4_8 : checkPlusRange 4 5 40 = true := by decide +kernel
private lemma plus_ok_4_9 : checkPlusRange 4 5 45 = true := by decide +kernel
private lemma plus_ok_4_10 : checkPlusRange 4 5 50 = true := by decide +kernel
private lemma plus_ok_4_11 : checkPlusRange 4 5 55 = true := by decide +kernel
private lemma plus_ok_4_12 : checkPlusRange 4 5 60 = true := by decide +kernel
private lemma plus_ok_4_13 : checkPlusRange 4 5 65 = true := by decide +kernel
private lemma plus_ok_4_14 : checkPlusRange 4 5 70 = true := by decide +kernel
private lemma plus_ok_4_15 : checkPlusRange 4 5 75 = true := by decide +kernel

private lemma mdown_ok_4_0 : checkMinusDownRange 4 5 0 = true := by decide +kernel
private lemma mdown_ok_4_1 : checkMinusDownRange 4 5 5 = true := by decide +kernel
private lemma mdown_ok_4_2 : checkMinusDownRange 4 5 10 = true := by decide +kernel
private lemma mdown_ok_4_3 : checkMinusDownRange 4 4 15 = true := by decide +kernel

private lemma mup_ok_4_0 : checkMinusUpRange 4 5 20 = true := by decide +kernel
private lemma mup_ok_4_1 : checkMinusUpRange 4 5 25 = true := by decide +kernel
private lemma mup_ok_4_2 : checkMinusUpRange 4 5 30 = true := by decide +kernel
private lemma mup_ok_4_3 : checkMinusUpRange 4 5 35 = true := by decide +kernel
private lemma mup_ok_4_4 : checkMinusUpRange 4 5 40 = true := by decide +kernel
private lemma mup_ok_4_5 : checkMinusUpRange 4 5 45 = true := by decide +kernel
private lemma mup_ok_4_6 : checkMinusUpRange 4 5 50 = true := by decide +kernel
private lemma mup_ok_4_7 : checkMinusUpRange 4 5 55 = true := by decide +kernel
private lemma mup_ok_4_8 : checkMinusUpRange 4 5 60 = true := by decide +kernel
private lemma mup_ok_4_9 : checkMinusUpRange 4 5 65 = true := by decide +kernel
private lemma mup_ok_4_10 : checkMinusUpRange 4 5 70 = true := by decide +kernel
private lemma mup_ok_4_11 : checkMinusUpRange 4 5 75 = true := by decide +kernel

lemma checkPlusBlock_k4 (b : ℕ) (hb : b < 80) : checkPlusBlock 4 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 4 5 0 plus_ok_4_0 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 5 plus_ok_4_1 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 10 plus_ok_4_2 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 15 plus_ok_4_3 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 20 plus_ok_4_4 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 25 plus_ok_4_5 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 30 plus_ok_4_6 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 35 plus_ok_4_7 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 40 plus_ok_4_8 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 45 plus_ok_4_9 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 50 plus_ok_4_10 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 55 plus_ok_4_11 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 60 plus_ok_4_12 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 65 plus_ok_4_13 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 70 plus_ok_4_14 b (by omega) (by omega)
  · exact checkPlusRange_step 4 5 75 plus_ok_4_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k4 (b : ℕ) (hb : b < jumpMkArr.getD 4 0 / 4) :
    checkMinusDownBlock 4 b = true := by
  have hbk : jumpMkArr.getD 4 0 / 4 = 19 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 4 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 4 5 0 mdown_ok_4_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 4 5 5 mdown_ok_4_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 4 5 10 mdown_ok_4_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 4 4 15 mdown_ok_4_3 b (by omega) (by omega)

lemma checkMinusUpBlock_k4 (b : ℕ)
    (hb1 : jumpMkArr.getD 4 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 4 b = true := by
  have hbk : jumpMkArr.getD 4 0 / 4 = 19 := by decide
  rw [hbk] at hb1
  have hq : (b - 20) / 5 < 12 := by omega
  interval_cases hq_eq : (b - 20) / 5
  · exact checkMinusUpRange_step 4 5 20 mup_ok_4_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 25 mup_ok_4_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 30 mup_ok_4_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 35 mup_ok_4_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 40 mup_ok_4_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 45 mup_ok_4_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 50 mup_ok_4_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 55 mup_ok_4_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 60 mup_ok_4_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 65 mup_ok_4_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 70 mup_ok_4_10 b (by omega) (by omega)
  · exact checkMinusUpRange_step 4 5 75 mup_ok_4_11 b (by omega) (by omega)

end ErdosC97a
