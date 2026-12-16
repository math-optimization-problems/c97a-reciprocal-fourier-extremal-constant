module

public import C97a.SiMarchCore
import C97a.SiMarch9


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_6 : checkAnchors 6 = true := by decide +kernel
lemma jbdy_ok_6 : checkJumpBdy 6 = true := by decide +kernel

private lemma plus_ok_6_0 : checkPlusRange 6 5 0 = true := by decide +kernel
private lemma plus_ok_6_1 : checkPlusRange 6 5 5 = true := by decide +kernel
private lemma plus_ok_6_2 : checkPlusRange 6 5 10 = true := by decide +kernel
private lemma plus_ok_6_3 : checkPlusRange 6 5 15 = true := by decide +kernel
private lemma plus_ok_6_4 : checkPlusRange 6 5 20 = true := by decide +kernel
private lemma plus_ok_6_5 : checkPlusRange 6 5 25 = true := by decide +kernel
private lemma plus_ok_6_6 : checkPlusRange 6 5 30 = true := by decide +kernel
private lemma plus_ok_6_7 : checkPlusRange 6 5 35 = true := by decide +kernel
private lemma plus_ok_6_8 : checkPlusRange 6 5 40 = true := by decide +kernel
private lemma plus_ok_6_9 : checkPlusRange 6 5 45 = true := by decide +kernel
private lemma plus_ok_6_10 : checkPlusRange 6 5 50 = true := by decide +kernel
private lemma plus_ok_6_11 : checkPlusRange 6 5 55 = true := by decide +kernel
private lemma plus_ok_6_12 : checkPlusRange 6 5 60 = true := by decide +kernel
private lemma plus_ok_6_13 : checkPlusRange 6 5 65 = true := by decide +kernel
private lemma plus_ok_6_14 : checkPlusRange 6 5 70 = true := by decide +kernel
private lemma plus_ok_6_15 : checkPlusRange 6 5 75 = true := by decide +kernel

private lemma mdown_ok_6_0 : checkMinusDownRange 6 5 0 = true := by decide +kernel
private lemma mdown_ok_6_1 : checkMinusDownRange 6 5 5 = true := by decide +kernel
private lemma mdown_ok_6_2 : checkMinusDownRange 6 5 10 = true := by decide +kernel
private lemma mdown_ok_6_3 : checkMinusDownRange 6 5 15 = true := by decide +kernel
private lemma mdown_ok_6_4 : checkMinusDownRange 6 4 20 = true := by decide +kernel

private lemma mup_ok_6_0 : checkMinusUpRange 6 5 25 = true := by decide +kernel
private lemma mup_ok_6_1 : checkMinusUpRange 6 5 30 = true := by decide +kernel
private lemma mup_ok_6_2 : checkMinusUpRange 6 5 35 = true := by decide +kernel
private lemma mup_ok_6_3 : checkMinusUpRange 6 5 40 = true := by decide +kernel
private lemma mup_ok_6_4 : checkMinusUpRange 6 5 45 = true := by decide +kernel
private lemma mup_ok_6_5 : checkMinusUpRange 6 5 50 = true := by decide +kernel
private lemma mup_ok_6_6 : checkMinusUpRange 6 5 55 = true := by decide +kernel
private lemma mup_ok_6_7 : checkMinusUpRange 6 5 60 = true := by decide +kernel
private lemma mup_ok_6_8 : checkMinusUpRange 6 5 65 = true := by decide +kernel
private lemma mup_ok_6_9 : checkMinusUpRange 6 5 70 = true := by decide +kernel
private lemma mup_ok_6_10 : checkMinusUpRange 6 5 75 = true := by decide +kernel

lemma checkPlusBlock_k6 (b : ℕ) (hb : b < 80) : checkPlusBlock 6 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 6 5 0 plus_ok_6_0 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 5 plus_ok_6_1 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 10 plus_ok_6_2 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 15 plus_ok_6_3 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 20 plus_ok_6_4 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 25 plus_ok_6_5 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 30 plus_ok_6_6 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 35 plus_ok_6_7 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 40 plus_ok_6_8 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 45 plus_ok_6_9 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 50 plus_ok_6_10 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 55 plus_ok_6_11 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 60 plus_ok_6_12 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 65 plus_ok_6_13 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 70 plus_ok_6_14 b (by omega) (by omega)
  · exact checkPlusRange_step 6 5 75 plus_ok_6_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k6 (b : ℕ) (hb : b < jumpMkArr.getD 6 0 / 4) :
    checkMinusDownBlock 6 b = true := by
  have hbk : jumpMkArr.getD 6 0 / 4 = 24 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 5 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 6 5 0 mdown_ok_6_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 6 5 5 mdown_ok_6_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 6 5 10 mdown_ok_6_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 6 5 15 mdown_ok_6_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 6 4 20 mdown_ok_6_4 b (by omega) (by omega)

lemma checkMinusUpBlock_k6 (b : ℕ)
    (hb1 : jumpMkArr.getD 6 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 6 b = true := by
  have hbk : jumpMkArr.getD 6 0 / 4 = 24 := by decide
  rw [hbk] at hb1
  have hq : (b - 25) / 5 < 11 := by omega
  interval_cases hq_eq : (b - 25) / 5
  · exact checkMinusUpRange_step 6 5 25 mup_ok_6_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 30 mup_ok_6_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 35 mup_ok_6_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 40 mup_ok_6_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 45 mup_ok_6_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 50 mup_ok_6_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 55 mup_ok_6_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 60 mup_ok_6_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 65 mup_ok_6_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 70 mup_ok_6_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 6 5 75 mup_ok_6_10 b (by omega) (by omega)

end ErdosC97a
