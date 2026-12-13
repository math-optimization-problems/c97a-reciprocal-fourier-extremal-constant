module

public import C97a.SiMarchCore


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_10 : checkAnchors 10 = true := by decide +kernel
lemma jbdy_ok_10 : checkJumpBdy 10 = true := by decide +kernel

private lemma plus_ok_10_0 : checkPlusRange 10 5 0 = true := by decide +kernel
private lemma plus_ok_10_1 : checkPlusRange 10 5 5 = true := by decide +kernel
private lemma plus_ok_10_2 : checkPlusRange 10 5 10 = true := by decide +kernel
private lemma plus_ok_10_3 : checkPlusRange 10 5 15 = true := by decide +kernel
private lemma plus_ok_10_4 : checkPlusRange 10 5 20 = true := by decide +kernel
private lemma plus_ok_10_5 : checkPlusRange 10 5 25 = true := by decide +kernel
private lemma plus_ok_10_6 : checkPlusRange 10 5 30 = true := by decide +kernel
private lemma plus_ok_10_7 : checkPlusRange 10 5 35 = true := by decide +kernel
private lemma plus_ok_10_8 : checkPlusRange 10 5 40 = true := by decide +kernel
private lemma plus_ok_10_9 : checkPlusRange 10 5 45 = true := by decide +kernel
private lemma plus_ok_10_10 : checkPlusRange 10 5 50 = true := by decide +kernel
private lemma plus_ok_10_11 : checkPlusRange 10 5 55 = true := by decide +kernel
private lemma plus_ok_10_12 : checkPlusRange 10 5 60 = true := by decide +kernel
private lemma plus_ok_10_13 : checkPlusRange 10 5 65 = true := by decide +kernel
private lemma plus_ok_10_14 : checkPlusRange 10 5 70 = true := by decide +kernel
private lemma plus_ok_10_15 : checkPlusRange 10 5 75 = true := by decide +kernel

private lemma mdown_ok_10_0 : checkMinusDownRange 10 5 0 = true := by decide +kernel
private lemma mdown_ok_10_1 : checkMinusDownRange 10 5 5 = true := by decide +kernel
private lemma mdown_ok_10_2 : checkMinusDownRange 10 5 10 = true := by decide +kernel
private lemma mdown_ok_10_3 : checkMinusDownRange 10 5 15 = true := by decide +kernel
private lemma mdown_ok_10_4 : checkMinusDownRange 10 5 20 = true := by decide +kernel
private lemma mdown_ok_10_5 : checkMinusDownRange 10 5 25 = true := by decide +kernel
private lemma mdown_ok_10_6 : checkMinusDownRange 10 1 30 = true := by decide +kernel

private lemma mup_ok_10_0 : checkMinusUpRange 10 5 32 = true := by decide +kernel
private lemma mup_ok_10_1 : checkMinusUpRange 10 5 37 = true := by decide +kernel
private lemma mup_ok_10_2 : checkMinusUpRange 10 5 42 = true := by decide +kernel
private lemma mup_ok_10_3 : checkMinusUpRange 10 5 47 = true := by decide +kernel
private lemma mup_ok_10_4 : checkMinusUpRange 10 5 52 = true := by decide +kernel
private lemma mup_ok_10_5 : checkMinusUpRange 10 5 57 = true := by decide +kernel
private lemma mup_ok_10_6 : checkMinusUpRange 10 5 62 = true := by decide +kernel
private lemma mup_ok_10_7 : checkMinusUpRange 10 5 67 = true := by decide +kernel
private lemma mup_ok_10_8 : checkMinusUpRange 10 5 72 = true := by decide +kernel
private lemma mup_ok_10_9 : checkMinusUpRange 10 3 77 = true := by decide +kernel

lemma checkPlusBlock_k10 (b : ℕ) (hb : b < 80) : checkPlusBlock 10 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 10 5 0 plus_ok_10_0 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 5 plus_ok_10_1 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 10 plus_ok_10_2 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 15 plus_ok_10_3 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 20 plus_ok_10_4 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 25 plus_ok_10_5 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 30 plus_ok_10_6 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 35 plus_ok_10_7 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 40 plus_ok_10_8 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 45 plus_ok_10_9 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 50 plus_ok_10_10 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 55 plus_ok_10_11 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 60 plus_ok_10_12 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 65 plus_ok_10_13 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 70 plus_ok_10_14 b (by omega) (by omega)
  · exact checkPlusRange_step 10 5 75 plus_ok_10_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k10 (b : ℕ) (hb : b < jumpMkArr.getD 10 0 / 4) :
    checkMinusDownBlock 10 b = true := by
  have hbk : jumpMkArr.getD 10 0 / 4 = 31 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 7 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 10 5 0 mdown_ok_10_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 10 5 5 mdown_ok_10_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 10 5 10 mdown_ok_10_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 10 5 15 mdown_ok_10_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 10 5 20 mdown_ok_10_4 b (by omega) (by omega)
  · exact checkMinusDownRange_step 10 5 25 mdown_ok_10_5 b (by omega) (by omega)
  · exact checkMinusDownRange_step 10 1 30 mdown_ok_10_6 b (by omega) (by omega)

lemma checkMinusUpBlock_k10 (b : ℕ)
    (hb1 : jumpMkArr.getD 10 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 10 b = true := by
  have hbk : jumpMkArr.getD 10 0 / 4 = 31 := by decide
  rw [hbk] at hb1
  have hq : (b - 32) / 5 < 10 := by omega
  interval_cases hq_eq : (b - 32) / 5
  · exact checkMinusUpRange_step 10 5 32 mup_ok_10_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 37 mup_ok_10_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 42 mup_ok_10_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 47 mup_ok_10_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 52 mup_ok_10_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 57 mup_ok_10_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 62 mup_ok_10_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 67 mup_ok_10_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 5 72 mup_ok_10_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 10 3 77 mup_ok_10_9 b (by omega) (by omega)

end ErdosC97a
