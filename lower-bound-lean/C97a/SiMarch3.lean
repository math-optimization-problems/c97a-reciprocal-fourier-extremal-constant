module

public import C97a.SiMarchCore
import C97a.SiMarch5


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_3 : checkAnchors 3 = true := by decide +kernel
lemma jbdy_ok_3 : checkJumpBdy 3 = true := by decide +kernel

private lemma plus_ok_3_0 : checkPlusRange 3 5 0 = true := by decide +kernel
private lemma plus_ok_3_1 : checkPlusRange 3 5 5 = true := by decide +kernel
private lemma plus_ok_3_2 : checkPlusRange 3 5 10 = true := by decide +kernel
private lemma plus_ok_3_3 : checkPlusRange 3 5 15 = true := by decide +kernel
private lemma plus_ok_3_4 : checkPlusRange 3 5 20 = true := by decide +kernel
private lemma plus_ok_3_5 : checkPlusRange 3 5 25 = true := by decide +kernel
private lemma plus_ok_3_6 : checkPlusRange 3 5 30 = true := by decide +kernel
private lemma plus_ok_3_7 : checkPlusRange 3 5 35 = true := by decide +kernel
private lemma plus_ok_3_8 : checkPlusRange 3 5 40 = true := by decide +kernel
private lemma plus_ok_3_9 : checkPlusRange 3 5 45 = true := by decide +kernel
private lemma plus_ok_3_10 : checkPlusRange 3 5 50 = true := by decide +kernel
private lemma plus_ok_3_11 : checkPlusRange 3 5 55 = true := by decide +kernel
private lemma plus_ok_3_12 : checkPlusRange 3 5 60 = true := by decide +kernel
private lemma plus_ok_3_13 : checkPlusRange 3 5 65 = true := by decide +kernel
private lemma plus_ok_3_14 : checkPlusRange 3 5 70 = true := by decide +kernel
private lemma plus_ok_3_15 : checkPlusRange 3 5 75 = true := by decide +kernel

private lemma mdown_ok_3_0 : checkMinusDownRange 3 5 0 = true := by decide +kernel
private lemma mdown_ok_3_1 : checkMinusDownRange 3 5 5 = true := by decide +kernel
private lemma mdown_ok_3_2 : checkMinusDownRange 3 5 10 = true := by decide +kernel
private lemma mdown_ok_3_3 : checkMinusDownRange 3 1 15 = true := by decide +kernel

private lemma mup_ok_3_0 : checkMinusUpRange 3 5 17 = true := by decide +kernel
private lemma mup_ok_3_1 : checkMinusUpRange 3 5 22 = true := by decide +kernel
private lemma mup_ok_3_2 : checkMinusUpRange 3 5 27 = true := by decide +kernel
private lemma mup_ok_3_3 : checkMinusUpRange 3 5 32 = true := by decide +kernel
private lemma mup_ok_3_4 : checkMinusUpRange 3 5 37 = true := by decide +kernel
private lemma mup_ok_3_5 : checkMinusUpRange 3 5 42 = true := by decide +kernel
private lemma mup_ok_3_6 : checkMinusUpRange 3 5 47 = true := by decide +kernel
private lemma mup_ok_3_7 : checkMinusUpRange 3 5 52 = true := by decide +kernel
private lemma mup_ok_3_8 : checkMinusUpRange 3 5 57 = true := by decide +kernel
private lemma mup_ok_3_9 : checkMinusUpRange 3 5 62 = true := by decide +kernel
private lemma mup_ok_3_10 : checkMinusUpRange 3 5 67 = true := by decide +kernel
private lemma mup_ok_3_11 : checkMinusUpRange 3 5 72 = true := by decide +kernel
private lemma mup_ok_3_12 : checkMinusUpRange 3 3 77 = true := by decide +kernel

lemma checkPlusBlock_k3 (b : ℕ) (hb : b < 80) : checkPlusBlock 3 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 3 5 0 plus_ok_3_0 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 5 plus_ok_3_1 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 10 plus_ok_3_2 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 15 plus_ok_3_3 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 20 plus_ok_3_4 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 25 plus_ok_3_5 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 30 plus_ok_3_6 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 35 plus_ok_3_7 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 40 plus_ok_3_8 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 45 plus_ok_3_9 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 50 plus_ok_3_10 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 55 plus_ok_3_11 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 60 plus_ok_3_12 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 65 plus_ok_3_13 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 70 plus_ok_3_14 b (by omega) (by omega)
  · exact checkPlusRange_step 3 5 75 plus_ok_3_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k3 (b : ℕ) (hb : b < jumpMkArr.getD 3 0 / 4) :
    checkMinusDownBlock 3 b = true := by
  have hbk : jumpMkArr.getD 3 0 / 4 = 16 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 4 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 3 5 0 mdown_ok_3_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 3 5 5 mdown_ok_3_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 3 5 10 mdown_ok_3_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 3 1 15 mdown_ok_3_3 b (by omega) (by omega)

lemma checkMinusUpBlock_k3 (b : ℕ)
    (hb1 : jumpMkArr.getD 3 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 3 b = true := by
  have hbk : jumpMkArr.getD 3 0 / 4 = 16 := by decide
  rw [hbk] at hb1
  have hq : (b - 17) / 5 < 13 := by omega
  interval_cases hq_eq : (b - 17) / 5
  · exact checkMinusUpRange_step 3 5 17 mup_ok_3_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 22 mup_ok_3_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 27 mup_ok_3_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 32 mup_ok_3_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 37 mup_ok_3_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 42 mup_ok_3_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 47 mup_ok_3_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 52 mup_ok_3_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 57 mup_ok_3_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 62 mup_ok_3_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 67 mup_ok_3_10 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 5 72 mup_ok_3_11 b (by omega) (by omega)
  · exact checkMinusUpRange_step 3 3 77 mup_ok_3_12 b (by omega) (by omega)

end ErdosC97a
