module

public import C97a.SiMarchCore
import C97a.SiMarch7


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_0 : checkAnchors 0 = true := by decide +kernel
lemma jbdy_ok_0 : checkJumpBdy 0 = true := by decide +kernel

private lemma plus_ok_0_0 : checkPlusRange 0 5 0 = true := by decide +kernel
private lemma plus_ok_0_1 : checkPlusRange 0 5 5 = true := by decide +kernel
private lemma plus_ok_0_2 : checkPlusRange 0 5 10 = true := by decide +kernel
private lemma plus_ok_0_3 : checkPlusRange 0 5 15 = true := by decide +kernel
private lemma plus_ok_0_4 : checkPlusRange 0 5 20 = true := by decide +kernel
private lemma plus_ok_0_5 : checkPlusRange 0 5 25 = true := by decide +kernel
private lemma plus_ok_0_6 : checkPlusRange 0 5 30 = true := by decide +kernel
private lemma plus_ok_0_7 : checkPlusRange 0 5 35 = true := by decide +kernel
private lemma plus_ok_0_8 : checkPlusRange 0 5 40 = true := by decide +kernel
private lemma plus_ok_0_9 : checkPlusRange 0 5 45 = true := by decide +kernel
private lemma plus_ok_0_10 : checkPlusRange 0 5 50 = true := by decide +kernel
private lemma plus_ok_0_11 : checkPlusRange 0 5 55 = true := by decide +kernel
private lemma plus_ok_0_12 : checkPlusRange 0 5 60 = true := by decide +kernel
private lemma plus_ok_0_13 : checkPlusRange 0 5 65 = true := by decide +kernel
private lemma plus_ok_0_14 : checkPlusRange 0 5 70 = true := by decide +kernel
private lemma plus_ok_0_15 : checkPlusRange 0 5 75 = true := by decide +kernel

private lemma mdown_ok_0_0 : checkMinusDownRange 0 5 0 = true := by decide +kernel

private lemma mup_ok_0_0 : checkMinusUpRange 0 5 6 = true := by decide +kernel
private lemma mup_ok_0_1 : checkMinusUpRange 0 5 11 = true := by decide +kernel
private lemma mup_ok_0_2 : checkMinusUpRange 0 5 16 = true := by decide +kernel
private lemma mup_ok_0_3 : checkMinusUpRange 0 5 21 = true := by decide +kernel
private lemma mup_ok_0_4 : checkMinusUpRange 0 5 26 = true := by decide +kernel
private lemma mup_ok_0_5 : checkMinusUpRange 0 5 31 = true := by decide +kernel
private lemma mup_ok_0_6 : checkMinusUpRange 0 5 36 = true := by decide +kernel
private lemma mup_ok_0_7 : checkMinusUpRange 0 5 41 = true := by decide +kernel
private lemma mup_ok_0_8 : checkMinusUpRange 0 5 46 = true := by decide +kernel
private lemma mup_ok_0_9 : checkMinusUpRange 0 5 51 = true := by decide +kernel
private lemma mup_ok_0_10 : checkMinusUpRange 0 5 56 = true := by decide +kernel
private lemma mup_ok_0_11 : checkMinusUpRange 0 5 61 = true := by decide +kernel
private lemma mup_ok_0_12 : checkMinusUpRange 0 5 66 = true := by decide +kernel
private lemma mup_ok_0_13 : checkMinusUpRange 0 5 71 = true := by decide +kernel
private lemma mup_ok_0_14 : checkMinusUpRange 0 4 76 = true := by decide +kernel

lemma checkPlusBlock_k0 (b : ℕ) (hb : b < 80) : checkPlusBlock 0 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 0 5 0 plus_ok_0_0 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 5 plus_ok_0_1 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 10 plus_ok_0_2 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 15 plus_ok_0_3 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 20 plus_ok_0_4 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 25 plus_ok_0_5 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 30 plus_ok_0_6 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 35 plus_ok_0_7 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 40 plus_ok_0_8 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 45 plus_ok_0_9 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 50 plus_ok_0_10 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 55 plus_ok_0_11 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 60 plus_ok_0_12 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 65 plus_ok_0_13 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 70 plus_ok_0_14 b (by omega) (by omega)
  · exact checkPlusRange_step 0 5 75 plus_ok_0_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k0 (b : ℕ) (hb : b < jumpMkArr.getD 0 0 / 4) :
    checkMinusDownBlock 0 b = true := by
  have hbk : jumpMkArr.getD 0 0 / 4 = 5 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 1 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 0 5 0 mdown_ok_0_0 b (by omega) (by omega)

lemma checkMinusUpBlock_k0 (b : ℕ)
    (hb1 : jumpMkArr.getD 0 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 0 b = true := by
  have hbk : jumpMkArr.getD 0 0 / 4 = 5 := by decide
  rw [hbk] at hb1
  have hq : (b - 6) / 5 < 15 := by omega
  interval_cases hq_eq : (b - 6) / 5
  · exact checkMinusUpRange_step 0 5 6 mup_ok_0_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 11 mup_ok_0_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 16 mup_ok_0_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 21 mup_ok_0_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 26 mup_ok_0_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 31 mup_ok_0_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 36 mup_ok_0_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 41 mup_ok_0_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 46 mup_ok_0_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 51 mup_ok_0_9 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 56 mup_ok_0_10 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 61 mup_ok_0_11 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 66 mup_ok_0_12 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 5 71 mup_ok_0_13 b (by omega) (by omega)
  · exact checkMinusUpRange_step 0 4 76 mup_ok_0_14 b (by omega) (by omega)

end ErdosC97a
