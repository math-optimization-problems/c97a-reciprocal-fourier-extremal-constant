module

public import C97a.SiMarchCore
import C97a.CertHi


@[expose] public section

open Real Finset

namespace ErdosC97a

lemma anchor_ok_11 : checkAnchors 11 = true := by decide +kernel
lemma jbdy_ok_11 : checkJumpBdy 11 = true := by decide +kernel

private lemma plus_ok_11_0 : checkPlusRange 11 5 0 = true := by decide +kernel
private lemma plus_ok_11_1 : checkPlusRange 11 5 5 = true := by decide +kernel
private lemma plus_ok_11_2 : checkPlusRange 11 5 10 = true := by decide +kernel
private lemma plus_ok_11_3 : checkPlusRange 11 5 15 = true := by decide +kernel
private lemma plus_ok_11_4 : checkPlusRange 11 5 20 = true := by decide +kernel
private lemma plus_ok_11_5 : checkPlusRange 11 5 25 = true := by decide +kernel
private lemma plus_ok_11_6 : checkPlusRange 11 5 30 = true := by decide +kernel
private lemma plus_ok_11_7 : checkPlusRange 11 5 35 = true := by decide +kernel
private lemma plus_ok_11_8 : checkPlusRange 11 5 40 = true := by decide +kernel
private lemma plus_ok_11_9 : checkPlusRange 11 5 45 = true := by decide +kernel
private lemma plus_ok_11_10 : checkPlusRange 11 5 50 = true := by decide +kernel
private lemma plus_ok_11_11 : checkPlusRange 11 5 55 = true := by decide +kernel
private lemma plus_ok_11_12 : checkPlusRange 11 5 60 = true := by decide +kernel
private lemma plus_ok_11_13 : checkPlusRange 11 5 65 = true := by decide +kernel
private lemma plus_ok_11_14 : checkPlusRange 11 5 70 = true := by decide +kernel
private lemma plus_ok_11_15 : checkPlusRange 11 5 75 = true := by decide +kernel

private lemma mdown_ok_11_0 : checkMinusDownRange 11 5 0 = true := by decide +kernel
private lemma mdown_ok_11_1 : checkMinusDownRange 11 5 5 = true := by decide +kernel
private lemma mdown_ok_11_2 : checkMinusDownRange 11 5 10 = true := by decide +kernel
private lemma mdown_ok_11_3 : checkMinusDownRange 11 5 15 = true := by decide +kernel
private lemma mdown_ok_11_4 : checkMinusDownRange 11 5 20 = true := by decide +kernel
private lemma mdown_ok_11_5 : checkMinusDownRange 11 5 25 = true := by decide +kernel
private lemma mdown_ok_11_6 : checkMinusDownRange 11 2 30 = true := by decide +kernel

private lemma mup_ok_11_0 : checkMinusUpRange 11 5 33 = true := by decide +kernel
private lemma mup_ok_11_1 : checkMinusUpRange 11 5 38 = true := by decide +kernel
private lemma mup_ok_11_2 : checkMinusUpRange 11 5 43 = true := by decide +kernel
private lemma mup_ok_11_3 : checkMinusUpRange 11 5 48 = true := by decide +kernel
private lemma mup_ok_11_4 : checkMinusUpRange 11 5 53 = true := by decide +kernel
private lemma mup_ok_11_5 : checkMinusUpRange 11 5 58 = true := by decide +kernel
private lemma mup_ok_11_6 : checkMinusUpRange 11 5 63 = true := by decide +kernel
private lemma mup_ok_11_7 : checkMinusUpRange 11 5 68 = true := by decide +kernel
private lemma mup_ok_11_8 : checkMinusUpRange 11 5 73 = true := by decide +kernel
private lemma mup_ok_11_9 : checkMinusUpRange 11 2 78 = true := by decide +kernel

lemma checkPlusBlock_k11 (b : ℕ) (hb : b < 80) : checkPlusBlock 11 b = true := by
  have hq : b / 5 < 16 := by omega
  interval_cases hq_eq : b / 5
  · exact checkPlusRange_step 11 5 0 plus_ok_11_0 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 5 plus_ok_11_1 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 10 plus_ok_11_2 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 15 plus_ok_11_3 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 20 plus_ok_11_4 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 25 plus_ok_11_5 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 30 plus_ok_11_6 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 35 plus_ok_11_7 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 40 plus_ok_11_8 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 45 plus_ok_11_9 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 50 plus_ok_11_10 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 55 plus_ok_11_11 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 60 plus_ok_11_12 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 65 plus_ok_11_13 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 70 plus_ok_11_14 b (by omega) (by omega)
  · exact checkPlusRange_step 11 5 75 plus_ok_11_15 b (by omega) (by omega)

lemma checkMinusDownBlock_k11 (b : ℕ) (hb : b < jumpMkArr.getD 11 0 / 4) :
    checkMinusDownBlock 11 b = true := by
  have hbk : jumpMkArr.getD 11 0 / 4 = 32 := by decide
  rw [hbk] at hb
  have hq : b / 5 < 7 := by omega
  interval_cases hq_eq : b / 5
  · exact checkMinusDownRange_step 11 5 0 mdown_ok_11_0 b (by omega) (by omega)
  · exact checkMinusDownRange_step 11 5 5 mdown_ok_11_1 b (by omega) (by omega)
  · exact checkMinusDownRange_step 11 5 10 mdown_ok_11_2 b (by omega) (by omega)
  · exact checkMinusDownRange_step 11 5 15 mdown_ok_11_3 b (by omega) (by omega)
  · exact checkMinusDownRange_step 11 5 20 mdown_ok_11_4 b (by omega) (by omega)
  · exact checkMinusDownRange_step 11 5 25 mdown_ok_11_5 b (by omega) (by omega)
  · exact checkMinusDownRange_step 11 2 30 mdown_ok_11_6 b (by omega) (by omega)

lemma checkMinusUpBlock_k11 (b : ℕ)
    (hb1 : jumpMkArr.getD 11 0 / 4 + 1 ≤ b) (hb2 : b < 80) :
    checkMinusUpBlock 11 b = true := by
  have hbk : jumpMkArr.getD 11 0 / 4 = 32 := by decide
  rw [hbk] at hb1
  have hq : (b - 33) / 5 < 10 := by omega
  interval_cases hq_eq : (b - 33) / 5
  · exact checkMinusUpRange_step 11 5 33 mup_ok_11_0 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 38 mup_ok_11_1 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 43 mup_ok_11_2 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 48 mup_ok_11_3 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 53 mup_ok_11_4 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 58 mup_ok_11_5 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 63 mup_ok_11_6 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 68 mup_ok_11_7 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 5 73 mup_ok_11_8 b (by omega) (by omega)
  · exact checkMinusUpRange_step 11 2 78 mup_ok_11_9 b (by omega) (by omega)

end ErdosC97a
