module

public import C97a.DualLemma
public import C97a.CertLo


@[expose] public section

open MeasureTheory FourierTransform

namespace ErdosC97a

theorem cms_c97a_dual_bound (G : ℝ → ℝ)
    (_hEven : ∀ x, G (-x) = G x)
    (hCont : Continuous G)
    (hInt : Integrable G volume)
    (hTail : IntegrableOn (fun t => max (realFourier G t) 0) {t : ℝ | 1 < |t|} volume) :
    G 0 - 4 * ∫ t in {t : ℝ | 1 < |t|}, max (realFourier G t) 0 ≤
      B_bound * ∫ x, |G x| := by
  have hB0 : 0 ≤ B_bound := by unfold B_bound; norm_num
  have hψ_one : ∀ t : ℝ, |t| < 1 → c97aCert.psiTotal t = 1 := by
    intro t ht
    unfold DualCert.psiTotal
    have hlt := lt_trans ht c97aCert.one_lt_T
    simp only [hlt, ↓reduceIte]
    exact c97aCert.psiCore_eq_one_of_lt_one ht
  have hψ_lo : ∀ t : ℝ, -3 ≤ c97aCert.psiTotal t := by
    intro t
    unfold DualCert.psiTotal
    split_ifs with ht
    · exact (c97aCert.psiCore_bounds t).1
    · have h1 := c97aCert.abs_psiTail_le_one_of_ge_T (not_lt.mp ht)
      linarith [(abs_le.mp h1).1]
  have hψ_hi : ∀ t : ℝ, c97aCert.psiTotal t ≤ 1 := by
    intro t
    unfold DualCert.psiTotal
    split_ifs with ht
    · exact (c97aCert.psiCore_bounds t).2
    · have h1 := c97aCert.abs_psiTail_le_one_of_ge_T (not_lt.mp ht)
      exact (abs_le.mp h1).2
  exact dual_bound_of_sup_le hB0 c97aCert.hy_pos c97aCert.measurable_psiTotal.aestronglyMeasurable
    hψ_one hψ_lo hψ_hi c97aCert.integrable_psiEff c97aCert.psiTotal_decomp
    c97a_hTotal_ae_le_B G hCont hInt hTail

end ErdosC97a
