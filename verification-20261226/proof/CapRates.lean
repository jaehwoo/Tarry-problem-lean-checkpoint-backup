import PhysicalSheets
import CapScale

/-! On the selected open family the three small derivatives and the
characteristic rate use a single exponent, with the prescribed defect. -/
noncomputable section
namespace PaperI.Incidence
open Set BoundedCharacteristic FullParentCore FullParentCore.Planar CommonNullAssignment
open scoped ContDiff
variable {k m : ℕ} (S : SheetPlan k m)

theorem SheetPlan.capRates (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    {F : CoefficientSpace k} {p : Params k} {P δ : ℝ}
    (hp : 2 ≤ P) (hδ : 0 ≤ δ) (h : S.Regular c hQE F p P δ) :
    let A := S.family c hQE
    let d := A.slope p
    let v := A.rate p
    let R := P^(max (S.K+4) (S.L+8))
    ∀ q ∈ A.E p, ContDiffAt ℝ 1 d q ∧ DifferentiableAt ℝ v q ∧
      (fderiv ℝ d q) (d q,1) = v q ∧ |(fderiv ℝ d q) (1,0)| ≤ R*δ ∧
      |(fderiv ℝ v q) (1,0)| ≤ R*δ ∧ |(fderiv ℝ v q) (d q,1)| ≤ R*δ ∧ |v q| ≤ R := by
  intro A d v R q hq
  have h1 := one_le_two.trans hp
  have hK : P^(S.K+4)*δ ≤ R*δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (le_max_left _ _)) hδ
  have hL : P^(S.L+8) ≤ R := pow_le_pow_right₀ h1 (le_max_right _ _)
  have hs : ContDiffAt ℝ ∞ d q := h.slope.contDiffAt (h.data.openE.mem_nhds hq)
  have hv : ContDiffAt ℝ ∞ v q := h.rate.contDiffAt (h.data.openE.mem_nhds hq)
  obtain ⟨hb,hr⟩ := h.rates q hq
  have hsum : |(fderiv ℝ d q) (1,0)| + |(fderiv ℝ v q) (1,0)| +
      |(fderiv ℝ v q) (d q,1)| ≤ R*δ := hb.trans hK
  have htwo := (le_add_of_nonneg_right (abs_nonneg _)).trans hsum
  exact ⟨hs.of_le (by decide),hv.differentiableAt (by decide),rfl,
    (le_add_of_nonneg_right (abs_nonneg _)).trans htwo,
    (le_add_of_nonneg_left (abs_nonneg _)).trans htwo,
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hsum,
    hr.trans hL⟩

#print axioms SheetPlan.capRates
end PaperI.Incidence
