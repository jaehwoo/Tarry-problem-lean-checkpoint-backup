import MeshMass
import PaperILean.DerivativeClassBounds

/-! II716. A common compact support controls every first moment entering
the mass estimate. No lower bound on the measure of the support is used. -/
open PaperI MeasureTheory
noncomputable section
namespace PaperII.CubicSum

def classLoss (U : Set PhysicalSpace) (O C₀ c₁ p : ℝ) : ℝ :=
  8192 * O * (1 * (1 * physicalMeasure.real U) * latticeBumpOverlapConstant (1/2) 2) *
    (64:ℝ)^|p-16| * binLoss * (C₀/c₁)^9

theorem mass_unit_le (U : Set PhysicalSpace) (hU : IsCompact U)
    {O C₀ c₁ : ℝ} (ho : 0 ≤ O) (hc : 2 ≤ C₀) (hc₁ : 0 < c₁) (p : ℝ)
    (a : PhysicalSpace → ℂ) (hu : tsupport a ⊆ U) (ha : ∀ x, ‖a x‖ ≤ 1) :
    massLoss O C₀ c₁ p a ≤ classLoss U O C₀ c₁ p := by
  unfold massLoss massConstant latticeConstant classLoss
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (div_nonneg (by linarith) hc₁.le) _)
  apply mul_le_mul_of_nonneg_right _ binLoss_pos.le
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _
    (latticeBumpOverlapConstant_pos _ _ (by norm_num) (by norm_num)).le
  exact mul_le_mul_of_nonneg_left (amplitude_mass_le_of_compact_support U hU a hu 1 ha)
    zero_le_one

#print axioms mass_unit_le
end PaperII.CubicSum
