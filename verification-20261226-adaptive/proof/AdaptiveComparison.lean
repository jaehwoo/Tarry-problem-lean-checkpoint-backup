import AdaptiveCarrier
import AdaptiveTest

/-! II288 and II586–599. Transfer the exact local comparison of dilated
adaptive minimizers to all labels which pass both selection tests. -/
open PaperI PaperII.DifferentialWeight
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.Adaptive

/-- The auxiliary label is used only for its center, frame and radius. -/
def exactLabel (lam : ℝ) (hlam : 0 < lam) (η b : ℝ)
    (P : CoefficientSpace 3) (c : PhysicalSpace) : Label :=
  ⟨c, minimizingFrame P c lam hlam, radius lam hlam η b P c, 0⟩

def exactCarrier (lam : ℝ) (hlam : 0 < lam) (η b : ℝ)
    (P : CoefficientSpace 3) (c : PhysicalSpace) : PositiveFrame :=
  carrier (exactLabel lam hlam η b P c)

/-- Input at II288, at a single fixed dilation T. -/
def ExactComparison (lam : ℝ) (hlam : 0 < lam) (η b : ℝ)
    (P : CoefficientSpace 3) (T M : ℝ) : Prop :=
  let A := exactCarrier lam hlam η b P
  ∀ c d, (frameBall c T (A c).val ∩ frameBall d T (A d).val).Nonempty →
    ‖(A c).val⁻¹ * (A d).val‖ ≤ M

def testDilation (L D : ℝ) := (1 + 2 * (D * (3/2))) * L
def testBound (D M : ℝ) := D * 2 * M * (D * (3/2))

theorem transition_comp (U V W : PositiveFrame) {A B : ℝ}
    (h : ‖U.val⁻¹ * V.val‖ ≤ A) (g : ‖V.val⁻¹ * W.val‖ ≤ B) :
    ‖U.val⁻¹ * W.val‖ ≤ A * B := by
  have he : (U.val⁻¹ * V.val) * (V.val⁻¹ * W.val) = U.val⁻¹ * W.val := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left V.val W.val
      (isUnit_iff_ne_zero.mpr V.property.ne')]
  rw [← he]
  exact (norm_mul_le _ _).trans (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))

theorem center_mem (c : PhysicalSpace) (B : PositiveFrame) (L : ℝ) (hL : 0 < L) :
    c ∈ frameBall c L B.val := by
  apply mem_frameBall_of_normalized_displacement B _ _ _ hL
  simpa only [sub_self, Matrix.mulVec_zero, physicalEuclideanNorm_zero] using hL

variable {lam : ℝ} {hlam : 0 < lam} {η b δ D : ℝ} {P : CoefficientSpace 3}

theorem passing_carrier (hη : 0 < η) (hb : 0 < b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hD : 0 < D) (j : Label) (hj : passes lam hlam η b δ D j P) :
    let A := exactCarrier lam hlam η b P j.c
    ‖A.val⁻¹ * (carrier j).val‖ ≤ D * (3/2) ∧
    ‖(carrier j).val⁻¹ * A.val‖ ≤ D * 2 := by
  let u := exactLabel lam hlam η b P j.c
  have hu : 0 < u.ρ := div_pos (mul_pos hb (Real.sqrt_pos.mpr hlam))
    (add_pos_of_pos_of_nonneg hη (jetTensorHSNorm_nonneg ..))
  have hpos := (mul_pos (inv_pos.mpr hD) hu).trans_le hj.2.1
  obtain ⟨hf,hg⟩ := frameSelectionTest_relative_bounds δ hδ hδ' u.B j.B hj.1
  have hre : u.ρ ≤ D * j.ρ := by
    have hc := mul_le_mul_of_nonneg_left hj.2.1 hD.le
    rwa [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at hc
  exact ⟨carrier_comparison u j hu hpos hf hj.2.2, carrier_comparison j u hpos hu hg hre⟩

theorem passing_inclusion (hη : 0 < η) (hb : 0 < b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hD : 0 < D) {L : ℝ} (hL : 0 < L)
    (j : Label) (hj : passes lam hlam η b δ D j P) :
    frameBall j.c L (carrier j).val ⊆
      frameBall j.c (testDilation L D) (exactCarrier lam hlam η b P j.c).val := by
  let A := exactCarrier lam hlam η b P j.c
  exact frameBall_intersection_capture j.c j.c A (carrier j) L (D * (3/2)) hL (by positivity)
    (passing_carrier hη hb hδ hδ' hD j hj).1
    ⟨j.c, center_mem _ _ L hL, center_mem _ _ L hL⟩

/-- Constants depend only on the fixed radius test and exact comparison.
In particular the labels may lie in different dyadic radius bins. -/
theorem passing_comparison (hη : 0 < η) (hb : 0 < b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hD : 0 < D) {L M : ℝ} (hL : 0 < L)
    (hex : ExactComparison lam hlam η b P (testDilation L D) M)
    (i : Label) (hi : passes lam hlam η b δ D i P)
    (j : Label) (hj : passes lam hlam η b δ D j P)
    (h : (frameBall i.c L (carrier i).val ∩ frameBall j.c L (carrier j).val).Nonempty) :
    ‖(carrier i).val⁻¹ * (carrier j).val‖ ≤ testBound D M := by
  obtain ⟨x,hx,hy⟩ := h
  have hmid := hex i.c j.c ⟨x, passing_inclusion hη hb hδ hδ' hD hL i hi hx,
    passing_inclusion hη hb hδ hδ' hD hL j hj hy⟩
  exact transition_comp _ _ _ (transition_comp _ _ _
    (passing_carrier hη hb hδ hδ' hD i hi).2 hmid) (passing_carrier hη hb hδ hδ' hD j hj).1

#print axioms transition_comp
#print axioms passing_carrier
#print axioms passing_inclusion
#print axioms passing_comparison
end PaperII.Adaptive
