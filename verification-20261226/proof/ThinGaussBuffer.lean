import ThinGaussGlue
import ThinGaussInterior

/-! The local model comparison gives a planar first-exit estimate
even for a point that lies only in the projected closure. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric Filter MeasureTheory BoundedCharacteristic
open scoped Topology ENNReal Classical
variable {J K : Type} [TopologicalSpace K] [DiscreteTopology K]
variable {H : Horizontal J K} {R : ℝ} {ι : Type}

def Box.localSlope (D : Box H R) : Prop :=
  ∃ η : Plane → ℝ, (∀ q ∈ ball 0 R, |η q| ≤ 1) ∧ ∀ q ∈ D.domain,
    D.sectionAt q 3 = D.anchor 3 + actualSlope D.gamma η
      (modelCenterChart (D.anchor 3) (tangentPoint D.anchor) q)

variable (B : ι → Box H R) (c : J → Option K)

def slope (p : Plane) := glued B c p 3

theorem buffer_at {M : ℝ} (hM : 0 ≤ M) {i : ι} (hi : (B i).color = c)
    (hd : (B i).localSlope) (p : Plane) (hp : ‖originalFrameModelParameters (B i).gamma
      (B i).anchor p‖ + M ≤ R) :
    HasACBuffer (B i).domain (slope B c) p M := by
  obtain ⟨η,hη,hs⟩ := hd
  apply original_model_chart_has_local_buffer (B i).gamma R M ((B i).anchor 3) hM η hη
    (slope B c) (tangentPoint (B i).anchor) _ p hp
  intro q hq
  exact (congrFun (on_box B c hi (show q ∈ (B i).domain from hq)) 3).trans (hs q hq)

theorem center_buffer {M : ℝ} (hM : 0 ≤ M) (hR : M ≤ R)
    {i : ι} (hi : (B i).color = c) (hd : (B i).localSlope) :
    HasACBuffer (B i).domain (slope B c) (tangentPoint (B i).anchor) M := by
  apply buffer_at B c hM hi hd
  simpa [originalFrameModelParameters,tangentPoint,modelCenterChart,originalNullCartesianParameters,
    Prod.norm_def] using hR

theorem closure_buffer {M T L : ℝ} (hM : 0 ≤ M) (hR : 1+M ≤ R)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (ha : ∀ i, |(B i).anchor 3| ≤ T)
    (hg : ∀ i, |(B i).gamma| ≤ L) (hd : ∀ i, (B i).localSlope) :
    ∀ p ∈ closure (core B c), p ∈ outer B c ∧ HasACBuffer (outer B c) (slope B c) p M := by
  intro p hp
  obtain ⟨q,⟨i,hi,rfl⟩,hq⟩ := mem_closure_iff.mp hp (1/(2+T+L)) (by positivity)
  have he := model_entry hT hL (ha i) (hg i) hq
  have hb := buffer_at B c hM hi (hd i) p ((add_le_add he.le le_rfl).trans hR)
  have hsub : (B i).domain ⊆ outer B c := fun _ h => ⟨i,hi,h⟩
  refine ⟨hsub ?_,outer_buffer (carrier_open _ _ _) hsub hb⟩
  change originalFrameModelParameters (B i).gamma (B i).anchor p ∈ ball 0 R
  rw [mem_ball,dist_zero_right]
  exact he.trans_le (by linarith only [hM,hR])

#print axioms Box.localSlope
#print axioms slope
#print axioms buffer_at
#print axioms center_buffer
#print axioms closure_buffer
end PaperI.FullParentCore.Planar
