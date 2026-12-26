import WindowLog
import PhysicalEstimates
import PacketFamilies

/-! S118–132 and S720. One fixed type list. The coefficient-independent
state bound, the raw nine-dimensional volume bound, and the simultaneous
overlap estimate refer to exactly the same windows. -/
noncomputable section
open PaperI.PlanarReconstruction PaperI.PlanarRegularized Filter MeasureTheory
open scoped Classical
namespace PaperI.PlanarPacket.Projected
open Retained

def typeBounds (CX eps η c₁ c₂ κ R ζ D W K M h A Ccount B E : ℝ)
    (T : Finset Label) : Prop :=
  ((types κ η R ζ D T M h).card : ℝ) ≤ (Ccount*T.card)*(sourceLogScale CX R)^2 ∧
  ∀ a b k, ((a,b),k) ∈ types κ η R ζ D T M h →
    let l := κ/(2*R)
    let V := a*b
    let τ := a/b
    l ≤ a ∧ a ≤ (1+2*D)*R^(-1/3:ℝ) ∧ a ≤ 1/4 ∧ a ≤ τ ∧ τ ≤ 1 ∧ V = a^2/τ ∧
    ((parentsAt l η ζ a b).card : ℝ) ≤
      (576*Real.pi/(η/240)*(c₂*c₁*eps)⁻¹^2)*(sourceLogScale CX R)^4*τ⁻¹*V⁻¹ ∧
    (∀ i ∈ parentsAt l η ζ a b,
      volume {ξ | occurs l η ζ R W K h k ξ i} ≤
        ENNReal.ofReal ((576*2^9*W^2*A^7) * K^2 * V^(-10 : ℤ))) ∧
    ∀ ξ, overlap κ η R ζ W K h a b k ξ ≤ B * K^E

theorem window_bounds
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    {CX eps η c₁ c₂ κ D W M h A Ccount : ℝ} {T : Finset Label}
    (hx : 2 ≤ CX) (he : 0 < eps) (hη : 0 < η) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (hκ : 0 < κ) (hw : 1 ≤ W) (ha : 0 < A)
    (hen : Enlarged T M (1/4) h A) :
    ∃ E : ℝ, 0 < E ∧ ∀ β : ℝ, 0 < β → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ R : ℝ in atTop,
      let ζ := c₂*(c₁*(eps/(Real.log (CX*R))^2))
      2 ≤ R → SourceCatalogueGeometry κ η R ζ →
      ((sourceCatalogueAxisPairs κ η R ζ).card : ℝ) ≤ Ccount*(sourceLogScale CX R)^2 →
      typeBounds CX eps η c₁ c₂ κ R ζ D W (R^β) M h A Ccount B E T := by
  obtain ⟨E,hE,ho⟩ := log_overlap (L := W) qe pc ha hη hx h₁ h₂ he
  refine ⟨E,hE,?_⟩
  intro β hβ
  obtain ⟨B,hB,hb⟩ := ho β hβ
  refine ⟨B,hB,?_⟩
  filter_upwards [small_scales hx he h₁ h₂,
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop 2)] with R hs hK
  intro ζ hR hg hc
  refine ⟨types_count D T M h hc,?_⟩
  intro a b k ht l V τ
  obtain ⟨hl,hab,hb₁,hsr,hk⟩ := type_axes hg ht
  have hpa := (div_pos hκ (show 0 < 2*R by linarith)).trans_le hl
  have hpb := hpa.trans_le hab
  have hv : V = a^2/τ := by unfold V τ; field_simp; ring
  refine ⟨hl,hsr.1,hsr.2,(le_div_iff₀ hpb).mpr (mul_le_of_le_one_right hpa.le hb₁),
    (div_le_one hpb).mpr hab,hv,actual_state_count hg ht hpa rfl,?_,?_⟩
  · intro i hi
    exact type_volume hg ht hpa hen ha.le (zero_le_one.trans hw) (by linarith) hi
  · intro ξ
    exact hb a b k ξ hκ hR hg hpa hab hb₁ hK hs.2.2.1 hs.2.2.2.1 hen hk

#print axioms window_bounds
end PaperI.PlanarPacket.Projected
