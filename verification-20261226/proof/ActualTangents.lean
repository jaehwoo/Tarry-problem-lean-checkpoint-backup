import MarkedKeys
import TagField
import ThinPivotSheet

/-! I917 and I924. The six entries selected measurably are exactly
the tangent frame of the scalar fields on the same neighborhood. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Filter ThinSource BoundedCharacteristic Incidence CommonNullAssignment
open PaperII.QuarticConnection (tangentFrame)
open scoped ContDiff Topology

variable {k n : ℕ} (S : Palette k n) (c : Fin S.u → Option (Fin S.v)) (p : Params k)

theorem tag_tangent_box {R : ℝ} (B : Box (S.data (p ∘ Sum.inl)) R) (hB : B.color = c)
    {q : Plane} (hq : q ∈ B.domain) :
    tagFrame (S.data (p ∘ Sum.inl)) c q =
      tangentFrame (tagField S c 2 p) (tagField S c 3 p) q := by
  let F := p ∘ (Sum.inl : MonomialIndex k → NullScalarParameters k Aux)
  let z := tagFrame (S.data F) c
  have he : EqOn z B.sectionAt B.domain := by
    intro u hu
    unfold z
    rw [← hB]
    exact tagFrame_on_box B hu
  have hreg (u) (hu : u ∈ B.domain) : regularRows F n (z u) :=
    (S.regular F _).mp ((he hu).symm ▸ B.regular hu)
  have hcenter (u) (hu : u ∈ B.domain) :
      frameCenter (z u) = ![tagField S c 2 p u,u.1,u.2] := by
    have ht : tangentPoint (z u) = u := (congrArg tangentPoint (he hu)).trans (B.projects _ hu)
    exact congrArg (fun v : Plane => (![z u 2,v.1,v.2] : PhysicalSpace)) ht
  have hmem : B.domain ∈ 𝓝 q := (carrier_open _ _ _).mem_nhds hq
  have hc : ContinuousOn (tagField S c 2 p) B.domain :=
    (continuous_apply 2).comp_continuousOn (B.continuous.congr he)
  have hr : ∀ᶠ u in 𝓝 q, originalNormalPhase F n ![tagField S c 2 p u,u.1,u.2] = 0 := by
    filter_upwards [hmem] with u hu
    rw [← hcenter u hu]
    exact (hreg u hu).1.1
  have hx : originalNormalPhase F (n+1) ![tagField S c 2 p q,q.1,q.2] ≠ 0 := by
    rw [← hcenter q hq]
    exact (hreg q hq).2.1
  have hs := sheet_smooth (hc.continuousAt hmem) hr hx
  exact (sheet_rows (d:=tagField S c 3 p) (hs.of_le (by decide)) hr hx
    (hreg q hq).1 (hcenter q hq) rfl).1

theorem tag_tangent {q : Plane} (hq : q ∈ envelope S c p) :
    tagFrame (S.data (p ∘ Sum.inl)) c q =
      tangentFrame (tagField S c 2 p) (tagField S c 3 p) q := by
  obtain ⟨g,γ,h,hq⟩ := hq
  obtain ⟨B,ha,hg,hB⟩ := h.2.realize
  apply tag_tangent_box S c p B hB
  unfold Box.domain
  rw [ha,hg]
  exact hq

theorem center_inside : centers S c p ⊆ envelope S c p := by
  rintro q ⟨g,γ,h,hy,hz⟩
  exact ⟨g,γ,h,(show tangentPoint g = q from Prod.ext hy hz) ▸ center_mem g γ h.2.1⟩

theorem KeySelection.tangent {ι : Type} {fixed : ι → Frame} (X : KeySelection S fixed)
    (i : ι) (ha : keyActive S c p (fixed i)) :
    tangentFrame (tagField S c 2 p) (tagField S c 3 p) (X.rep c p i) =
      originalUpperAffineComp (fixed i) (X.r c p i) :=
  (tag_tangent S c p (center_inside S c p (X.center c p i ha))).symm.trans (X.tag c p i ha)

#print axioms KeySelection.tangent
end PaperI.FullParentCore.Planar
