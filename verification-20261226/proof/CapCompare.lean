import CapActual

/-! I917 and I924. Use the actual chart on the full carrier, including
the defect correction. The norm compares arbitrary ordered pairs of
points in that carrier. -/
noncomputable section
namespace PaperI.Incidence
open Set Metric BoundedCharacteristic FullParentCore FullParentCore.Planar
variable {J K : Type} [TopologicalSpace K] [DiscreteTopology K]

theorem retained_compare {k n L : ℕ} {F : CoefficientSpace k}
    {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds}
    {P δ Ca Cp τ a U V Y : ℝ} {g : Frame} {H : Horizontal J K}
    {Z : Box H (20*(1+P^5))} (hp : 2 ≤ P) (ha : Z.anchor = g)
    (h : Retained F n q Q W (P^L) (P^5) δ Ca Cp τ a U V Y g Z) :
    ∀ x ∈ Z.domain, ∀ y ∈ Z.domain, relativeFrameNorm Z.sectionAt x y ≤ P^(capPower L) := by
  obtain ⟨A,e,b,d,hi,hx,hγ,he,_⟩ := h
  obtain ⟨_,hr,hB,hg,_⟩ := hi.2.1
  have h1 := one_le_two.trans hp
  have ht (x) (h : x ∈ Z.domain) :
      ‖originalModelBoxActualFrame A.r A.B A.gamma b d
        (originalFrameModelParameters A.gamma g x)‖ ≤ originalModelBoxFrameBound (P^L) (1+P^5) := by
    change x ∈ carrier Z.anchor Z.gamma (20*(1+P^5)) at h
    rw [ha,hγ] at h
    exact cap_model (one_le_pow₀ h1) (add_nonneg zero_le_one (pow_nonneg (zero_le_one.trans h1) 5))
      hr hB hg hx _ h
  intro x hx' y hy
  unfold relativeFrameNorm
  rw [he]
  exact cap_relative g hp (ht x hx') (ht y hy)

#print axioms retained_compare
end PaperI.Incidence
