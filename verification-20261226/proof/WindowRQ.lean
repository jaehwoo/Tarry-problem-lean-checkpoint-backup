import SignedSheets
import ActualTangents
import ThinSourceNullRQ

/-! The augmented stop is on the entire selected physical sheet. Its
matrix and center blocks bound the scaled tangent frame. No absolute
coordinate bound on the unscaled frame is used. -/
noncomputable section
namespace PaperI.Incidence
open Set FullParentCore FullParentCore.Planar BoundedCharacteristic ThinSource
open CommonNullAssignment OriginalNets
open PaperII.QuarticConnection (tangentFrame)
variable {k m e b D B : ℕ}

theorem window_stop {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ}
    {fixed : ℕ → Gp} (X : BinDomain d ℓ labels P Λ fixed)
    {F : CoefficientSpace k} {n : ℕ} {W : CoreOuterThresholds} {H : ℝ} {g : Frame}
    (hf : CoreOuterFrame F n 0 X.frame W H g) :
    augmentedStateNorm (normalizedState ℓ F g) ≤ W.stop := by
  have hs : AugmentedTranslationStopped W.stop (originalUpperCoefficientPullback F g,
      originalModelBoxPhysicalCenter 0 X.frame g,(originalModelBoxPhysicalFrame X.frame g).val) :=
    hf.2.2.2.2.2.2.2.2.2.1
  exact hs.1

theorem SheetPlan.rq_power (S : SheetPlan k m)
    (h : ∀ defect, ∃ N, S.Full e b D B defect N)
    (hQE : PublishedRealSemialgebraicity) :
    ∃ a : ℕ, ∀ (c : S.Color) (t : ℕ) {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ}
      {P Λ : ℝ} {fixed : ℕ → Gp} (_ : BinDomain d ℓ labels P Λ fixed),
      OriginalNullRQInput (PhysicalFiber.chart hQE (S.family c hQE)
        (PhysicalFiber.slice k (S.specialize t d ℓ P 0 ∘ Sum.inr))) P (d 0/4) ℓ a 0 := by
  obtain ⟨N,hN⟩ := h 0
  have hG : S.L+2 ≤ S.G := by
    apply gap_of_bin
    intro d ℓ labels P Λ fixed X
    exact (hN.2.2 (C:=0) X).2.1
  obtain ⟨a,hwin⟩ := sheet_bounds k S.L hN.2.1
  refine ⟨a,?_⟩
  intro c t d ℓ labels P Λ fixed X
  have hd := X.pos 0
  apply null_slice_rq _ _ _ X.base (by positivity) (by linarith [X.upper 0]) X.diagonal_pos X.inverse
  intro F q hq
  let p := S.specialize t d ℓ P F
  change q ∈ (S.family c hQE).E p at hq
  have hp := S.check_outer h c hQE p q hq X t F rfl
  have ht := tag_tangent S.colors c p ((S.family_read c hQE p).2.subset hq)
  change augmentedStateNorm (normalizedState ℓ F
    (tangentFrame (tagField S.colors c 2 p) (tagField S.colors c 3 p) q)) ≤ P^a
  rw [← ht]
  have hw := (hwin X.frame (coreRQCoordinateCeiling P (d 0/4) (S.L+6))
    (fun i => (P^S.L)⁻¹*d i) (fun i => P^S.L*d i) hG X.base).2
  exact (window_stop X hp).trans hw

#print axioms SheetPlan.rq_power
end PaperI.Incidence
