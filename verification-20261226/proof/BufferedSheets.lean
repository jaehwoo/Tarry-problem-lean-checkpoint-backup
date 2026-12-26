import RegularPlanar
import FromOuter
import ThinPivotSheet
import SlopeSmooth
import ThinGaussModels

/-! I906–927. Recover both graph fields on the very same open union
that carries the coframe first-exit estimate. -/
noncomputable section
namespace PaperI.Incidence
open Set FullParentCore FullParentCore.Planar BoundedCharacteristic ThinSource CollarH3
open scoped Classical ContDiff

theorem palette_covers {k n : ℕ} (A : Palette k n)
    {F : CoefficientSpace k} {q : PhysicalSpace} {Q : PositiveFrame}
    {W : CoreOuterThresholds} {H : ℝ} (hn : 1 ≤ n) (hw : 0 < W.pivot) :
    ∀ f, CoreOuterFrame F n q Q W H f → f ∈ (A.data F).regular :=
  fun f h => (A.regular F f).mpr (regularRows_of_outer hn hw h)

theorem sheets_on_buffer (k a : ℕ) :
    ∃ l₀ : ℕ, ∀ {m l : ℕ} {P : ℝ} {F : CoefficientSpace k} {q : PhysicalSpace}
      {Q : PositiveFrame} {W : CoreOuterThresholds} {H M δ Ca Cp τ s U V Y : ℝ}
      {J K ι : Type} [TopologicalSpace K] [DiscreteTopology K]
      {L : FullParentCore.Planar.Horizontal J K} {g : ι → Frame} {Z : ι → Box L (20*(1+M))},
      2 ≤ m → m ≤ k/2 → 2 ≤ P → l₀ ≤ l →
      (P^a)⁻¹ ≤ W.pivot → W.stop ≤ P^a →
      Buffered F (m-1) q Q W H M δ Ca Cp τ s U V Y g Z →
      ∀ c, NullSheetData m F (outer Z c) (fun p => glued Z c p 2) (slope Z c) P l l ∧
        ContDiffOn ℝ ∞ (slope Z c) (outer Z c) ∧
        ContDiffOn ℝ ∞ (PaperII.QuarticConnection.nullRate (slope Z c)) (outer Z c) ∧
        ∀ p ∈ closure (core Z c), p ∈ outer Z c ∧ HasACBuffer (outer Z c) (slope Z c) p M := by
  obtain ⟨l₀,hjet⟩ := pivot_null_sheet_uniform k a
  refine ⟨l₀,?_⟩
  intro m l P F q Q W H M δ Ca Cp τ s U V Y J K ι _ _ L g Z hm hk hP hl hw hs hZ c
  have hd : ContinuousOn (slope Z c) (outer Z c) :=
    (continuous_apply 3).comp_continuousOn (glued_continuous Z c)
  have hp : 0 < P := zero_lt_two.trans_le hP
  suffices hx : NullSheetData m F (outer Z c) (fun p => glued Z c p 2) (slope Z c) P l l from
    ⟨hx,sheet_slope_smooth hp hx hd,sheet_rate_smooth hp hx hd,hZ.core_buffer c⟩
  refine hjet (q:=q) (Q:=Q) (H:=H) hm (by omega) hP hl hw hs (hZ.outer_open c)
    ((continuous_apply 2).comp_continuousOn (glued_continuous Z c)) ?_
  intro p h
  have ht := glued_projection Z c p h
  refine ⟨glued Z c p,hZ.outer_frame c p h,?_,rfl⟩
  exact congrArg (fun u : BoundedCharacteristic.Plane => (![glued Z c p 2,u.1,u.2] : PhysicalSpace)) ht

#print axioms palette_covers
#print axioms sheets_on_buffer
end PaperI.Incidence
