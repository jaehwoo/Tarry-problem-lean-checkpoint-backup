import PlanarLevels
import RegularLocal
import FrameLevels

/-! Uniform, sign-described horizontal component labels for the original
regular null-frame locus. All coefficients are allowed. -/
noncomputable section
namespace PaperI.ThinSource
open Set FullParentCore FullParentCore.Planar
variable {k n : ℕ}

theorem frame_levels_iff (F : CoefficientSpace k) (z : ℝ) (g : Frame) :
    g ∈ projectionFiber (frameLevels k n) (atHeight F z) ↔ g 5 = z ∧ regularRows F n g :=
  Iff.rfl

theorem local_level (F : CoefficientSpace k) (z : ℝ) (hn : 1 ≤ n) :
    IsLocallyInjective (fun g : projectionFiber (frameLevels k n) (atHeight F z) => g.val 4) := by
  intro g
  obtain ⟨_,hr,hx,hm⟩ := (frame_levels_iff F z g.val).mp g.property
  obtain ⟨U,ho,hg,hi⟩ := PaperI.Horizontal.regular_local hn hr hx hm
  refine ⟨Subtype.val ⁻¹' U,ho.preimage continuous_subtype_val,hg,?_⟩
  intro x hx' y hy' he
  have ha := (frame_levels_iff F z x.val).mp x.property
  have hb := (frame_levels_iff F z y.val).mp y.property
  exact Subtype.ext (hi ⟨hx',ha.2.1⟩ ⟨hy',hb.2.1⟩ (Prod.ext he (ha.1.trans hb.1.symm)))

structure Palette (k n : ℕ) where
  u : ℕ
  v : ℕ
  data : CoefficientSpace k → FullParentCore.Planar.Horizontal (Fin u) (Fin v)
  regular : ∀ F g, g ∈ (data F).regular ↔ regularRows F n g
  bands : ∀ j, ∃ S, HasPolynomialSignDescription S ∧
    ∀ F z, z ∈ (data F).band j ↔ atHeight F z ∈ S
  labels : ∀ j i, ∃ T, HasPolynomialSignDescription T ∧
    ∀ F g, g ∈ (data F).regular → g 5 ∈ (data F).band j →
      ((data F).idx j g = i ↔ Sum.elim (atHeight F (g 5)) g ∈ T)

theorem palette_exists (k : ℕ) (hn : 1 ≤ n)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hp : PublishedSemialgebraicPathConnectedness) :
    Nonempty (Palette k n) := by
  have hA := hQE.finite_sign_description _ (frameLevels_definable k n)
  obtain ⟨u,v,L,hL,hb,ht⟩ := uniform_horizontal hCell hHardt hQE hA
    (fun F z => unique_of_local hCell hHardt hQE hp hA _ (local_level F z hn))
  refine ⟨⟨u,v,L,?_,hb,ht⟩⟩
  intro F g
  rw [hL]
  exact ⟨fun h => ((frame_levels_iff F (g 5) g).mp h).2,
    fun h => (frame_levels_iff F (g 5) g).mpr ⟨rfl,h⟩⟩

#print axioms frame_levels_iff
#print axioms local_level
#print axioms Palette
#print axioms palette_exists
end PaperI.ThinSource
