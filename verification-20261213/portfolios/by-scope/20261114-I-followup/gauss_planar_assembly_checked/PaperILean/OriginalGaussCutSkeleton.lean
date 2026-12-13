import PaperILean.OriginalGaussRootBallPredicate
import PaperILean.FiberFrontierRelation
import PaperILean.JointPlanarCellCover

/-! One artificial cut skeleton over the original coefficient parameters.
Outside its fixed-radius collar, the same chart has a genuine interior
buffer. The declarations include an empty skeleton and empty chart domains. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def originalGaussCutSkeleton {α J : Type*}
    (charts : J → Set ((α ⊕ Fin 2) → ℝ)) : Set ((α ⊕ Fin 2) → ℝ) :=
  ⋃ j, fiberFrontierRelation (charts j)

theorem originalGaussCutSkeleton_fiber {α J : Type*}
    (charts : J → Set ((α ⊕ Fin 2) → ℝ)) (p : α → ℝ) :
    projectionFiber (originalGaussCutSkeleton charts) p =
      ⋃ j, frontier (projectionFiber (charts j) p) := by
  ext v
  simp [originalGaussCutSkeleton,projectionFiber,fiberFrontierRelation,Function.comp_def]

theorem originalGaussCutSkeleton_definable {α J : Type} [Finite α] [Fintype J]
    (charts : J → Set ((α ⊕ Fin 2) → ℝ))
    (hchart : ∀ j, (univ : Set ℝ).Definable Language.ring (charts j)) :
    (univ : Set ℝ).Definable Language.ring (originalGaussCutSkeleton charts) := by
  classical
  have H := Set.definable_finset_biUnion
    (fun j => fiberFrontierRelation_definable (hchart j)) Finset.univ
  convert H using 1
  ext x
  simp only [originalGaussCutSkeleton,mem_iUnion,Finset.mem_univ,true_and,exists_const]

theorem originalGaussCutSkeleton_fiber_closed {α J : Type} [Finite J]
    (charts : J → Set ((α ⊕ Fin 2) → ℝ)) (p : α → ℝ) :
    IsClosed (projectionFiber (originalGaussCutSkeleton charts) p) := by
  rw [originalGaussCutSkeleton_fiber]
  exact isClosed_iUnion_of_finite fun _ => isClosed_frontier

theorem originalGauss_ball_stays_inside_off_frontier
    (s : Set OriginalGaussPlane) (a : OriginalGaussPlane) (r : ℝ) (hr : 0 < r)
    (ha : a ∈ s) (havoid : Disjoint (ball a r) (frontier s)) :
    ball a r ⊆ interior s := by
  let E := ball a r
  have hN : IsPreconnected E := (convex_ball a r).isPreconnected
  letI : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.mp hN
  let G : Set E := Subtype.val ⁻¹' interior s
  let J : Set E := Subtype.val ⁻¹' closure s
  have he : G = J := by
    apply Subset.antisymm (preimage_mono interior_subset_closure)
    intro v hv
    have hv' : v.val ∈ closure s := hv
    have hno : v.val ∉ frontier s := Set.disjoint_left.mp havoid v.property
    exact Classical.byContradiction fun hn => hno ⟨hv',hn⟩
  have hG₀ : (⟨a,mem_ball_self hr⟩ : E) ∈ G := by
    rw [he]
    exact subset_closure ha
  have hopen : IsOpen G := isOpen_interior.preimage continuous_subtype_val
  have hclosed : IsClosed G := he.symm ▸ isClosed_closure.preimage continuous_subtype_val
  have huniv := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨_,hG₀⟩
  intro q hq
  have hq' : (⟨q,hq⟩ : E) ∈ G := huniv.symm ▸ mem_univ _
  exact hq'

theorem originalGauss_far_from_cut_inside_chart {α J : Type*}
    (charts : J → Set ((α ⊕ Fin 2) → ℝ)) (p : α → ℝ) (j : J)
    (a : OriginalGaussPlane) (r : ℝ) (hr : 0 < r) (ha : a ∈ projectionFiber (charts j) p)
    (hfar : ¬∃ s ∈ projectionFiber (originalGaussCutSkeleton charts) p, dist a s ≤ r/4) :
    ball a (r/4) ⊆ interior (projectionFiber (charts j) p) := by
  apply originalGauss_ball_stays_inside_off_frontier _ _ _ (by positivity) ha
  apply Set.disjoint_left.mpr
  intro s hs hcut
  apply hfar
  apply Exists.intro s
  constructor
  · rw [originalGaussCutSkeleton_fiber]
    exact mem_iUnion.mpr ⟨j,hcut⟩
  · exact (dist_comm a s ▸ mem_ball.mp hs).le

theorem originalGauss_interior_fiber_definable {α : Type} [Finite α]
    (S : Set ((α ⊕ Fin 2) → ℝ)) (hS : (univ : Set ℝ).Definable Language.ring S) :
    (univ : Set ℝ).Definable Language.ring
      {x | x ∘ Sum.inr ∈ interior (projectionFiber S (x ∘ Sum.inl))} := by
  convert (fiberClosureRelation_definable hS.compl).compl using 1
  ext x
  change x ∘ Sum.inr ∈ interior (projectionFiber S (x ∘ Sum.inl)) ↔
    x ∘ Sum.inr ∉ closure (projectionFiber Sᶜ (x ∘ Sum.inl))
  rw [projectionFiber_compl,closure_compl]
  simp

end PaperI
