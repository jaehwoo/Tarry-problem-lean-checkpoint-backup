import RegularCorrectionLevelChart
import PaperILean.PublishedFormatComponents
import RegularCorrectionDerivative
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! In the six-output branch of Paper I I1424, a retained invertible
derivative isolates every point of a restricted level. The published
coefficient-uniform component bound then bounds the number of such points. -/

namespace PaperI.RegularCorrectionFiberCount

open Filter Set
open scoped Topology

/-- A subset of a level whose points have invertible strict derivative is discrete. -/
theorem discreteTopology_of_full_rank_level
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (f : E → F) (q : F)
    (hlevel : S ⊆ f ⁻¹' {q})
    (hderiv : ∀ x ∈ S, ∃ A : E ≃L[ℝ] F, HasStrictFDerivAt f (A : E →L[ℝ] F) x) :
    DiscreteTopology S := by
  apply discreteTopology_iff_singleton_mem_nhds.mpr
  intro x
  obtain ⟨A, hA⟩ := hderiv x.val x.property
  have hself := RegularCorrectionLevelChart.eventually_level_eq_self f x.val A hA
  have hcont : ContinuousAt (Subtype.val : S → E) x := continuous_subtype_val.continuousAt
  filter_upwards [hcont.tendsto.eventually hself] with y hy
  exact Set.mem_singleton_iff.mpr (Subtype.ext (hy.mp
    ((Set.mem_singleton_iff.mp (hlevel y.property)).trans
      (Set.mem_singleton_iff.mp (hlevel x.property)).symm)))

/-- The number of points in a full-rank level with the specified polynomial sign format
is bounded independently of the selected polynomial coefficients and level target. -/
theorem published_bounded_full_rank_level_card_bound
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (s D : ℕ) :
    ∃ N : ℕ, ∀ (polys : Finset (MvPolynomial (Fin 6) ℝ)) (S : Set (Fin 6 → ℝ)),
      polys.card ≤ s → (∀ p ∈ polys, p.totalDegree ≤ D) →
      PolynomialSignDetermined polys S →
      ∀ (f : (Fin 6 → ℝ) → (Fin 6 → ℝ)) (q : Fin 6 → ℝ),
        S ⊆ f ⁻¹' {q} →
        (∀ x ∈ S, ∃ A : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ),
          HasStrictFDerivAt f (A : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) x) →
        Finite S ∧ Nat.card S ≤ N := by
  obtain ⟨N, hN⟩ := published_bounded_sign_format_totallyDisconnected_card_bound
    hCell hHardt hQE (Fin 6) s D
  refine ⟨N, fun polys S hcount hdegree hsign f q hlevel hderiv => ?_⟩
  letI : DiscreteTopology S := discreteTopology_of_full_rank_level S f q hlevel hderiv
  exact hN polys S hcount hdegree hsign inferInstance

/-- This is the preceding count for the literal six-output augmented orbit map
on any fixed-format level with a nonzero six-column pivot at every retained point. -/
theorem published_bounded_actual_full_rank_level_card_bound
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (s D : ℕ) :
    ∃ N : ℕ, ∀ (polys : Finset (MvPolynomial (Fin 6) ℝ)) (X : Set (Fin 6 → ℝ)),
      polys.card ≤ s → (∀ p ∈ polys, p.totalDegree ≤ D) →
      PolynomialSignDetermined polys X →
      ∀ (k : ℕ) (S : AugmentedState k)
        (rows : Fin 6 → AugmentedCoordinateIndex k) (q : Fin 6 → ℝ),
        X ⊆ (RegularCorrectionDerivative.orbitOutputMap S rows) ⁻¹' {q} →
        (∀ g ∈ X, (Matrix.submatrix (augmentedOrbitMatrix k
          (RegularSectionDifferential.augmentedPullback S g)) rows id).det ≠ 0) →
        Finite X ∧ Nat.card X ≤ N := by
  obtain ⟨N, hN⟩ := published_bounded_full_rank_level_card_bound hCell hHardt hQE s D
  refine ⟨N, fun polys X hc hd hs k S rows q hlevel hdet => ?_⟩
  refine hN polys X hc hd hs (RegularCorrectionDerivative.orbitOutputMap S rows)
    q hlevel (fun g hg => ?_)
  let df := fderiv ℝ (RegularCorrectionDerivative.orbitOutputMap S rows) g
  have hsurj : Function.Surjective df :=
    RegularCorrectionDerivative.orbitOutputMap_fderiv_surjective S rows id g (hdet g hg)
  have hinj : Function.Injective df :=
    (LinearMap.injective_iff_surjective (f := df.toLinearMap)).mpr hsurj
  let A := (LinearEquiv.ofBijective df.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨A, (RegularCorrectionDerivative.contDiff_orbitOutputMap S rows).hasStrictFDerivAt
    (by simp)⟩

#print axioms published_bounded_actual_full_rank_level_card_bound
#print axioms discreteTopology_of_full_rank_level
#print axioms published_bounded_full_rank_level_card_bound

end PaperI.RegularCorrectionFiberCount
