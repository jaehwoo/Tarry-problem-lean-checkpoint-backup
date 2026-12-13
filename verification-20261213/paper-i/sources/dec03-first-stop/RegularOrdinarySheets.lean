import RegularCorrectionDerivative
import RegularCorrectionFiberCount
import PaperILean.CylindricalFiniteGraphCover
import PaperILean.PublishedGeometricFiberBounds
import PaperILean.RealPolynomialDefinability

/-! Ordinary-coordinate sheets on a retained joint semialgebraic part of
the actual five-output orbit locus in Paper I, I1424--1428. -/

noncomputable section
namespace PaperI.RegularOrdinarySheets

open Set Matrix RegularCorrectionDerivative RegularSectionDifferential FirstOrder
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The coordinate has largest absolute component on the tangent line. -/
def IsLargestKernelCoordinate (D : (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ))
    (j : Fin 6) : Prop := ∀ v, D v = 0 → ∀ i, |v i| ≤ |v j|

/-- Every actual retained pivot admits an ordinary coordinate that simultaneously
maximizes the tangent magnitude for every vector in the kernel. -/
theorem exists_largest_coordinate {k : ℕ} (S : AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (g : Fin 6 → ℝ)
    (hpivot : ((augmentedOrbitMatrix k (augmentedPullback S g)).submatrix rows columns).det ≠ 0) :
    ∃ j, IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap S rows) g) j := by
  classical
  let D := fderiv ℝ (orbitOutputMap S rows) g
  have hs : Function.Surjective D := orbitOutputMap_fderiv_surjective S rows columns g hpivot
  have hr : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hs
  have hdim : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 1 := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [hr] at h
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hdim ▸ Nat.zero_lt_one)
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => |(w.val : Fin 6 → ℝ) i|)
    Finset.univ_nonempty
  refine ⟨j, fun v hv i => ?_⟩
  let v' : LinearMap.ker D.toLinearMap := ⟨v, hv⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hw v'
  have hi : c * w.val i = v i := congrArg (fun z : LinearMap.ker D.toLinearMap => z.val i) hc
  have hj' : c * w.val j = v j := congrArg (fun z : LinearMap.ker D.toLinearMap => z.val j) hc
  rw [← hi, ← hj', abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hj _ (Finset.mem_univ i)) (abs_nonneg c)

/-- Add the chosen scalar coordinate to the joint coefficient/frame relation,
putting the coefficient and ordinary coordinate before the six frame outputs. -/
def ordinarySheetRelation {ρ : Type} (W : Set ((ρ ⊕ Fin 6) → ℝ)) (j : Fin 6) :
    Set (((ρ ⊕ Unit) ⊕ Fin 6) → ℝ) :=
  {z | (z ∘ Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) ∈ W ∧
    z (Sum.inr j) = z (Sum.inl (Sum.inr ()))}

theorem ordinarySheetRelation_sign (hQE : PublishedRealSemialgebraicity)
    {ρ : Type} [Fintype ρ] (W : Set ((ρ ⊕ Fin 6) → ℝ))
    (hW : HasPolynomialSignDescription W) (j : Fin 6) :
    HasPolynomialSignDescription (ordinarySheetRelation W j) := by
  apply hQE.finite_sign_description
  let l : (ρ ⊕ Unit) ⊕ Fin 6 := Sum.inr j
  let r : (ρ ⊕ Unit) ⊕ Fin 6 := Sum.inl (Sum.inr ())
  have h := (hasPolynomialSignDescription_definable hW).preimage_comp
    (Sum.elim (fun i => Sum.inl (Sum.inl i)) (Sum.inr : Fin 6 → (ρ ⊕ Unit) ⊕ Fin 6))
  have he := realPolynomial_zero_definable (MvPolynomial.X l - MvPolynomial.X r)
  simpa only [ordinarySheetRelation, l, r, map_sub, MvPolynomial.eval_X, sub_eq_zero] using h.inter he

/-- For fixed coefficients and ordinary coordinate, level points are isolated.
An explicitly accepted published finite connected-cover input gives finiteness. -/
theorem ordinary_fiber_finite
    (hCells : PublishedFiniteConnectedCover)
    {k : ℕ} (S : AugmentedState k) (rows : Fin 5 → AugmentedCoordinateIndex k)
    (q : Fin 5 → ℝ) (j : Fin 6) (s : ℝ) (U : Set (Fin 6 → ℝ))
    (hU : HasPolynomialSignDescription U)
    (hlevel : ∀ g ∈ U, orbitOutputMap S rows g = q ∧ g j = s)
    (htan : ∀ g ∈ U, IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap S rows) g) j) :
    U.Finite := by
  let f := orbitOutputMap S rows
  let p : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let F : (Fin 6 → ℝ) → (Fin 5 → ℝ) × ℝ := fun g => (f g, g j)
  letI : DiscreteTopology U := RegularCorrectionFiberCount.discreteTopology_of_full_rank_level
    U F (q,s) (fun g hg => Prod.ext (hlevel g hg).1 (hlevel g hg).2) (by
      intro g hg
      let D := fderiv ℝ f g
      let L := D.prod p
      have hi : Function.Injective L := by
        apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective L.toLinearMap)
        apply LinearMap.ker_eq_bot'.mpr
        intro v hv
        have hz : D v = 0 := congrArg Prod.fst hv
        have hj : v j = 0 := congrArg Prod.snd hv
        funext i
        have h := htan g hg v hz i
        simpa only [hj, abs_zero, abs_nonpos_iff] using h
      have hdim : Module.finrank ℝ (Fin 6 → ℝ) = Module.finrank ℝ ((Fin 5 → ℝ) × ℝ) := by
        norm_num [Module.finrank_fin_fun, Module.finrank_prod]
      have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := L.toLinearMap) hdim).mp hi
      let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
      refine ⟨e, ?_⟩
      have hf : HasStrictFDerivAt f D g := (contDiff_orbitOutputMap S rows).hasStrictFDerivAt (by simp)
      exact hf.prodMk p.hasStrictFDerivAt)
  have hcomp := published_exists_connectedComponents_bound hCells U hU
  obtain ⟨N, hN⟩ := hcomp
  exact (finite_and_card_le_of_totallyDisconnected hN).1

/-- One finite cover gives continuous semialgebraic sections over all joint
(coefficient, ordinary-coordinate) parameters. Domain and graph measurability
are properties already proved for every CylindricalFiniteGraphCover. -/
theorem joint_ordinary_sheet_cover
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (hCells : PublishedFiniteConnectedCover)
    {ρ : Type} [Fintype ρ] {k : ℕ} (S : (ρ → ℝ) → AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (q : Fin 5 → ℝ) (j : Fin 6)
    (W : Set ((ρ ⊕ Fin 6) → ℝ)) (hW : HasPolynomialSignDescription W)
    (hlevel : ∀ x g, Sum.elim x g ∈ W → orbitOutputMap (S x) rows g = q)
    (htan : ∀ x g, Sum.elim x g ∈ W →
      IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) g) j) :
    Nonempty (CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) := by
  have hR := ordinarySheetRelation_sign hQE W hW j
  apply published_cylindrical_finite_graph_cover hCAD hQE 6 univ _ (hQE.finite_sign_description _ definable_univ) hR
  intro p _
  let x := p ∘ Sum.inl
  have mem_iff (g : Fin 6 → ℝ) : g ∈ projectionFiber (ordinarySheetRelation W j) p ↔
      Sum.elim x g ∈ W ∧ g j = p (Sum.inr ()) := by
    change (Sum.elim p g ∘ _) ∈ W ∧ _ ↔ _
    have he : Sum.elim p g ∘ Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr = Sum.elim x g := by
      funext i
      cases i <;> rfl
    rw [he]
    rfl
  exact ordinary_fiber_finite hCells (S x) rows q j (p (Sum.inr ())) _
    (projectionFiber_hasPolynomialSignDescription _ hR p)
    (fun g hg => ⟨hlevel x g ((mem_iff g).mp hg).1, ((mem_iff g).mp hg).2⟩)
    (fun g hg => htan x g ((mem_iff g).mp hg).1)

#print axioms exists_largest_coordinate
#print axioms ordinary_fiber_finite
#print axioms joint_ordinary_sheet_cover

end PaperI.RegularOrdinarySheets
