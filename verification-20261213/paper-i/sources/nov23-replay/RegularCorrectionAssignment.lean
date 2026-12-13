import RegularCorrectionBorel
import RegularCorrectionGrid
import RegularCorrectionQuantitative

/-! Integration of the uniform grid, closed-ball correction, and Borel priority
for one fixed output dimension. Use dimension five and six on the disjoint
original chart branches in the manuscript. -/

namespace PaperI.RegularCorrection

open Set Metric
open PaperI.RegularCorrectionBorel PaperI.RegularCorrectionQuantitative

/-- Eligibility uses the original chart and the distance from the grid target
to the uncorrected output. The map may include the original label. -/
def eligibleChartTarget {X Y C I : Type*} [PseudoMetricSpace Y]
    (G : C → Set X) (v : C → X → Y) (q : I → Y) (τ : ℝ)
    (i : C × I) : Set X :=
  G i.1 ∩ {x | dist (v i.1 x) (q i.2) ≤ τ}

/-- Chart conditioning and a uniform output window give coverage, uniquely
solvable grid corrections, and measurable assignment of corrected states.
Chart predicates use the original state. Corrected-state cell tests are
allowed to depend jointly on the external parameters. -/
theorem exists_borel_fixed_grid_assignment {X W E C : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype C]
    (s K : ℕ) (M δ radius inverseBound : ℝ) (center : E)
    (hδ : 0 < δ) (hradius : 0 < radius) (hInv : 0 < inverseBound)
    (hK : M ≤ K * δ) (hmesh : s * δ ^ 2 < (radius / (2 * inverseBound)) ^ 2)
    (G : C → Set X) (hG : ∀ c, MeasurableSet (G c))
    (f : C → X × E → EuclideanSpace ℝ (Fin s)) (hf : ∀ c, Continuous (f c))
    (A : C → X → E ≃L[ℝ] EuclideanSpace ℝ (Fin s))
    (D : C → X → E → E →L[ℝ] EuclideanSpace ℝ (Fin s))
    (hwindow : ∀ c x, x ∈ G c → ∀ i, |f c (x, center) i| ≤ M)
    (hinverse : ∀ c x, x ∈ G c →
      ‖((A c x).symm : EuclideanSpace ℝ (Fin s) →L[ℝ] E)‖ ≤ inverseBound)
    (hderiv : ∀ c x, x ∈ G c → ∀ z ∈ closedBall center radius,
      HasFDerivAt (fun u => f c (x, u)) (D c x z) z)
    (hclose : ∀ c x, x ∈ G c → ∀ z ∈ closedBall center radius,
      ‖D c x z - (A c x : E →L[ℝ] EuclideanSpace ℝ (Fin s))‖ ≤ (2 * inverseBound)⁻¹)
    (readout : X × closedBall center radius → W) (hreadout : Continuous readout)
    (rank : C × (Fin s → Fin (2 * K + 1)) → ℕ) (hrank : Function.Injective rank) :
    ∃ q : (Fin s → Fin (2 * K + 1)) → EuclideanSpace ℝ (Fin s),
      Fintype.card (Fin s → Fin (2 * K + 1)) = (2 * K + 1) ^ s ∧
      let P := eligibleChartTarget G (fun c x => f c (x, center)) q
        (radius / (2 * inverseBound))
      ∃ r : ∀ i, P i → closedBall center radius,
        (∀ i (x : P i), f i.1 (x.val, (r i x).val) = q i.2) ∧
        (∀ x, (∃ c, x ∈ G c) → ∃! i, x ∈ firstFiniteEligible P rank i) ∧
        ∀ i (B : Set W), MeasurableSet B →
          MeasurableSet {x | ∃ hx : x ∈ firstFiniteEligible P rank i,
            readout (x, r i ⟨x, firstFiniteEligible_subset P rank i hx⟩) ∈ B} := by
  let τ := radius / (2 * inverseBound)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨q, hcard, hcover⟩ := exists_fixed_euclidean_lattice s K M δ τ
    hδ hτ hK hmesh
  refine ⟨q, hcard, ?_⟩
  let P := eligibleChartTarget G (fun c x => f c (x, center)) q τ
  have hP : ∀ i, MeasurableSet (P i) := by
    intro i
    refine (hG i.1).inter (IsClosed.measurableSet ?_)
    change IsClosed {x | dist (f i.1 (x, center)) (q i.2) ≤ τ}
    exact isClosed_le ((hf i.1).comp (continuous_id.prodMk continuous_const) |>.dist
      continuous_const) continuous_const
  have hsolve (i : C × (Fin s → Fin (2 * K + 1))) (x : P i) :
      ∃! z : closedBall center radius, f i.1 (x.val, z.val) = q i.2 := by
    have hx : x.val ∈ G i.1 := x.property.1
    have hd : q i.2 ∈ closedBall (f i.1 (x.val, center)) τ := by
      rw [mem_closedBall, dist_comm]
      exact x.property.2
    exact existsUnique_correction_of_derivative_bound
      (fun z => f i.1 (x.val, z)) (D i.1 x.val) (A i.1 x.val) center
      radius inverseBound hradius.le hInv (hinverse i.1 x.val hx)
      (hderiv i.1 x.val hx) (hclose i.1 x.val hx) _ hd
  letI : CompactSpace (closedBall center radius) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall center radius)
  let h : X × closedBall center radius → X × E := fun p => (p.1, p.2.val)
  have hh : Continuous h := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  obtain ⟨r, hr, hfirst, htest⟩ := exists_borel_correction_assignment P rank hrank hP
    (fun i => f i.1 ∘ h) (fun i => (hf i.1).comp hh)
    (fun i => q i.2) hsolve readout hreadout
  refine ⟨r, hr, ?_, htest⟩
  intro x hx
  obtain ⟨c, hc⟩ := hx
  obtain ⟨i, hi⟩ := hcover (f c (x, center)) (hwindow c x hc)
  exact hfirst x ⟨(c, i), hc, hi.le⟩

#print axioms exists_borel_fixed_grid_assignment

end PaperI.RegularCorrection
