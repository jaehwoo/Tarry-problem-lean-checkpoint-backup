import PaperILean.SelectedGraphMeasurability
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Set Function FirstOrder
noncomputable section

namespace RegularIntervalPreparation

/-- A single-valued partial relation has a Borel domain, and its unique value
extends to a Borel map taking a prescribed value off that domain. -/
theorem borel_partial_graph_readout {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
    [StandardBorelSpace (P × Y)] [MeasurableSpace.CountablySeparated P]
    (G : Set (P × Y)) (hG : MeasurableSet G)
    (huniq : ∀ p y z, (p,y) ∈ G → (p,z) ∈ G → y = z) (y₀ : Y) :
    MeasurableSet {p | ∃ y, (p,y) ∈ G} ∧
      ∃ read : P → Y, Measurable read ∧
        (∀ p y, (p,y) ∈ G ↔ (∃ z, (p,z) ∈ G) ∧ read p = y) ∧
        ∀ p, (¬ ∃ y, (p,y) ∈ G) → read p = y₀ := by
  let π : G → P := fun q => q.val.1
  let v : G → Y := fun q => q.val.2
  letI : StandardBorelSpace G := hG.standardBorel
  have hπ : MeasurableEmbedding π := by
    apply (measurable_fst.comp measurable_subtype_coe : Measurable π).measurableEmbedding
    rintro ⟨⟨p,y⟩,hy⟩ ⟨⟨q,z⟩,hz⟩ he
    change p = q at he
    subst q
    exact Subtype.ext (Prod.ext rfl (huniq p y z hy hz))
  have hrange : range π = {p | ∃ y, (p,y) ∈ G} := by
    ext p
    constructor
    · rintro ⟨⟨⟨q,y⟩,hy⟩,rfl⟩
      exact ⟨y,hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨⟨(p,y),hy⟩,rfl⟩
  let read := Function.extend π v (fun _ => y₀)
  have hon (p : P) (y : Y) (h : (p,y) ∈ G) : read p = y :=
    hπ.injective.extend_apply v (fun _ => y₀) ⟨(p,y),h⟩
  refine ⟨hrange ▸ hπ.measurableSet_range, read,
    hπ.measurable_extend (measurable_snd.comp measurable_subtype_coe) measurable_const, ?_, ?_⟩
  · intro p y
    constructor
    · exact fun hy => ⟨⟨y,hy⟩,hon p y hy⟩
    · rintro ⟨⟨z,hz⟩,he⟩
      rwa [← he, hon p z hz]
  · intro p hp
    apply Function.extend_apply'
    rwa [← Set.mem_range, hrange]

open PaperI
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Finite-dimensional encoded graphs. For endpoints take a single output
coordinate; the zero value off the exact active domain is explicitly separated
from a possible active zero. -/
theorem sign_graph_readout {ι κ : Type} [Fintype ι] [Fintype κ]
    (G : Set ((ι ⊕ κ) → ℝ)) (hG : HasPolynomialSignDescription G)
    (huniq : ∀ p y z, Sum.elim p y ∈ G → Sum.elim p z ∈ G → y = z) :
    MeasurableSet (projectionDomain G) ∧
      ∃ read : (ι → ℝ) → (κ → ℝ), Measurable read ∧
        (∀ p y, Sum.elim p y ∈ G ↔ p ∈ projectionDomain G ∧ read p = y) ∧
        ∀ p, p ∉ projectionDomain G → read p = 0 := by
  have hB : MeasurableSet G := by
    convert hasPolynomialSignDescription_borel hG
    exact BorelSpace.measurable_eq
  exact borel_partial_graph_readout
    {q : (ι → ℝ) × (κ → ℝ) | Sum.elim q.1 q.2 ∈ G}
    (continuous_sumElim_coordinates.measurable hB) huniq 0

/-- For an ordinary graph chart, the readout is jointly Borel in the original
parameter and ordinary variable. A single-valued graph may be empty or partial. -/
theorem definable_ordinary_arc_readout {ι κ : Type} [Fintype ι] [Fintype κ]
    (hQE : PublishedRealSemialgebraicity) (G : Set (((ι ⊕ Unit) ⊕ κ) → ℝ))
    (hG : (univ : Set ℝ).Definable Language.ring G)
    (huniq : ∀ p y z, Sum.elim p y ∈ G → Sum.elim p z ∈ G → y = z) :
    let pack : (ι → ℝ) × ℝ → (ι ⊕ Unit → ℝ) := fun q => Sum.elim q.1 (fun _ => q.2)
    MeasurableSet (pack ⁻¹' projectionDomain G) ∧
      ∃ g : (ι → ℝ) × ℝ → (κ → ℝ), Measurable g ∧
        (∀ q y, Sum.elim (pack q) y ∈ G ↔ pack q ∈ projectionDomain G ∧ g q = y) ∧
        ∀ q, pack q ∉ projectionDomain G → g q = 0 := by
  dsimp only
  let pack : (ι → ℝ) × ℝ → (ι ⊕ Unit → ℝ) := fun q => Sum.elim q.1 (fun _ => q.2)
  have hp : Measurable pack := by
    apply measurable_pi_lambda
    rintro (j | j)
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact measurable_snd
  obtain ⟨hD,read,hr,hs,hz⟩ := sign_graph_readout G (hQE.finite_sign_description _ hG) huniq
  exact ⟨hp hD, read ∘ pack, hr.comp hp, fun q y => hs (pack q) y, fun q => hz (pack q)⟩

#print axioms borel_partial_graph_readout
#print axioms sign_graph_readout
#print axioms definable_ordinary_arc_readout

end RegularIntervalPreparation
