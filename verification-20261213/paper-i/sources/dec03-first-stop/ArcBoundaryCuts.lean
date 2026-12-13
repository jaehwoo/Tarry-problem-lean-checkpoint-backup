import PaperILean.DerivativeSignCutConstruction
import OrderedCutFamily

open Set FirstOrder Filter
open scoped Topology
noncomputable section
namespace PaperI.RegularCutFamily
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The union of the individual fiber frontiers for a finite roster of
domain/sign predicates, in the one-output coordinate used for indexed cuts. -/
def arcBoundaryCuts {ρ I : Type*} (A : I → Set ((ρ ⊕ Unit) → ℝ)) :
    Set ((ρ ⊕ Fin 1) → ℝ) :=
  {v | ∃ i, v (Sum.inr 0) ∈ frontier (scalarProjectionFiber (A i) (v ∘ Sum.inl))}

theorem mem_arcBoundaryCuts {ρ I : Type*} (A : I → Set ((ρ ⊕ Unit) → ℝ))
    (p : ρ → ℝ) (v : Fin 1 → ℝ) :
    v ∈ projectionFiber (arcBoundaryCuts A) p ↔
      ∃ i, v 0 ∈ frontier (scalarProjectionFiber (A i) p) := Iff.rfl

theorem arcBoundaryCuts_definable {ρ I : Type} [Finite ρ] [Fintype I]
    (A : I → Set ((ρ ⊕ Unit) → ℝ))
    (hA : ∀ i, (univ : Set ℝ).Definable Language.ring (A i)) :
    (univ : Set ℝ).Definable Language.ring (arcBoundaryCuts A) := by
  let reindex : ρ ⊕ Unit → ρ ⊕ Fin 1 := Sum.elim Sum.inl (fun _ => Sum.inr 0)
  have hUnion : (univ : Set ℝ).Definable Language.ring (⋃ i, scalarFrontierRelation (A i)) := by
    simpa using Set.definable_finset_biUnion
      (fun i => scalarFrontierRelation_definable (hA i)) Finset.univ
  convert hUnion.preimage_comp reindex using 1
  ext v
  simp only [arcBoundaryCuts, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_iUnion]
  rfl

theorem arcBoundaryCuts_finite {ρ I : Type} [Finite ρ] [Fintype I]
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (A : I → Set ((ρ ⊕ Unit) → ℝ))
    (hA : ∀ i, (univ : Set ℝ).Definable Language.ring (A i)) (p : ρ → ℝ) :
    (projectionFiber (arcBoundaryCuts A) p).Finite := by
  have hU : (⋃ i, frontier (scalarProjectionFiber (A i) p)).Finite :=
    Set.finite_iUnion (fun i => published_scalar_fiber_frontier_finite hCell _ (hQE.finite_sign_description _ (hA i)) p)
  apply (hU.image (fun t (_ : Fin 1) => t)).subset
  intro v hv
  obtain ⟨i,hi⟩ := (mem_arcBoundaryCuts A p v).mp hv
  refine ⟨v 0, Set.mem_iUnion.mpr ⟨i,hi⟩, ?_⟩
  exact funext (fun j => congrArg v (Subsingleton.elim 0 j))

/-- The truth of every individual predicate is constant on a connected gap.
For an active domain, membership of any interior sample identifies the whole gap. -/
theorem predicate_constant_on_gap {ρ I : Type*} (A : I → Set ((ρ ⊕ Unit) → ℝ))
    (p : ρ → ℝ) (u v : ℝ)
    (hgap : ∀ t ∈ Ioo u v, (fun _ : Fin 1 => t) ∉ projectionFiber (arcBoundaryCuts A) p)
    (i : I) :
    Ioo u v ⊆ scalarProjectionFiber (A i) p ∨ Ioo u v ⊆ (scalarProjectionFiber (A i) p)ᶜ := by
  apply preconnected_subset_or_subset_compl_of_avoids_frontier isPreconnected_Ioo
  exact fun t ht h => hgap t ht ((mem_arcBoundaryCuts A p _).mpr ⟨i,h⟩)

/-- Exact simultaneous indexing of sign/domain frontiers and additional
semialgebraic finite cuts between the two given measurable endpoints. -/
theorem indexed_predicate_and_extra_cuts {ρ I : Type} [Fintype ρ] [Fintype I]
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (P : Set (ρ → ℝ)) (hP : HasPolynomialSignDescription P)
    (A : I → Set ((ρ ⊕ Unit) → ℝ))
    (hA : ∀ i, (univ : Set ℝ).Definable Language.ring (A i))
    (R : Set ((ρ ⊕ Fin 1) → ℝ)) (hR : (univ : Set ℝ).Definable Language.ring R)
    (hfin : ∀ p ∈ P, (projectionFiber R p).Finite)
    (a b : (ρ → ℝ) → ℝ) (ha : Measurable a) (hb : Measurable b) :
    ∃ n : ℕ, ∃ c : Fin (n+2) → (ρ → ℝ) → ℝ,
      (∀ j, Measurable (c j)) ∧ (∀ p, Monotone (fun j => c j p)) ∧
      ∀ p ∈ P, ∀ t, (∃ j, c j p = t) ↔ t = a p ∨ t = b p ∨
        (t ∈ Ioo (a p) (b p) ∧ ((∃ i, t ∈ frontier (scalarProjectionFiber (A i) p)) ∨
          (fun _ : Fin 1 => t) ∈ projectionFiber R p)) := by
  have hdef := (arcBoundaryCuts_definable A hA).union hR
  obtain ⟨n,c,hc,hm,hmem⟩ := indexed_cuts_of_semialgebraic_relation hCAD hQE P
    (arcBoundaryCuts A ∪ R) hP (hQE.finite_sign_description _ hdef)
    (fun p hp => (arcBoundaryCuts_finite hCell hQE A hA p).union (hfin p hp)) a b ha hb
  exact ⟨n,c,hc,hm,hmem⟩

/-- Local graph correctness on an open arc suffices for the signed locus;
a supplied derivative is not inferred from an isolated graph point. -/
theorem signed_derivative_locus_on_open_arc {ρ : Type*} (G : Set ((ρ ⊕ Fin 2) → ℝ))
    (T : Set ℝ) (p : ρ → ℝ) (f : ℝ → ℝ) (u v x : ℝ) (hx : x ∈ Ioo u v)
    (hrep : ∀ t ∈ Ioo u v, ∀ y : ℝ, Sum.elim p ![t,y] ∈ G ↔ y = f t) :
    x ∈ scalarProjectionFiber (graphDerivativeLocus G T) p ↔
      DifferentiableAt ℝ f x ∧ deriv f x ∈ T := by
  have hlocal : ∀ᶠ t in 𝓝 x, ∀ y : ℝ, Sum.elim p ![t,y] ∈ G ↔ y = f t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hrep t ht
  constructor
  · rintro ⟨m,hm,hmT⟩
    have hd := (graphDerivativeRelation_realize_iff_of_local_graph G p f x (m ()) hlocal).mp hm
    exact ⟨hd.differentiableAt, hd.deriv.symm ▸ hmT⟩
  · rintro ⟨hd,hdT⟩
    exact ⟨fun _ => deriv f x,
      (graphDerivativeRelation_realize_iff_of_local_graph G p f x _ hlocal).mpr hd.hasDerivAt, hdT⟩

#print axioms arcBoundaryCuts_definable
#print axioms arcBoundaryCuts_finite
#print axioms predicate_constant_on_gap
#print axioms indexed_predicate_and_extra_cuts
#print axioms signed_derivative_locus_on_open_arc

end PaperI.RegularCutFamily
