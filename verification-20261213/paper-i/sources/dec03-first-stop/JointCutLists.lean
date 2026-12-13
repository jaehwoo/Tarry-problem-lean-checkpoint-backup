import ArcBoundaryCuts
import IndexedRootCuts

open Set
namespace PaperI.RegularSheetStop
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem merge_cut_lists {X : Type} [MeasurableSpace X] {m n : ℕ}
    (u : Fin (m+2) → X → ℝ) (v : Fin (n+2) → X → ℝ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) :
    ∃ w : Fin ((m+2+n)+2) → X → ℝ, (∀ i, Measurable (w i)) ∧
      (∀ x, Monotone fun i => w i x) ∧ ∀ x s, (∃ i, w i x = s) ↔
        (∃ i, u i x = s) ∨ (∃ i, v i x = s) := by
  classical
  let f := Fin.append u v
  have hf (i : Fin ((m+2)+(n+2))) : Measurable (f i) := by
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · simpa [f] using hu l
    · simpa [f] using hv r
  let w (i : Fin ((m+2)+(n+2))) (x : X) := f (Tuple.sort (fun l => f l x) i) x
  refine ⟨w,RegularCutFamily.measurable_sorted_value f hf,(fun x => Tuple.monotone_sort (fun i => f i x)),?_⟩
  intro x s
  have hr : (∃ i, w i x = s) ↔ ∃ i, f i x = s := by
    constructor
    · exact fun ⟨i,hi⟩ => ⟨_,hi⟩
    · rintro ⟨l,hl⟩
      exact ⟨(Tuple.sort (fun i => f i x)).symm l,by simpa [w] using hl⟩
  refine hr.trans ?_
  constructor
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · exact fun hl => Or.inl ⟨l,by simpa [f] using hl⟩
    · exact fun hr => Or.inr ⟨r,by simpa [f] using hr⟩
  · rintro (⟨l,hl⟩|⟨r,hr⟩)
    · exact ⟨l.castAdd _,by simpa [f] using hl⟩
    · exact ⟨r.natAdd _,by simpa [f] using hr⟩

/-- A single finite Borel cut list for the true root polynomials even if their
coefficient functions depend measurably on specialization strata. -/
theorem indexed_frontiers_and_root_values {ρ I K : Type} [Fintype ρ] [Fintype I] [Fintype K]
    {d : ℕ} (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hQE : PublishedRealSemialgebraicity) (M : ℝ)
    (A : I → Set ((ρ ⊕ Unit) → ℝ)) (hA : ∀ l, HasPolynomialSignDescription (A l))
    (coeff : K → Fin d → (ρ → ℝ) → ℝ) (hm : ∀ l j, Measurable (coeff l j)) :
    ∃ n : ℕ, ∃ cut : Fin (n+2) → (ρ → ℝ) → ℝ, (∀ j, Measurable (cut j)) ∧
      (∀ x, Monotone fun j => cut j x) ∧ ∀ x s,
        (∃ j, cut j x = s) ↔ s = -M ∨ s = M ∨
          (s ∈ Ioo (-M) M ∧ ((∃ i, s ∈ frontier (scalarProjectionFiber (A i) x)) ∨
            ∃ i, ∃ z ∈ (∑ j : Fin d, Polynomial.monomial j.val (coeff i j x : ℂ)).roots, z.re = s)) := by
  obtain ⟨m,u,hu,_,hcuts⟩ := RegularCutFamily.indexed_predicate_and_extra_cuts hCAD hCell hQE
    univ ⟨_, polynomialSignDetermined_univ⟩ A (fun l => hasPolynomialSignDescription_definable (hA l))
    ∅ Set.definable_empty (fun _ _ => finite_empty) (fun _ => -M) (fun _ => M)
    measurable_const measurable_const
  obtain ⟨n,v,hv,_,hroots⟩ := RegularRootCut.indexed_real_part_cuts hCAD hQE coeff hm
    (fun _ => -M) (fun _ => M) measurable_const measurable_const
  obtain ⟨w,hw,hmono,hunion⟩ := merge_cut_lists u v hu hv
  refine ⟨m+2+n,w,hw,hmono,?_⟩
  intro x s
  rw [hunion,hcuts x (mem_univ _),hroots]
  simp only [projectionFiber,mem_empty_iff_false,mem_setOf_eq,or_false]
  tauto

#print axioms merge_cut_lists
#print axioms indexed_frontiers_and_root_values
end PaperI.RegularSheetStop
