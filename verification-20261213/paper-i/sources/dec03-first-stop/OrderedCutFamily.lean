import PaperILean.CylindricalFiniteGraphCover
import Mathlib.Data.Fin.Tuple.Sort

open Set

noncomputable section
namespace PaperI.RegularCutFamily

/-- Sorted values of a finite family remain measurable, including at ties. -/
theorem measurable_sorted_value {X : Type*} [MeasurableSpace X] {n : ℕ}
    (v : Fin n → X → ℝ) (hv : ∀ i, Measurable (v i)) (j : Fin n) :
    Measurable (fun x => (fun i => v i x) (Tuple.sort (fun i => v i x) j)) := by
  classical
  intro B hB
  let U (σ : Equiv.Perm (Fin n)) : Set X := {x | Monotone ((fun i => v i x) ∘ σ)}
  have hU (σ : Equiv.Perm (Fin n)) : MeasurableSet (U σ) := by
    have hEq : U σ = ⋂ (i : Fin n) (k : Fin n) (_ : i ≤ k),
        {x | v (σ i) x ≤ v (σ k) x} := by
      ext x
      simp only [U, mem_setOf_eq, mem_iInter]
      exact ⟨fun h i k hle => h hle, fun h i k hle => h i k hle⟩
    rw [hEq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => measurableSet_le (hv _) (hv _)
  have hEq : (fun x => (fun i => v i x) (Tuple.sort (fun i => v i x) j)) ⁻¹' B =
      ⋃ σ : Equiv.Perm (Fin n), U σ ∩ v (σ j) ⁻¹' B := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · intro h
      exact ⟨_, Tuple.monotone_sort _, h⟩
    · rintro ⟨σ, hσ, h⟩
      have he : v (σ j) x = v (Tuple.sort (fun i => v i x) j) x :=
        congrFun (Tuple.unique_monotone hσ (Tuple.monotone_sort _)) j
      rw [← he]
      exact h
  rw [hEq]
  exact MeasurableSet.iUnion fun σ => (hU σ).inter (hv _ hB)

/-- Parameters and the relation are in polynomial-sign coordinates. The output is
a fixed finite nondecreasing Borel list containing precisely the endpoints and all
cut values in the open arc. Repeated values are allowed and represent empty gaps. -/
theorem indexed_cuts_of_semialgebraic_relation
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hQE : PublishedRealSemialgebraicity)
    {ρ : Type} [Fintype ρ] (P : Set (ρ → ℝ)) (R : Set (ρ ⊕ Fin 1 → ℝ))
    (hP : HasPolynomialSignDescription P) (hR : HasPolynomialSignDescription R)
    (hfin : ∀ p ∈ P, (projectionFiber R p).Finite)
    (a b : (ρ → ℝ) → ℝ) (ha : Measurable a) (hb : Measurable b) :
    ∃ n : ℕ, ∃ c : Fin (n+2) → (ρ → ℝ) → ℝ,
      (∀ j, Measurable (c j)) ∧ (∀ p, Monotone (fun j => c j p)) ∧
      ∀ p ∈ P, ∀ t, (∃ j, c j p = t) ↔
        t = a p ∨ t = b p ∨ (t ∈ Ioo (a p) (b p) ∧ (fun _ : Fin 1 => t) ∈ projectionFiber R p) := by
  classical
  obtain ⟨C⟩ := published_cylindrical_finite_graph_cover hCAD hQE 1 P R hP hR hfin
  let extVal (i : Fin C.count) : (ρ → ℝ) → ℝ := fun p =>
    if p ∈ C.domain i then C.sectionMap i p 0 else a p
  have hext (i : Fin C.count) : Measurable (extVal i) := by
    apply measurable_of_restrict_of_restrict_compl (C.domain_measurable i)
    · have H := (measurable_pi_apply (a := 0)).comp (C.section_measurable i)
      simpa [extVal, Set.restrict, Subtype.property] using H
    · have H := ha.comp (measurable_subtype_coe (p := fun p => p ∈ (C.domain i)ᶜ))
      simpa [extVal, Set.restrict, Set.mem_compl_iff, Subtype.property] using H
  let val (i : Fin C.count) : (ρ → ℝ) → ℝ := fun p =>
    if a p < extVal i p ∧ extVal i p < b p then extVal i p else a p
  have hval (i : Fin C.count) : Measurable (val i) :=
    Measurable.ite ((measurableSet_lt ha (hext i)).inter (measurableSet_lt (hext i) hb))
      (hext i) ha
  let u : Fin (C.count+2) → (ρ → ℝ) → ℝ := Fin.cons a (Fin.cons b val)
  have hu (j : Fin (C.count+2)) : Measurable (u j) := by
    refine Fin.cases ha (fun j => ?_) j
    exact Fin.cases hb (fun i => hval i) j
  let c (j : Fin (C.count+2)) (p : ρ → ℝ) := u (Tuple.sort (fun i => u i p) j) p
  refine ⟨C.count, c, measurable_sorted_value u hu, (fun p => Tuple.monotone_sort (fun i => u i p)), ?_⟩
  intro p hp t
  have range_eq : (∃ j, c j p = t) ↔ ∃ i, u i p = t := by
    constructor
    · exact fun ⟨j, hj⟩ => ⟨_, hj⟩
    · rintro ⟨i, hi⟩
      exact ⟨(Tuple.sort (fun j => u j p)).symm i, by simpa [c] using hi⟩
  rw [range_eq]
  simp only [u, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro (h | h | ⟨i, hi⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · by_cases ht : a p < extVal i p ∧ extVal i p < b p
      · have he : extVal i p = t := by simpa [val, ht] using hi
        have hd : p ∈ C.domain i := by
          by_contra hn
          simpa [extVal, hn] using ht.1
        refine Or.inr (Or.inr ⟨he ▸ ht, (C.cover p hp _).mpr ⟨i, hd, ?_⟩⟩)
        ext j
        have hj : j = 0 := Subsingleton.elim _ _
        simpa [hj, extVal, hd] using he.symm
      · exact Or.inl (by simpa [val, ht] using hi.symm)
  · rintro (h | h | ⟨ht, hmem⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · obtain ⟨i, hd, he⟩ := (C.cover p hp _).mp hmem
      have hc : extVal i p = t := by simpa [extVal, hd] using (congrFun he 0).symm
      exact Or.inr (Or.inr ⟨i, by simp [val, hc, ht.1, ht.2]⟩)

/-- Distinct consecutive values of the sorted list partition its span after removing
the cut points. Duplicate sections, including padding on inactive domains, cause no ambiguity. -/
theorem unique_gap_iff {n : ℕ} (c : Fin (n+1) → ℝ) (hc : Monotone c) (t : ℝ) :
    (∃! i : Fin n, t ∈ Ioo (c i.castSucc) (c i.succ)) ↔
      (∃ j, c j < t) ∧ (∃ j, t < c j) ∧ ∀ j, t ≠ c j := by
  classical
  constructor
  · rintro ⟨i, hi, _⟩
    refine ⟨⟨_, hi.1⟩, ⟨_, hi.2⟩, fun j => ?_⟩
    by_cases hj : j ≤ i.castSucc
    · exact ((hc hj).trans_lt hi.1).ne'
    · have h : i.succ ≤ j := by
        change i.val + 1 ≤ j.val
        have := not_le.mp hj
        exact this
      exact (hi.2.trans_le (hc h)).ne
  · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩, hne⟩
    let S := Finset.univ.filter (fun j => c j < t)
    have hS (j : Fin (n+1)) : j ∈ S ↔ c j < t := by simp [S]
    have hn : S.Nonempty := ⟨j, (hS j).mpr hj⟩
    let m := S.max' hn
    have hm : c m < t := (hS _).mp (S.max'_mem hn)
    have hnlast : m ≠ Fin.last n := by
      rintro h
      exact (not_lt_of_ge (hc (Fin.le_last k))) (by simpa [h] using hm.trans hk)
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hnlast
    have hright : t < c i.succ := by
      by_contra h
      have hs : c i.succ < t := lt_of_le_of_ne (not_lt.mp h) (Ne.symm (hne _))
      have hle : i.succ ≤ m := S.le_max' _ ((hS _).mpr hs)
      rw [← hi] at hle
      exact (not_le_of_gt (Fin.castSucc_lt_succ i)) hle
    refine ⟨i, ⟨hi ▸ hm, hright⟩, ?_⟩
    intro l hl
    rcases lt_trichotomy l i with h | h | h
    · have hle : l.succ ≤ i.castSucc := h
      exact False.elim (not_lt_of_ge (hc hle) ((show c i.castSucc < t by simpa [hi] using hm).trans hl.2))
    · exact h
    · have hle : i.succ ≤ l.castSucc := h
      exact False.elim (not_lt_of_ge (hc hle) (hright.trans' hl.1))

/-- The parameter domain of every nonempty gap is Borel. -/
theorem measurable_active_gap {X : Type*} [MeasurableSpace X] {n : ℕ}
    (c : Fin (n+1) → X → ℝ) (hc : ∀ j, Measurable (c j)) (i : Fin n) :
    MeasurableSet {p | c i.castSucc p < c i.succ p} :=
  measurableSet_lt (hc _) (hc _)

#print axioms measurable_sorted_value
#print axioms indexed_cuts_of_semialgebraic_relation
#print axioms unique_gap_iff
#print axioms measurable_active_gap

end PaperI.RegularCutFamily
