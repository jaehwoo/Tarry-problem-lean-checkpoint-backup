import PaperILean.OriginalGaussPlanarAssembly
import PaperILean.FiniteDefinableSelection

/-! Glue a finite preannounced chart catalogue by the first eligible tag.
Each fixed source label is counted in exactly one piece. -/
noncomputable section
namespace PaperI
open Set

theorem originalGauss_first_chart_is_borel_assignment {Ω ι : Type*} [MeasurableSpace Ω]
    {J : ℕ} (eligible : Ω → ι → Fin J → Prop) (active : Ω → ι → Prop)
    (hB : ∀ j i, MeasurableSet {ω | eligible ω j i})
    (hEx : ∀ ω j, active ω j → ∃ i, eligible ω j i) :
    ∃ A : Ω → ι → Fin J → Prop,
      (∀ j i, MeasurableSet {ω | A ω j i}) ∧
      (∀ ω j i, A ω j i → eligible ω j i) ∧
      ∀ ω j, active ω j → ∃! i, A ω j i := by
  let D (j : ι) (i : Fin J) : Set Ω := {ω | eligible ω j i}
  let A (ω : Ω) (j : ι) (i : Fin J) := ω ∈ firstFiniteEligible (D j) Fin.val i
  refine ⟨A,?_,fun _ _ _ h => h.1,?_⟩
  · intro j i
    change MeasurableSet (firstFiniteEligible (D j) Fin.val i)
    have h (t : Fin J) : MeasurableSet {ω : Ω | t.val < i.val → ω ∉ D j t} := by
      by_cases hti : t.val < i.val
      · simpa only [hti,true_implies] using (hB j t).compl
      · simp only [hti,false_implies,setOf_true,MeasurableSet.univ]
    change MeasurableSet (D j i ∩ {ω | ∀ t, t.val < i.val → ω ∉ D j t})
    refine (hB j i).inter ?_
    convert MeasurableSet.iInter h using 1
    ext ω
    simp only [mem_setOf_eq,mem_iInter]
  · intro ω j ha
    obtain ⟨i,hi⟩ := firstFiniteEligible_exists (D j) Fin.val (hEx ω j ha)
    exact ⟨i,hi,fun _ h => firstFiniteEligible_unique Fin.val_injective h hi⟩

theorem originalGauss_first_chart_and_piece_unique {Ω ι : Type*} {J : ℕ}
    (Astr : Ω → ι → Fin J → Prop) (active : Ω → ι → Prop)
    (Piece : Fin J → Type*)
    (P : (i : Fin J) → Ω → ι → Piece i → Prop)
    (hAstr : ∀ ω j, active ω j → ∃! i, Astr ω j i)
    (hP : ∀ i ω j, Astr ω j i ↔ ∃! p, P i ω j p)
    (hP' : ∀ i ω j p, P i ω j p → Astr ω j i) :
    ∀ ω j, active ω j → ∃! q : (i : Fin J) × Piece i, P q.1 ω j q.2 := by
  intro ω j ha
  obtain ⟨i,hi,hui⟩ := hAstr ω j ha
  obtain ⟨p,hp,hup⟩ := (hP i ω j).mp hi
  refine ⟨⟨i,p⟩,hp,?_⟩
  rintro ⟨l,q⟩ hq
  obtain rfl := hui l (hP' l ω j q hq)
  obtain rfl := hup q hq
  rfl

theorem originalGauss_finite_tag_count {J : ℕ} {ι : Fin J → Type*}
    (A : ∀ i, Set (ι i)) (hA : ∀ i, (A i).Finite) (U : ℝ)
    (hU : ∀ i, ((A i).ncard : ℝ) ≤ U) :
    (↑(Set.ncard {q : (i : Fin J) × ι i | q.2 ∈ A q.1}) : ℝ) ≤ J * U := by
  classical
  let e : {q : (i : Fin J) × ι i // q.2 ∈ A q.1} ≃ ((i : Fin J) × A i) := {
    toFun q := ⟨q.val.1,⟨q.val.2,q.property⟩⟩
    invFun q := ⟨⟨q.1,q.2.val⟩,q.2.property⟩
    left_inv q := by cases q; rfl
    right_inv q := by cases q; rfl }
  letI (i : Fin J) : Fintype (A i) := (hA i).fintype
  have hCount : Set.ncard {q : (i : Fin J) × ι i | q.2 ∈ A q.1} = ∑ i : Fin J, (A i).ncard := by
    change Nat.card {q : (i : Fin J) × ι i // q.2 ∈ A q.1} = _
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    change Fintype.card (A i) = Nat.card (A i)
    rw [Nat.card_eq_fintype_card]
  rw [hCount]
  push_cast
  calc
    _ ≤ ∑ _ : Fin J, U := Finset.sum_le_sum fun i _ => hU i
    _ = _ := by simp

end PaperI
