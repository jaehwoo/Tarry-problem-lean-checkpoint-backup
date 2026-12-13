import PaperILean.RankEntryRelativeUnitCover
import PaperILean.OriginalGaussFiniteAssignment

/-! Give the finite local normal-coordinate cover actual measurable chart
labels, with a single fixed ordering for all original inputs. -/

noncomputable section
namespace PaperI.RankEntrySelection

open Set FullParentCore RankEntryModelShift

def relativeUnitChart (c g : Fin 6 → ℝ) : Prop :=
  ‖relativeFrame c g‖ < 1 ∧ ‖originalUpperAffineInv (relativeFrame c g)‖ < 1

private theorem relativeFrame_continuous_at_anchor (c : Fin 6 → ℝ) :
    Continuous (fun g => relativeFrame c g) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [relativeFrame, originalUpperAffineComp] <;> fun_prop

private theorem upperInverse_continuous : Continuous originalUpperAffineInv := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [originalUpperAffineInv] <;> fun_prop

theorem relativeUnitChart_measurable {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin 6 → ℝ} (hg : Measurable g) (c : Fin 6 → ℝ) :
    MeasurableSet {x | relativeUnitChart c (g x)} := by
  have h := (relativeFrame_continuous_at_anchor c).measurable.comp hg
  have hi := upperInverse_continuous.measurable.comp h
  exact (measurableSet_lt h.norm measurable_const).inter (measurableSet_lt hi.norm measurable_const)

theorem normalFrame_first_relativeChart_borel {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin 6 → ℝ} (hg : Measurable g) (H : ℝ)
    (hcover : ∀ x, ∃ c ∈ normalFrameUnitCover H, relativeUnitChart c (g x)) :
    ∃ (c : Fin (normalFrameUnitCover H).card → (Fin 6 → ℝ))
      (A : Ω → Fin (normalFrameUnitCover H).card → Prop),
      (∀ i, c i ∈ normalFrameUnitCover H) ∧
      (∀ i, MeasurableSet {x | A x i}) ∧
      (∀ x i, A x i ↔ relativeUnitChart (c i) (g x) ∧
        ∀ j < i, ¬ relativeUnitChart (c j) (g x)) ∧
      ∀ x, ∃! i, A x i := by
  classical
  let C := normalFrameUnitCover H
  let e := (Finset.equivFin C).symm
  let c : Fin C.card → (Fin 6 → ℝ) := fun i => (e i).val
  let D (i : Fin C.card) : Set Ω := {x | relativeUnitChart (c i) (g x)}
  let A (x : Ω) (i : Fin C.card) := x ∈ firstFiniteEligible D Fin.val i
  refine ⟨c,A,fun i => (e i).property,?_,?_,?_⟩
  · intro i
    change MeasurableSet (D i ∩ {x | ∀ j : Fin C.card, j.val < i.val → x ∉ D j})
    have h (j : Fin C.card) : MeasurableSet {x : Ω | j.val < i.val → x ∉ D j} := by
      by_cases hj : j.val < i.val
      · simpa only [hj,true_implies] using (relativeUnitChart_measurable hg (c j)).compl
      · simp only [hj,false_implies,setOf_true,MeasurableSet.univ]
    refine (relativeUnitChart_measurable hg (c i)).inter ?_
    convert MeasurableSet.iInter h using 1
    ext x
    simp only [mem_setOf_eq,mem_iInter]
  · intro x i
    rfl
  · intro x
    obtain ⟨a, ha, hab⟩ := hcover x
    let j := e.symm ⟨a,ha⟩
    have hj : x ∈ D j := by simpa [c,j,D] using hab
    obtain ⟨i,hi⟩ := firstFiniteEligible_exists D Fin.val ⟨j,hj⟩
    exact ⟨i,hi,fun _ h => firstFiniteEligible_unique Fin.val_injective h hi⟩

end PaperI.RankEntrySelection
