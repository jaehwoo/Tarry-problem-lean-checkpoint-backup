import PaperILean.CommonNullFamily

/-! The complete original phase space is unchanged. Only the original
indices actually admitted to the selected branch are assigned per phase. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands

noncomputable section

theorem original_active_index_partition
    {k : ℕ} {σ ι : Type} [Finite σ] [DecidableEq ι]
    (F : OriginalNullFamily k σ) {P δ M T Λ U B : ℝ}
    {ratePow compPow Cf normPow rPow aPow fPow packPow : ℕ}
    {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (X : OriginalNullModelInput F P δ M T Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed)
    (Q : CertificateBandTemplate (NullScalarParameters k σ ⊕ Unit))
    (identity : ∀ p q,q∈F.A p ↔ ∃! j, q∈Q.toJointBandTemplate.piece (Sum.elim p (fun _ : Unit => T)) j) :
    ∃ piece : (NullScalarParameters k σ → ℝ) → Fin Q.count → Finset ι,
      (∀ p i,i∈X.active p ↔ ∃! j,i∈piece p j) ∧
      (∀ i j,MeasurableSet {p | i∈piece p j}) ∧
      (∀ p j,piece p j⊆X.active p) ∧
      (∀ p j i,i∈piece p j → rep p i∈CorridorBands.planeFiber (actualBandFamily Q T j) p) ∧
      (∀ p j, piece p j = @Finset.filter ι
        (fun i => FirstEligible Fin.val (fun (q : NullScalarParameters k σ → ℝ) i j =>
          i∈X.active q ∧ rep q i∈CorridorBands.planeFiber (actualBandFamily Q T j) q) p i j)
        (Classical.decPred _) labels) ∧
      ∀ p (scale : Fin Q.count → NullScale) (η : ℝ),0<η →
        (∑ j ∈ Finset.univ.filter (fun j => (piece p j).Nonempty), (scale j).S ^ (-η))≤Q.count := by
  classical
  let cut (p : NullScalarParameters k σ → ℝ) := Sum.elim p (fun _ : Unit => T)
  let repr (p : (NullScalarParameters k σ ⊕ Unit) → ℝ) := rep (p ∘ Sum.inl)
  let eligible (p : (NullScalarParameters k σ ⊕ Unit) → ℝ) (i : ι) (_ : Fin Q.count) := i∈X.active (p ∘ Sum.inl)
  let piece (p : NullScalarParameters k σ → ℝ) (j : Fin Q.count) :=
    originalPieces Q.toJointBandTemplate labels repr eligible (cut p) j
  have hProj : Measurable (fun p : (NullScalarParameters k σ ⊕ Unit) → ℝ => p ∘ Sum.inl) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (Sum.inl a)
  have hCut : Measurable cut := by
    apply measurable_pi_lambda
    rintro (a | a)
    · exact measurable_pi_apply a
    · exact measurable_const
  have hRep' (i : ι) : Measurable (fun p => repr p i) := (X.rep_measurable i).comp hProj
  have hEl (i : ι) (j : Fin Q.count) : MeasurableSet {p | eligible p i j} := hProj (X.active_borel i)
  have hMem (p : NullScalarParameters k σ → ℝ) (j : Fin Q.count) (i : ι) :
      i∈piece p j ↔ i∈labels ∧
        FirstEligible Fin.val (fun (q : (NullScalarParameters k σ ⊕ Unit) → ℝ) i j =>
          eligible q i j ∧ repr q i∈Q.toJointBandTemplate.piece q j) (cut p) i j := Finset.mem_filter
  refine ⟨piece,?_,?_,?_,?_,?_,?_⟩
  · intro p i
    constructor
    · intro hi
      have hA := ((X.active_exact p i).mp hi).2.2
      obtain ⟨j,hj,_⟩ := (identity p (rep p i)).mp hA
      have hp : ∃ j,eligible (cut p) i j ∧ repr (cut p) i∈Q.toJointBandTemplate.piece (cut p) j :=
        ⟨j,hi,hj⟩
      obtain ⟨u,hu⟩ := firstEligible_exists (eligible :=
        fun q i j => eligible q i j ∧ repr q i∈Q.toJointBandTemplate.piece q j) Fin.val hp
      refine ⟨u,(hMem ..).mpr ⟨X.active_subset p hi,hu⟩,?_⟩
      exact fun j hj => firstEligible_unique Fin.val_injective ((hMem p j i).mp hj).2 hu
    · rintro ⟨j,hj,_⟩
      exact ((hMem p j i).mp hj).2.1.1
  · intro i j
    exact hCut (originalPieces_borel Q.toJointBandTemplate labels repr eligible hRep' hEl i j)
  · intro p j i hi
    exact ((hMem p j i).mp hi).2.1.1
  · intro p j i hi
    rw [actualBandFamily_fiber]
    exact ((hMem p j i).mp hi).2.1.2
  · intro p j
    ext i
    simp only [piece,originalPieces,Finset.mem_filter,FirstEligible,repr,eligible,cut,Sum.elim_comp_inl,
      actualBandFamily_fiber]
  · intro p scale η hη
    exact activePieces_weight Q.toJointBandTemplate labels repr eligible (cut p) scale hη

end

end PaperI.CommonNullAssignment
