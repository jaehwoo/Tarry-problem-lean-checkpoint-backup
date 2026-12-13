import PaperILean.OriginalFullParentCorePhysicalWindowFormula
import PaperILean.OriginalSubgroupPivots
import PaperILean.PolynomialFiberDegree
import PaperILean.PolynomialSignDefinability

/-! A single original-frame coefficient window, with fixed format before the norm
and pivot thresholds. An H₃ lower bound on the contributing phases suffices. -/
noncomputable section
namespace PaperI.CollarVolume
open Set FirstOrder MvPolynomial
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def matrixEntryPoly (k : ℕ) (K : OriginalHaarSubgroup)
    (i : MonomialIndex k) (j : Fin (originalHaarLieDimPred K+1)) : MvPolynomial (MonomialIndex k) ℝ :=
  let v := originalHaarLieEmbed K (fun j' => if j'=j then 1 else 0)
  linearCoordinatePolynomial (affineFieldCoefficientMap k (upperAffineFieldTranslation v) (upperAffineFieldLinear v)) i

private theorem eval_matrixEntry (k : ℕ) (K : OriginalHaarSubgroup) (F : CoefficientSpace k)
    (i : MonomialIndex k) (j : Fin (originalHaarLieDimPred K+1)) :
    eval F (matrixEntryPoly k K i j) = originalHaarPhysicalOrbitMatrix K F i j := by
  rw [originalHaarPhysicalOrbitMatrix,LinearMap.toMatrix'_apply,matrixEntryPoly,eval_linearCoordinatePolynomial]
  rfl

private abbrev WindowVar (k : ℕ) := (Fin 2) ⊕ MonomialIndex k

private def jointHaarWindow (k : ℕ) (K : OriginalHaarSubgroup) : Set (WindowVar k → ℝ) :=
  {v | coefficientEuclideanNorm (v ∘ Sum.inr) ≤ v (.inl 0) ∧
    v (.inl 1) ≤ originalHaarPhysicalLeastSingularValue K (v ∘ Sum.inr)}

open private PaperI.FullParentCore.polynomial_norm_window_definable
    from PaperILean.OriginalFullParentCorePhysicalWindowFormula in
private theorem joint_window_definable (k : ℕ) (K : OriginalHaarSubgroup) :
    (univ : Set ℝ).Definable Language.ring (jointHaarWindow k K) := by
  let V := WindowVar k
  let M (i : MonomialIndex k) (j : Fin (originalHaarLieDimPred K+1)) : MvPolynomial (V ⊕ Unit) ℝ :=
    rename (fun a : MonomialIndex k => Sum.inl (Sum.inr a)) (matrixEntryPoly k K i j)
  let y : MvPolynomial (V ⊕ Unit) ℝ := X (.inr ())
  let z : Fin (originalHaarLieDimPred K+1) := Fin.last _
  have hd := polynomialSingularValueGraph_definable M y z
  have hb := realPolynomial_le_definable (X (Sum.inl (Sum.inl (1 : Fin 2))) : MvPolynomial (V⊕Unit) ℝ) y
  have hp := realDefinable_exists (hd.inter hb)
  have hNorm := PaperI.FullParentCore.polynomial_norm_window_definable
    (fun a : MonomialIndex k => (X (Sum.inr a): MvPolynomial V ℝ)) (X (.inl 0))
  convert hNorm.inter hp using 1
  ext v
  simp only [jointHaarWindow,mem_setOf_eq,mem_inter_iff,M,y,eval_X,eval_rename,
    Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  let F : CoefficientSpace k := v ∘ Sum.inr
  change (coefficientEuclideanNorm F ≤ v (.inl 0) ∧ v (.inl 1) ≤ originalHaarPhysicalLeastSingularValue K F) ↔
    coordinateL2Norm F ≤ v (.inl 0) ∧ ∃ t : Unit→ℝ, t () =
      descendingSingularValues (fun i j => eval (Sum.elim v t) (M i j)) z ∧ v (.inl 1) ≤ t ()
  have hMat (t : Unit→ℝ) : (fun i j => eval (Sum.elim v t) (M i j)) = originalHaarPhysicalOrbitMatrix K F := by
    ext i j
    rw [show M i j=rename (fun a : MonomialIndex k => Sum.inl (Sum.inr a)) (matrixEntryPoly k K i j) from rfl,eval_rename]
    exact eval_matrixEntry k K F i j
  simp_rw [hMat]
  constructor
  · rintro ⟨hn,hm⟩
    exact ⟨hn,fun _ => originalHaarPhysicalLeastSingularValue K F,rfl,hm⟩
  · rintro ⟨hn,t,ht,hl⟩
    refine ⟨hn,?_⟩
    rwa [ht] at hl

def originalPivotWindow {k : ℕ} (K : OriginalHaarSubgroup) (b q : ℝ) : Set (CoefficientSpace k) :=
  {F | coefficientEuclideanNorm F ≤ b ∧ q ≤ originalHaarPhysicalLeastSingularValue K F}

/-- The atom count and degree bound precede the conditioning thresholds and the
coefficient family. The fiber is the actual joint coefficient/pivot window. -/
theorem uniform_original_pivot_windows (k : ℕ) (K : OriginalHaarSubgroup)
    (hQE : PublishedRealSemialgebraicity) :
    ∃ s D : ℕ, ∀ b q : ℝ, ∃ A : Finset (MvPolynomial (MonomialIndex k) ℝ),
      A.card≤s ∧ (∀ a∈A, a.totalDegree≤D) ∧ PolynomialSignDetermined A (originalPivotWindow K b q) ∧
        MeasurableSet (originalPivotWindow (k:=k) K b q) := by
  obtain ⟨s,D,h⟩ := hasPolynomialSignDescription_uniform_fiber_sign_format (ρ:=Fin 2) (κ:=MonomialIndex k)
    (hQE.finite_sign_description _ (joint_window_definable k K))
  refine ⟨s,D,?_⟩
  intro b q
  obtain ⟨A,hA,hd,hF⟩ := h ![b,q]
  change PolynomialSignDetermined A (originalPivotWindow (k:=k) K b q) at hF
  refine ⟨A,hA,hd,hF,?_⟩
  convert polynomialSignDetermined_borel _ _ hF
  exact BorelSpace.measurable_eq

end PaperI.CollarVolume
