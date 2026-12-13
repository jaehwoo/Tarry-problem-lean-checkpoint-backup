import PaperILean.VerticalRibbonGraphRestoration
import PaperILean.OriginalWideActualQuadratic

noncomputable section
namespace PaperI.VerticalRibbon

open MvPolynomial Matrix NullSlice OrderMIncidence OrderMSlice WideRibbon
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Matrix

private theorem shearCoordinates_scalar (P : SeedPolynomial) :
    shearCoordinates P = wideActualShear (fun t => eval (fun _ : Fin 1 => t) P) := by
  funext v
  have h : eval v (liftVertical P) = eval (fun _ : Fin 1 => v 1) P := by
    unfold liftVertical
    rw [eval_rename]
    congr 1
  simp only [shearCoordinates,wideActualShear,h]

private theorem wideActualShear_add (f g : ℝ → ℝ) (v : Tangent) :
    wideActualShear (fun t => f t+g t) v = wideActualShear f (wideActualShear g v) := by
  funext i
  fin_cases i
  · change v 0 + (f (v 1) + g (v 1)) = v 0 + g (v 1) + f (v 1)
    rw [add_comm (f (v 1)),← add_assoc]
  · rfl

private theorem shearCoordinates_add (P Q : SeedPolynomial) (v : Tangent) :
    shearCoordinates (P+Q) v = shearCoordinates P (shearCoordinates Q v) := by
  simp only [shearCoordinates_scalar,map_add]
  exact wideActualShear_add _ _ v

theorem verticalWeightedRestoration_readout {D : ℕ} (hD : 6≤D)
    (A N : SeedPolynomial) (hA : coeff 0 A=0)
    (hN : ∀ t : Fin 1 →₀ ℕ, t 0<2 → coeff t N=0)
    (c : Tangent → ℝ) (hc : ContDiffAt ℝ (2*D : ℕ) c 0) :
    (verticalLowerMatrix A * verticalWeightedNonlinearMatrix N) *ᵥ
        graphTaylorReadout (w:=true) (D:=D) (c ∘ verticalCoordinates (A+N)) =
      fun r => if restoreVerticalLowerRow r then
        spatialTaylorCoeff r.val.val.2.2 r.val.val.2.1 c
      else graphTaylorReadout (c ∘ verticalCoordinates A) r := by
  have hComp : c ∘ verticalCoordinates (A+N) = (c ∘ shearCoordinates A) ∘ verticalCoordinates N := by
    funext v
    exact congrArg c (shearCoordinates_add A N (swapAxes v))
  have hSmooth : ContDiffAt ℝ (2*D : ℕ) (c ∘ shearCoordinates A) 0 :=
    (show ContDiffAt ℝ (2*D : ℕ) c (shearCoordinates A 0) by
      rwa [shearCoordinates_center A hA]).comp 0 (shearCoordinates_contDiff A _).contDiffAt
  rw [← Matrix.mulVec_mulVec,hComp,verticalWeightedNonlinearMatrix_readout hD N hN _ hSmooth]
  exact verticalLowerMatrix_readout hD A hA c hc

private theorem physicalRowOrder (i : Fin 4) :
    nullGraphExponent i 0 + nullGraphExponent i 1 ≤ 2 := by
  fin_cases i <;> simp [nullGraphExponent,OrderMSlice.Chart.yOrders,OrderMSlice.Chart.zOrders,
    (rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2]

def verticalPhysicalGraphRow (w : Bool) (D : ℕ) (hD : 6≤D) (i : Fin 4) : GraphRows w D :=
  let e := nullGraphExponent i
  ⟨⟨(1,e 1,e 0),Or.inr (Or.inr (Or.inl ⟨rfl,
    graphBound_of_total hD w (((Nat.add_comm _ _).le.trans (physicalRowOrder i)).trans
      (by omega))⟩))⟩,rfl⟩

@[simp] theorem verticalPhysicalGraphRow_exponent {w : Bool} {D : ℕ} (hD : 6≤D) (i : Fin 4) :
    verticalGraphIndex (verticalPhysicalGraphRow w D hD i) = nullGraphExponent i :=
  rowExponent_expand _

def verticalPhysicalGraphRows (w : Bool) (D : ℕ) (hD : 6≤D) : Fin 4 ↪ GraphRows w D :=
  ⟨verticalPhysicalGraphRow w D hD,fun i j h => nullGraphExponent_injective (by
    simpa only [verticalPhysicalGraphRow_exponent] using congrArg verticalGraphIndex h)⟩

theorem verticalPhysicalGraphRow_restored {w : Bool} {D : ℕ} (hD : 6≤D) (i : Fin 4) :
    restoreVerticalLowerRow (verticalPhysicalGraphRow w D hD i) = true := by
  unfold restoreVerticalLowerRow
  rw [verticalPhysicalGraphRow_exponent]
  exact decide_eq_true ((physicalRowOrder i).trans (by omega))

theorem verticalPhysicalGraphRow_value {k D : ℕ} {w : Bool} (hD : 6≤D)
    (Γ : CoefficientSpace k × Tangent → ℝ) (F : CoefficientSpace k) (i : Fin 4)
    (hΓ : ContDiffAt ℝ 2 (fun v => Γ (F,v)) 0) :
    let a := verticalPhysicalGraphRow w D hD i
    spatialTaylorCoeff a.val.val.2.2 a.val.val.2.1 (fun v => Γ (F,v)) = fourGraphRows Γ F i := by
  have h := coeff_tangentTaylorPolynomial 2 (fun v => Γ (F,v)) hΓ
    (nullGraphExponent i 0) (nullGraphExponent i 1) (physicalRowOrder i)
  rw [rowExponent_expand] at h
  exact h.symm

def verticalOutputChange {k D : ℕ} {w : Bool} (hD : 6≤D) (r : Fin 4 ↪ MonomialIndex k)
    (j : GraphRows w D ↪ MonomialIndex k) (A : Matrix (GraphRows w D) (GraphRows w D) ℝ) :
    CoefficientSpace k →L[ℝ] CoefficientSpace k :=
  (reorderOutput r ((verticalPhysicalGraphRows w D hD).trans j)).toContinuousLinearMap.comp
    (changeGraphOutput j A)

theorem verticalOutputChange_abs_det {k D : ℕ} {w : Bool} (hD : 6≤D)
    (r : Fin 4 ↪ MonomialIndex k) (j : GraphRows w D ↪ MonomialIndex k)
    (A : Matrix (GraphRows w D) (GraphRows w D) ℝ) (hA : A.det=1) :
    |(verticalOutputChange hD r j A).det| = 1 := by
  change |LinearMap.det ((reorderOutput r ((verticalPhysicalGraphRows w D hD).trans j)).toLinearEquiv.toLinearMap.comp
    (changeGraphOutput j A).toLinearMap)| = 1
  rw [LinearMap.det_comp,abs_mul]
  change |(reorderOutput r ((verticalPhysicalGraphRows w D hD).trans j)).toContinuousLinearMap.det| *
    |(changeGraphOutput j A).det| = 1
  rw [reorderOutput_abs_det,changeGraphOutput_det,hA,abs_one,one_mul]

theorem verticalOutputChange_four_rows {k D : ℕ} {w : Bool} (hD : 6≤D)
    (r : Fin 4 ↪ MonomialIndex k) (j : GraphRows w D ↪ MonomialIndex k)
    (A : Matrix (GraphRows w D) (GraphRows w D) ℝ)
    (Γ : CoefficientSpace k × Tangent → ℝ) (F Y : CoefficientSpace k)
    (hΓ : ContDiffAt ℝ 2 (fun v => Γ (F,v)) 0)
    (hRead : ∀ a : GraphRows w D, restoreVerticalLowerRow a = true →
      (A *ᵥ fun t => Y (j t)) a = spatialTaylorCoeff a.val.val.2.2 a.val.val.2.1 (fun v => Γ (F,v))) :
    (splitCoefficients r (verticalOutputChange hD r j A Y)).2 = fourGraphRows Γ F := by
  funext i
  let s := (verticalPhysicalGraphRows w D hD).trans j
  change (splitCoefficients r (reorderOutput r s (changeGraphOutput j A Y))).2 i = _
  rw [reorderOutput_readNormal]
  change (changeGraphOutput j A Y) (j (verticalPhysicalGraphRow w D hD i)) = _
  rw [changeGraphOutput_readGraph j]
  exact (hRead _ (verticalPhysicalGraphRow_restored hD i)).trans
    (verticalPhysicalGraphRow_value (w:=w) hD Γ F i hΓ)

end PaperI.VerticalRibbon
