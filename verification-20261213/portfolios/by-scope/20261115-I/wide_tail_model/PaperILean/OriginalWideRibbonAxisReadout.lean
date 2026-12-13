import PaperILean.OriginalWideMixedAxes
import PaperILean.OriginalWideRibbonNativeReadout

/-! The prepared mixed derivatives give the actual normalized Taylor
coefficients, with the fixed Taylor factorials. -/

noncomputable section
namespace PaperI.WideRibbon
open Preparation CollarNet MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped BigOperators Matrix

def tangentOfPlane : Plane →L[ℝ] Tangent :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ]

@[simp] theorem tangentOfPlane_apply (p : Plane) : tangentOfPlane p = ![p.1,p.2] := by
  ext i
  fin_cases i <;> rfl

private def horizontalFirstWord (i j : ℕ) (a : Fin (i+j)) : Bool := decide (i ≤ a.val)

private theorem horizontalFirstWord_counts (i j : ℕ) :
    horizontalCount (horizontalFirstWord i j)=i ∧ verticalCount (horizontalFirstWord i j)=j := by
  have he : {a : Fin (i+j) // (horizontalFirstWord i j a)=false} ≃ Fin i :=
    { toFun := fun a => ⟨a.val.val, by
        have h := a.property
        simp [horizontalFirstWord] at h
        omega⟩
      invFun := fun a => ⟨⟨a.val,by omega⟩,by simp [horizontalFirstWord,not_le.mpr a.isLt]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr he
  rw [Fintype.card_subtype,Fintype.card_fin] at h
  change horizontalCount (horizontalFirstWord i j)=i at h
  have ht := axisCounts_total (horizontalFirstWord i j)
  exact ⟨h,by omega⟩

theorem spatialTaylorCoeff_eq_mixedJet {f : Tangent → ℝ} (i j : ℕ)
    (hf : ContDiffAt ℝ (i+j : ℕ) f 0) :
    spatialTaylorCoeff i j f =
      (((i.factorial:ℝ)*(j.factorial:ℝ))⁻¹)*mixedJet (f ∘ tangentOfPlane) i j 0 := by
  let v := horizontalFirstWord i j
  have hC : ContDiffAt ℝ (i+j : ℕ) (f ∘ tangentOfPlane) 0 := by
    have hT : ContDiffAt ℝ (i+j : ℕ) f (tangentOfPlane 0) := by rwa [map_zero]
    exact hT.comp 0 tangentOfPlane.contDiff.contDiffAt
  obtain ⟨hV,hH⟩ := horizontalFirstWord_counts i j
  rw [← axisJet_eq_mixedJet_of_counts rfl hC v hV hH]
  unfold spatialTaylorCoeff axisJet
  have hread := linear_pre_iterated (N:=i+j) (i:=i+j) tangentOfPlane
    (show ContDiffAt ℝ (i+j : ℕ) f (tangentOfPlane 0) by rwa [map_zero]) le_rfl
  rw [hread,map_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 2
  funext a
  by_cases ha : a.val < i
  · have hn : ¬i ≤ a.val := by omega
    simp [v,horizontalFirstWord,spatialSlots,axis,ha,hn,Pi.single_apply]
    funext b
    fin_cases b <;> simp [Pi.single_apply]
  · have hn : i ≤ a.val := by omega
    simp [v,horizontalFirstWord,spatialSlots,axis,ha,hn,Pi.single_apply]
    funext b
    fin_cases b <;> simp [Pi.single_apply]

theorem spatialTaylorCoeff_le_of_mixedJet {f : Tangent → ℝ} (i j : ℕ)
    (hf : ContDiffAt ℝ (i+j : ℕ) f 0) {A : ℝ} (hA : 0 ≤ A)
    (h : |mixedJet (f ∘ tangentOfPlane) i j 0| ≤ A) :
    |spatialTaylorCoeff i j f| ≤ A := by
  rw [spatialTaylorCoeff_eq_mixedJet i j hf,abs_mul,abs_of_nonneg (by positivity)]
  have hI : (1:ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hJ : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hIJ := one_le_mul_of_one_le_of_one_le hI hJ
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (mul_le_of_le_one_left hA (inv_le_one_of_one_le₀ hIJ))

theorem jetCoeff_eq_spatialTaylorCoeff {f : Tangent → ℝ} (e : Fin 2 →₀ ℕ)
    (hf : ContDiffAt ℝ (e 0+e 1 : ℕ) f 0) :
    BinaryExternalJetTransport.jetCoeff e f = spatialTaylorCoeff (e 0) (e 1) f := by
  let n := e 0+e 1
  let Q := tangentTaylorPolynomial n f
  have hlen : (BinaryExternalJetTransport.coordinateDerivativeOrder e).length=n := by
    simp [BinaryExternalJetTransport.coordinateDerivativeOrder,n,Nat.add_comm]
  have hD := tangentTaylorPolynomial_derivative n f hf
    (BinaryExternalJetTransport.coordinateDerivativeOrder e).length hlen.le
  have hjet : BinaryExternalJetTransport.jetCoeff e f =
      BinaryExternalJetTransport.jetCoeff e (fun v => eval v Q) := by
    unfold BinaryExternalJetTransport.jetCoeff
    unfold ftaylorSeries at hD
    rw [hD]
  rw [hjet,BinaryExternalJetTransport.jetCoeff_polynomial]
  have hIdx : e=rowExponent (e 0) (e 1) := by
    ext i
    fin_cases i
    · exact (rowExponent_coordinates _ _).1.symm
    · exact (rowExponent_coordinates _ _).2.symm
  conv_lhs => rw [hIdx]
  exact coeff_tangentTaylorPolynomial n f hf (e 0) (e 1) le_rfl

end PaperI.WideRibbon
