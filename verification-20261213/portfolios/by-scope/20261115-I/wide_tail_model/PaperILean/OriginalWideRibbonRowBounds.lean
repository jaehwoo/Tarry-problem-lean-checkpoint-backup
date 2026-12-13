import PaperILean.OriginalWideRibbonAxisReadout
import PaperILean.OriginalWideNativeRowWidths
import PaperILean.OriginalWideCurvatureReadout
import PaperILean.OriginalWideRibbonNativeDeterminant

/-! The mixed prepared widths read the exact three native row types.
The slope sample and the row boxes hold the same polynomial seed fixed. -/

noncomputable section
namespace PaperI.WideRibbon
open Preparation CollarNet NullSlice MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Matrix

theorem fixedSeed_plane_readout (P : SeedPolynomial) :
    shearCoordinates P ∘ tangentOfPlane =
      tangentOfPlane ∘ shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P) := by
  funext u i
  have h : eval (tangentOfPlane u) (liftVertical P) = eval (fun _ : Fin 1 => u.2) P := by
    unfold liftVertical
    rw [eval_rename]
    congr 1
  have h : eval ![u.1,u.2] (liftVertical P) = eval (fun _ : Fin 1 => u.2) P := by
    rw [← tangentOfPlane_apply]
    exact h
  fin_cases i <;> simp [Function.comp_apply,shearCoordinates,shear,h]

theorem actual_bounded_native_width {f : Tangent → ℝ} {P : SeedPolynomial} (i j : ℕ)
    (hf : ContDiffAt ℝ (i+j : ℕ) (f ∘ shearCoordinates P) 0)
    {w H K : ℝ} (hw : 0<w) (hH : 0<H) (hK : 0 ≤ K)
    (h : |mixedJet ((f ∘ tangentOfPlane) ∘ shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P))
      i j 0| * (w^i*H^j) ≤ K) :
    |spatialTaylorCoeff i j (f ∘ shearCoordinates P)| ≤ K*boundedNativeWidth w H i j := by
  have he : (f ∘ shearCoordinates P) ∘ tangentOfPlane =
      (f ∘ tangentOfPlane) ∘ shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P) := by
    rw [Function.comp_assoc,fixedSeed_plane_readout,← Function.comp_assoc]
  apply spatialTaylorCoeff_le_of_mixedJet i j hf (by unfold boundedNativeWidth; positivity)
  rw [he]
  have hp : 0<w^i*H^j := by positivity
  have hh := (le_div_iff₀ hp).mpr h
  convert hh using 1
  unfold boundedNativeWidth
  rw [Real.rpow_neg hw.le,Real.rpow_neg hH.le,Real.rpow_natCast,Real.rpow_natCast,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual_parent_native_width {f : Tangent → ℝ} {P : SeedPolynomial} (i j : ℕ)
    (hf : ContDiffAt ℝ (i+j : ℕ) (f ∘ shearCoordinates P) 0)
    {w H K : ℝ} (hw : 0<w) (hH : 0<H) (hK : 0 ≤ K)
    (h : |mixedJet ((f ∘ tangentOfPlane) ∘ shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P))
      i j 0| * (w^i*H^j) ≤ K*w*(if i=0 then H else 1)) :
    |spatialTaylorCoeff i j (f ∘ shearCoordinates P)| ≤ K*parentNativeWidth w H i j := by
  have hK' : 0 ≤ K*w*(if i=0 then H else 1) := by positivity
  have hh := actual_bounded_native_width i j hf hw hH hK' h
  convert hh using 1
  unfold boundedNativeWidth parentNativeWidth
  rw [Real.rpow_add hw,Real.rpow_one,Real.rpow_add hH]
  by_cases hz : i=0
  · simp [hz,Real.rpow_one]
    ring
  · simp [hz]
    ring

theorem original_curved_graph_width {c : Tangent → ℝ} {P : SeedPolynomial} {i j : ℕ}
    (hi : 2 ≤ i)
    (hc : ContDiffAt ℝ (i+j : ℕ) (c ∘ shearCoordinates P) 0)
    {w H K : ℝ} (hw : 0<w) (hH : 0<H) (hK : 0 ≤ K)
    (h : |mixedJet ((horizontalJet (c ∘ tangentOfPlane) 2) ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P)) (i-2) j 0| * (w^(i-2)*H^j) ≤ K) :
    |spatialTaylorCoeff i j (c ∘ shearCoordinates P)| ≤ K*graphNativeWidth w H i j := by
  have hOld : (c ∘ shearCoordinates P) ∘ tangentOfPlane =
      (c ∘ tangentOfPlane) ∘ shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P) := by
    rw [Function.comp_assoc,fixedSeed_plane_readout,← Function.comp_assoc]
  have he : mixedJet ((c ∘ shearCoordinates P) ∘ tangentOfPlane) i j 0 =
      mixedJet (horizontalJet (c ∘ tangentOfPlane) 2 ∘
        shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P)) (i-2) j 0 := by
    rw [hOld]
    have hHoid := mixedJet_shear_curvature (c ∘ tangentOfPlane)
      (fun z : ℝ => eval (fun _ : Fin 1 => z) P) (i-2) j
    rw [Nat.sub_add_cancel hi] at hHoid
    exact congrFun hHoid 0
  apply spatialTaylorCoeff_le_of_mixedJet i j hc (by unfold graphNativeWidth; positivity)
  rw [he]
  have hp : 0<w^(i-2)*H^j := by positivity
  have hh := (le_div_iff₀ hp).mpr h
  convert hh using 1
  unfold graphNativeWidth
  rw [if_neg (by omega),show 2-(i:ℝ) = -((i-2:ℕ):ℝ) by rw [Nat.cast_sub hi]; ring,
    Real.rpow_neg hw.le,Real.rpow_neg hH.le,Real.rpow_natCast,Real.rpow_natCast,div_eq_mul_inv,mul_inv_rev]
  ring

theorem ordinary_selected_vertical_order {D : ℕ} (a : SelectedRow false D) : a.val.2.2 ≤ D := by
  have ha := a.property
  unfold selectedRow indexBound graphBound at ha
  simp only [Bool.false_eq_true,if_false] at ha
  rcases ha with ⟨_,ha⟩ | ⟨_,ha⟩ | ⟨_,ha⟩ | ⟨_,_,ha⟩
  · exact ha.2
  · exact ha.2.trans (Nat.sub_le _ _)
  · rcases ha with ha | ha | ha
    · exact ha.2.trans (Nat.sub_le _ _)
    · omega
    · omega
  · exact ha.2.trans (Nat.sub_le _ _)

end PaperI.WideRibbon
