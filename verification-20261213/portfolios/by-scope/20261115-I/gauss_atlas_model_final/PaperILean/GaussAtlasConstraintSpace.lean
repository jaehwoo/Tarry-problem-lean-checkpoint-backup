import PaperILean.GaussAtlasNormalization
import PaperILean.GaussAtlasBranches

/-! The original four raw Gauss normalization rows form a linear slice in
the complete polynomial coefficient space. -/

noncomputable section
namespace PaperI.GaussAtlas

open StrongAtlas StrongAtlasActualConstantColumn
open scoped BigOperators

private theorem normalValue_add_function {k : ℕ} (F G : FullCoefficients k) (n : ℕ) :
    normalValue k (F+G) n = fun x => normalValue k F n x+normalValue k G n x := by
  funext x
  simp only [normalValue_expansion,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem normalValue_smul_function {k : ℕ} (a : ℝ) (F : FullCoefficients k) (n : ℕ) :
    normalValue k (a • F) n = fun x => a • normalValue k F n x := by
  funext x
  simp only [normalValue_expansion,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem rawPhysicalFourJet_add (f g : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    rawPhysicalFourJet (fun x => f x+g x) = rawPhysicalFourJet f + rawPhysicalFourJet g := by
  have hF : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hG : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hAdd : fderiv ℝ (fun x => f x+g x) = fun x => fderiv ℝ f x+fderiv ℝ g x := by
    funext x
    exact fderiv_add (hF x) (hG x)
  have hDF := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hDG := (hg.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  ext i
  fin_cases i <;> simp [rawPhysicalFourJet,hAdd,fderiv_add (hDF 0) (hDG 0)]

private theorem rawPhysicalFourJet_smul (a : ℝ) (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    rawPhysicalFourJet (fun x => a • f x) = a • rawPhysicalFourJet f := by
  have hF : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hSmul : fderiv ℝ (fun x => a * f x) = fun x => a • fderiv ℝ f x := by
    funext x
    exact fderiv_const_smul (hF x) a
  have hDF := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  ext i
  fin_cases i <;> simp [rawPhysicalFourJet,hSmul,fderiv_const_smul (hDF 0) a]

def rawGaussConstraints (k n : ℕ) : FullCoefficients k →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun F := rawPhysicalFourJet (normalValue k F n)
  map_add' F G := by
    rw [normalValue_add_function]
    exact rawPhysicalFourJet_add _ _ (normalValue_contDiff k F n 2) (normalValue_contDiff k G n 2)
  map_smul' a F := by
    rw [normalValue_smul_function]
    exact rawPhysicalFourJet_smul a _ (normalValue_contDiff k F n 2)

def physicalGaussSlice (k n : ℕ) : Submodule ℝ (FullCoefficients k) := LinearMap.ker (rawGaussConstraints k n)

theorem physicalGaussSlice_mem {k n : ℕ} (F : FullCoefficients k) :
    F ∈ physicalGaussSlice k n ↔ rawPhysicalFourJet (normalValue k F n)=0 := Iff.rfl

theorem physicalGaussSlice_root {k n : ℕ} (F : FullCoefficients k) (h : F ∈ physicalGaussSlice k n) :
    normalEquation k n ((F,0),0)=0 := by
  have hz : (![0,0,0] : Fin 3 → ℝ)=0 := by ext i; fin_cases i <;> rfl
  have hN := congrFun ((physicalGaussSlice_mem F).mp h) (0 : Fin 4)
  simpa only [rawPhysicalFourJet,Matrix.cons_val_zero,Pi.zero_apply,normalEquation,hz] using hN

def normalPivotLinear (k n : ℕ) : FullCoefficients k →ₗ[ℝ] ℝ :=
  (LinearMap.proj (0 : Fin 4)).comp (rawGaussConstraints k (n+1))

theorem normalPivotLinear_apply {k n : ℕ} (F : FullCoefficients k) :
    normalPivotLinear k n F = normalEquation k (n+1) ((F,0),0) := by
  have hz : (![0,0,0] : Fin 3 → ℝ)=0 := by ext i; fin_cases i <;> rfl
  change normalValue k F (n+1) 0 = normalValue k F (n+1) ![0,0,0]
  rw [hz]

abbrev fullPhysicalY : Fin 3 → ℝ := ![0,1,0]

private def physicalYY (g : (Fin 3 → ℝ) → ℝ) : ℝ := fderiv ℝ (fderiv ℝ g) 0 fullPhysicalY fullPhysicalY

private theorem physicalYY_add (g h : (Fin 3 → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    physicalYY (fun x => g x+h x) = physicalYY g+physicalYY h := by
  have hG : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hH : Differentiable ℝ h := hh.differentiable (by norm_num)
  have he : fderiv ℝ (fun x => g x+h x) = fun x => fderiv ℝ g x+fderiv ℝ h x :=
    funext fun x => fderiv_add (hG x) (hH x)
  have hDG := (hg.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hDH := (hh.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  simp [physicalYY,he,fderiv_add (hDG 0) (hDH 0)]

private theorem physicalYY_smul (a : ℝ) (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) :
    physicalYY (fun x => a • g x) = a • physicalYY g := by
  have hG : Differentiable ℝ g := hg.differentiable (by norm_num)
  have he : fderiv ℝ (fun x => a • g x) = fun x => a • fderiv ℝ g x :=
    funext fun x => fderiv_const_smul (hG x) a
  have hDG := (hg.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  unfold physicalYY
  rw [he,fderiv_const_smul (hDG 0)]
  simp

def gaussNumeratorLinear (k n : ℕ) : FullCoefficients k →ₗ[ℝ] ℝ where
  toFun F := physicalYY (normalValue k F n)
  map_add' F G := by
    rw [normalValue_add_function]
    exact physicalYY_add _ _ (normalValue_contDiff k F n 2) (normalValue_contDiff k G n 2)
  map_smul' a F := by
    rw [normalValue_smul_function]
    exact physicalYY_smul a _ (normalValue_contDiff k F n 2)

theorem gaussNumeratorLinear_apply {k n : ℕ} (F : FullCoefficients k) :
    gaussNumeratorLinear k n F = fderiv ℝ (fderiv ℝ (normalValue k F n)) 0 fullPhysicalY fullPhysicalY := rfl

end PaperI.GaussAtlas
