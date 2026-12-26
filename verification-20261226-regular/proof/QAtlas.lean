import QRot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp
import PaperILean.RotationHaarMeasure

noncomputable section
namespace PaperII.Chart
open Matrix PaperI Set

/-- In these coordinates the three strict upper entries are (-z,y,-x). -/
def crossMat (x y z : ℝ) : Mat := !![0,-z,y; z,0,-x; -y,x,0]

def axisVec (K : Mat) : Fin 3 → ℝ := ![K 2 1, K 0 2, K 1 0]

def cayleyInv (M : Mat) : Mat := (M - 1) * (M + 1)⁻¹

theorem cross_det (x y z : ℝ) :
    (1 - crossMat x y z).det = D x y z := by
  simp [Matrix.det_fin_three,crossMat,Matrix.one_apply,D]
  ring

theorem cross_numerator0 (x y z : ℝ) (j : Fin 3) :
    ((1 - crossMat x y z) * numerator x y z) 0 j = (D x y z • (1 + crossMat x y z)) 0 j := by
  fin_cases j <;>
    simp [crossMat,numerator,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D] <;> ring

theorem cross_numerator1 (x y z : ℝ) (j : Fin 3) :
    ((1 - crossMat x y z) * numerator x y z) 1 j = (D x y z • (1 + crossMat x y z)) 1 j := by
  fin_cases j <;>
    simp [crossMat,numerator,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D] <;> ring

theorem cross_numerator2 (x y z : ℝ) (j : Fin 3) :
    ((1 - crossMat x y z) * numerator x y z) 2 j = (D x y z • (1 + crossMat x y z)) 2 j := by
  fin_cases j <;>
    simp [crossMat,numerator,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D] <;> ring

theorem cross_numerator (x y z : ℝ) :
    (1 - crossMat x y z) * numerator x y z = D x y z • (1 + crossMat x y z) := by
  ext i j
  fin_cases i
  · exact cross_numerator0 x y z j
  · exact cross_numerator1 x y z j
  · exact cross_numerator2 x y z j

theorem cross_rotation (x y z : ℝ) :
    (1 - crossMat x y z) * rotation x y z = 1 + crossMat x y z := by
  rw [rotation, Matrix.mul_smul, cross_numerator, smul_smul,
    inv_mul_cancel₀ (posD x y z).ne', one_smul]

theorem shifted_rotation_det (x y z : ℝ) :
    (rotation x y z + 1).det = 8 / D x y z := by
  have h : (1 - crossMat x y z) * (rotation x y z + 1) = (1 + 1 : Mat) := by
    rw [mul_add, cross_rotation, mul_one]
    abel
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, cross_det] at hd
  have h2 : (1 + 1 : Mat).det = 8 := by
    rw [← two_smul ℝ (1 : Mat), Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  rw [h2] at hd
  exact (eq_div_iff (posD x y z).ne').mpr ((mul_comm _ _).trans hd)

theorem cayleyInv_rotation (x y z : ℝ) :
    cayleyInv (rotation x y z) = crossMat x y z := by
  have h : crossMat x y z * (rotation x y z + 1) = rotation x y z - 1 := by
    have he := cross_rotation x y z
    rw [sub_mul, one_mul] at he
    rw [mul_add, mul_one]
    symm
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (by abel))
  have hu : IsUnit (rotation x y z + 1).det := by
    rw [shifted_rotation_det]
    exact isUnit_iff_ne_zero.mpr (div_pos (by norm_num) (posD _ _ _)).ne'
  rw [cayleyInv, ← h, Matrix.mul_nonsing_inv_cancel_right _ _ hu]

theorem axis_cross (x y z : ℝ) :
    axisVec (crossMat x y z) = ![x,y,z] := by
  rfl

theorem cayleyInv_skew (M : Mat) (ho : Mᵀ * M = 1) (hd : IsUnit (M + 1).det) :
    (cayleyInv M)ᵀ = -cayleyInv M := by
  have h : cayleyInv M * (M + 1) = M - 1 :=
    Matrix.nonsing_inv_mul_cancel_right _ _ hd
  apply ((M + 1).isUnit_iff_isUnit_det.mpr hd).mul_right_cancel
  apply ((Matrix.isUnit_iff_isUnit_det (M + 1)ᵀ).mpr (Matrix.isUnit_det_transpose _ hd)).mul_left_cancel
  rw [← mul_assoc, ← Matrix.transpose_mul, h, neg_mul, h, mul_neg,
    Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
  simp only [sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one, ho]
  abel

theorem cross_axis (K : Mat) (hk : Kᵀ = -K) :
    crossMat (axisVec K 0) (axisVec K 1) (axisVec K 2) = K := by
  have he (i j : Fin 3) : K j i = -K i j :=
    congrArg (fun A : Mat => A i j) hk
  have hz (i : Fin 3) : K i i = 0 := by linarith [he i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat, axisVec, hz]
  · exact (he 1 0).symm
  · exact (he 2 1).symm
  · exact (he 0 2).symm

theorem rotation_inverse (M : Mat) (ho : Mᵀ * M = 1) (hd : IsUnit (M + 1).det) :
    let w := axisVec (cayleyInv M)
    rotation (w 0) (w 1) (w 2) = M := by
  let w := axisVec (cayleyInv M)
  have hc : crossMat (w 0) (w 1) (w 2) = cayleyInv M :=
    cross_axis _ (cayleyInv_skew M ho hd)
  have hu : IsUnit (1 - crossMat (w 0) (w 1) (w 2)) := by
    rw [Matrix.isUnit_iff_isUnit_det, cross_det]
    exact isUnit_iff_ne_zero.mpr (posD _ _ _).ne'
  have h : cayleyInv M * (M + 1) = M - 1 :=
    Matrix.nonsing_inv_mul_cancel_right _ _ hd
  apply hu.mul_left_cancel
  change (1 - crossMat (w 0) (w 1) (w 2)) * rotation (w 0) (w 1) (w 2) = _
  rw [cross_rotation, hc, sub_mul, one_mul]
  rw [mul_add,mul_one] at h
  symm
  exact sub_eq_iff_eq_add.mpr ((eq_sub_iff_add_eq.mp h).symm.trans (by abel))

#print axioms cayleyInv_rotation
#print axioms rotation_inverse

def unrot (O : rotationGroup3) : Fin 3 → ℝ := axisVec (cayleyInv (rotationMatrix O))

/-- The inverse chart is only used off the half-turn locus. -/
def rotDomain : Set rotationGroup3 := {O | (rotationMatrix O + 1).det ≠ 0}

theorem rot_mem (w : Fin 3 → ℝ) : rot w ∈ rotDomain := by
  change (rotationMatrix (rot w) + 1).det ≠ 0
  rw [rotationMatrix_rot, shifted_rotation_det]
  exact (div_pos (by norm_num) (posD _ _ _)).ne'

theorem unrot_rot (w : Fin 3 → ℝ) : unrot (rot w) = w := by
  rw [unrot, rotationMatrix_rot, cayleyInv_rotation, axis_cross]
  funext i
  fin_cases i <;> rfl

theorem rot_injective : Function.Injective rot := Function.LeftInverse.injective unrot_rot

theorem rot_unrot {O : rotationGroup3} (hO : O ∈ rotDomain) : rot (unrot O) = O := by
  apply rotationMatrix_injective
  rw [rotationMatrix_rot]
  exact rotation_inverse (rotationMatrix O) (Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal O))
    (isUnit_iff_ne_zero.mpr hO)

theorem isOpen_rotDomain : IsOpen rotDomain := by
  have ha : Continuous (fun P : rotationGroup3 => rotationMatrix P + 1) :=
    rotationMatrix_continuous.add continuous_const
  exact isOpen_ne_fun ha.matrix_det continuous_const

theorem continuous_axisVec : Continuous axisVec := by
  have h : Continuous (fun K : Mat => K) := continuous_id
  apply continuous_pi
  intro i
  fin_cases i
  · exact h.matrix_elem 2 1
  · exact h.matrix_elem 0 2
  · exact h.matrix_elem 1 0

theorem continuousOn_unrot : ContinuousOn unrot rotDomain := by
  intro O hO
  have hi : ContinuousAt Ring.inverse (rotationMatrix O + 1).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hO
  have ha : Continuous (fun P : rotationGroup3 => rotationMatrix P + 1) :=
    rotationMatrix_continuous.add continuous_const
  have hs : Continuous (fun P : rotationGroup3 => rotationMatrix P - 1) :=
    rotationMatrix_continuous.sub continuous_const
  have hc : ContinuousAt (fun P : rotationGroup3 => (rotationMatrix P + 1)⁻¹) O :=
    ContinuousAt.comp (f := fun P : rotationGroup3 => rotationMatrix P + 1) (x := O)
      (continuousAt_matrix_inv _ hi) ha.continuousAt
  exact (continuous_axisVec.continuousAt.comp
    (hs.continuousAt.mul hc)).continuousWithinAt

theorem isOpenMap_rot : IsOpenMap rot := by
  intro s hs
  have h : rot '' s = rotDomain ∩ unrot ⁻¹' s := by
    ext O
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨rot_mem w, by simpa only [mem_preimage, unrot_rot] using hw⟩
    · rintro ⟨hO,h⟩
      exact ⟨unrot O,h,rot_unrot hO⟩
  rw [h]
  exact continuousOn_unrot.isOpen_inter_preimage isOpen_rotDomain hs

theorem continuous_numerator :
    Continuous (fun w : Fin 3 → ℝ => numerator (w 0) (w 1) (w 2)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [numerator] <;> fun_prop

theorem continuous_rot : Continuous rot := by
  apply rotationMatrix_isEmbedding.continuous_iff.mpr
  change Continuous (fun w : Fin 3 → ℝ => rotation (w 0) (w 1) (w 2))
  have hd : Continuous (fun w : Fin 3 → ℝ => D (w 0) (w 1) (w 2)) := by
    unfold D
    fun_prop
  exact (hd.inv₀ fun w => (posD (w 0) (w 1) (w 2)).ne').smul continuous_numerator

theorem isOpenEmbedding_rot : Topology.IsOpenEmbedding rot :=
  .of_continuous_injective_isOpenMap continuous_rot rot_injective isOpenMap_rot

theorem measurableEmbedding_rot : MeasurableEmbedding rot :=
  isOpenEmbedding_rot.measurableEmbedding

def openCube : Set (Fin 3 → ℝ) := {w | ∀ i, |w i| < 1}

theorem isOpen_cube : IsOpen openCube := by
  have h : openCube = ⋂ i : Fin 3, {w : Fin 3 → ℝ | |w i| < 1} := by
    ext w
    simp only [openCube, mem_setOf_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const

theorem rot_zero : rot 0 = 1 := by
  apply rotationMatrix_injective
  rw [rotationMatrix_rot, rotationMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, D, numerator, Matrix.one_apply]

/-- A fixed finite family of left translations covers all rotations, including half-turns. -/
theorem finite_cover :
    ∃ S : Finset rotationGroup3, ∀ O : rotationGroup3, ∃ U ∈ S, ∃ w : Fin 3 → ℝ,
      (∀ i, |w i| < 1) ∧ O = U * rot w := by
  let V (U : rotationGroup3) := (fun O => U⁻¹ * O) ⁻¹' (rot '' openCube)
  have hv (U : rotationGroup3) : IsOpen (V U) :=
    (isOpenMap_rot _ isOpen_cube).preimage (continuous_const.mul continuous_id)
  have hc : (univ : Set rotationGroup3) ⊆ ⋃ U, V U := by
    intro O _
    refine mem_iUnion.mpr ⟨O, (show O⁻¹ * O ∈ rot '' openCube from ?_)⟩
    exact ⟨0, fun _ => by simp, by rw [rot_zero, inv_mul_cancel]⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hv hc
  refine ⟨S, fun O => ?_⟩
  obtain ⟨U,hU,h⟩ := mem_iUnion₂.mp (hS (mem_univ O))
  obtain ⟨w,hw,he⟩ := (show U⁻¹ * O ∈ rot '' openCube from h)
  exact ⟨U,hU,w,hw,by rw [he, mul_inv_cancel_left]⟩

#print axioms rot_injective
#print axioms isOpenMap_rot
#print axioms measurableEmbedding_rot
#print axioms finite_cover
