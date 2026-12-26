import JetVelocity
import FinalProjection
import QPatch
import QPoly
import Mathlib.LinearAlgebra.Determinant

noncomputable section
namespace PaperII.Regular
open PaperI Matrix

open Finset

/-- Second differences of a cubic around an arbitrary point. -/
theorem phase_second (F : Jet) (hs : Symmetric F) (x z : Vec) :
    phase F (z + x) + phase F (z + -x) - 2 * phase F z =
      Q F x x + C F x x z := by
  have hp := expand F hs z x
  have hm := expand F hs z (-x)
  have hn (a b : Vec) : C F (-x) a b = - C F x a b := by
    simp [C, sum_neg_distrib]
  have h2 (a : Vec) : C F x (-x) a = -C F x x a := by
    rw [hs.2.1 x (-x),hn]
  have h3 : C F x x (-x) = -C F x x x := by
    rw [hs.2.2 x x (-x), h2]
  have hq (a : Vec) : Q F (-x) a = -Q F x a := by simp [Q, sum_neg_distrib]
  have hq' : Q F x (-x) = -Q F x x := by rw [hs.1 x (-x),hq]
  have hl : L F (-x) = -L F x := by simp [L, sum_neg_distrib]
  simp only [hn,h2,h3,hq,hq',hl] at hm
  linarith only [hp,hm]

theorem phase_QC {F G : Jet} (hf : Symmetric F) (hg : Symmetric G)
    (he : ∀ x, phase F x = phase G x) (x z : Vec) :
    Q F x x = Q G x x ∧ C F x x z = C G x x z := by
  have hd (y : Vec) : Q F x x + C F x x y = Q G x x + C G x x y := by
    rw [← phase_second F hf, ← phase_second G hg,he,he,he]
  have hq : Q F x x = Q G x x := by simpa [C] using hd 0
  have h := hd z
  rw [hq] at h
  exact ⟨hq,add_left_cancel h⟩

theorem phase_unique {F G : Jet} (hf : Symmetric F) (hg : Symmetric G)
    (he : ∀ x, phase F x = phase G x) : F = G := by
  have hc (x y z : Vec) : C F x y z = C G x y z := by
    have e (f : Jet) (h : Symmetric f) :
        C f (x+y) (x+y) z = C f x x z + C f x y z + (C f x y z + C f y y z) := by
      have eq : C f (x+y) (x+y) z = C f x x z + C f y x z + (C f x y z + C f y y z) := by
        simp only [C, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
      rw [eq, h.2.1 y x z]
    have h := (phase_QC hf hg he (x+y) z).2
    rw [e F hf, e G hg, (phase_QC hf hg he x z).2, (phase_QC hf hg he y z).2] at h
    linarith only [h]
  have hq (x y : Vec) : Q F x y = Q G x y := by
    have e (f : Jet) (h : Symmetric f) :
        Q f (x+y) (x+y) = Q f x x + Q f x y + (Q f x y + Q f y y) := by
      have eq : Q f (x+y) (x+y) = Q f x x + Q f y x + (Q f x y + Q f y y) := by
        simp only [Q, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
      rw [eq, h.1 y x]
    have h := (phase_QC hf hg he (x+y) 0).1
    rw [e F hf, e G hg, (phase_QC hf hg he x 0).1, (phase_QC hf hg he y 0).1] at h
    linarith only [h]
  have hl (x : Vec) : L F x = L G x := by
    have h := he x
    rw [phase, phase, hq, hc] at h
    linarith only [h]
  let b (i : I) : Vec := fun j => if j = i then 1 else 0
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    simpa [L,b,ite_mul] using hl (b i)
  · ext ⟨i,j⟩
    simpa [Q,b,ite_mul] using hq (b i) (b j)
  · ext ⟨i,j,k⟩
    simpa [C,b,ite_mul] using hc (b i) (b j) (b k)

theorem Realizes.unique {P : Vec → ℝ} {A : Frame} {F G : Jet}
    (hf : Realizes P A F) (hg : Realizes P A G) : F = G :=
  phase_unique hf.1 hg.1 (fun x => (hf.2 x).trans (hg.2 x).symm)

#print axioms Realizes.unique

def spin (E : Sides) (u : V) : Matrix3 :=
  Matrix.of fun i j => omega (shapeRatios E) u (i,j)

def strain (E : Sides) (u : V) : Matrix3 :=
  Matrix.of (nmat (shapeRatios E) u)

/-- Conjugation by the actual side lengths. The lower entries use squared ratios. -/
theorem spin_diag (E : Sides) (u : V) :
    spin E u * (diag E).val = (diag E).val * strain E u := by
  change spin E u * Matrix.diagonal E.e = Matrix.diagonal E.e * strain E u
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, spin, strain, Matrix.of_apply,
    omega, tensor_get, nmat, shapeRatios]
  have hi := (E.pos i).ne'
  have hj := (E.pos j).ne'
  split
  · field_simp
  split
  · field_simp
    ring
  · simp

theorem left_mul_deriv (A : Matrix3) (f : ℝ → Vec) (v : Vec)
    (h : ∀ i, HasDerivAt (fun t => f t i) (v i) 0) (i : I) :
    HasDerivAt (fun t => (A *ᵥ f t) i) ((A *ᵥ v) i) 0 :=
  HasDerivAt.sum (u := Finset.univ) (fun j _ => (h j).const_mul (A i j))

theorem left_mat_deriv (A : Matrix3) (f : ℝ → Matrix3) (v : Matrix3)
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (v i j) 0) (i j : I) :
    HasDerivAt (fun t => (A * f t) i j) ((A * v) i j) 0 :=
  left_mul_deriv A (fun t k => f t k j) (fun k => v k j) (fun k => h k j) i

/-- Body-coordinate derivatives for a physical path through any base pose. -/
structure PoseVelocity (E : Sides) (p : Pose) (q : ℝ → Pose) (h u : V) : Prop where
  base : q 0 = p
  center : ∀ i, HasDerivAt (fun t => (q t).1 i)
    (((physical E p).val *ᵥ fun k => h k) i) 0
  angle : ∀ i j, HasDerivAt (fun t => rotationMatrix (q t).2 i j)
    ((rotationMatrix p.2 * spin E u) i j) 0

variable {E : Sides} {p : Pose} {q : ℝ → Pose} {h u : V}

theorem PoseVelocity.frame_deriv (hv : PoseVelocity E p q h u) (i j : I) :
    HasDerivAt (fun t => (physical E (q t)).val i j)
      (((physical E p).val * strain E u) i j) 0 := by
  change HasDerivAt (fun t => (rotationMatrix (q t).2 * Matrix.diagonal E.e) i j)
    ((rotationMatrix p.2 * (diag E).val * strain E u) i j) 0
  rw [Matrix.mul_assoc, ← spin_diag, ← Matrix.mul_assoc]
  change HasDerivAt (fun t => (rotationMatrix (q t).2 * Matrix.diagonal E.e) i j)
    ((rotationMatrix p.2 * spin E u * Matrix.diagonal E.e) i j) 0
  simp only [Matrix.mul_diagonal]
  exact (hv.angle i j).mul_const (E.e j)

theorem PoseVelocity.relative_deriv (hv : PoseVelocity E p q h u) :
    ShiftVelocity (fun t => rel (frame E p) (frame E (q t))) (direction (shapeRatios E) h u) := by
  have hinv := Matrix.nonsing_inv_mul (physical E p).val
    (isUnit_iff_ne_zero.mpr (physical E p).property.ne')
  constructor
  · rw [hv.base, rel_self]
  · intro i j
    simp only [relative_formula, parameters, Matrix.sub_apply]
    have H := left_mat_deriv (physical E p).val⁻¹ _ _ hv.frame_deriv i j
    rw [← Matrix.mul_assoc, hinv, one_mul] at H
    exact H.sub_const _
  · intro i
    simp only [relative_formula, parameters]
    have H := left_mul_deriv (physical E p).val⁻¹ (fun t => (q t).1 - p.1) _
      (fun k => (hv.center k).sub_const (p.1 k)) i
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at H
    exact H

/-- The fixed (ambient) center and rotation coordinates are appended to the jet. -/
def observed (F : Jet) (p : Pose) : Result :=
  aug F (tensor p.1) (tensor fun ij => rotationMatrix p.2 ij.1 ij.2)

theorem PoseVelocity.output_deriv (hv : PoseVelocity E p q h u) (F : Jet) (k : Out) :
    HasDerivAt (fun t => observed (pull F (rel (frame E p) (frame E (q t)))) (q t) k)
      (actual p (J E.e (shapeRatios E) F h u) k) 0 := by
  have hz := hv.relative_deriv
  rcases k with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i | ⟨i,j⟩
  · exact hz.pullL_derivative F i
  · exact hz.pullQ_derivative F i j
  · exact hz.pullC_derivative F i j k
  · have hc := hv.center i
    change HasDerivAt _ (((rotationMatrix p.2 * Matrix.diagonal E.e) *ᵥ fun k => h k) i) 0 at hc
    have hd : Matrix.diagonal E.e *ᵥ (fun k => h k) = (fun k => E.e k * h k) := by
      funext k
      exact Matrix.mulVec_diagonal E.e (fun l => h l) k
    rw [← Matrix.mulVec_mulVec, hd] at hc
    exact hc
  · exact hv.angle i j

/-- The matrix in fixed_six_projection is the physical output derivative in
normalized translation and angle variables. -/
theorem physical_row_derivative (E : Sides) (p : Pose) (q : ℝ → Pose) (v : Six)
    (hv : PoseVelocity E p q (tx v) (ux v)) (F : Jet) (k : Out) :
    HasDerivAt (fun t => observed (pull F (rel (frame E p) (frame E (q t)))) (q t) k)
      ((fixedJacobian E.e (shapeRatios E) F p.2 *ᵥ v) k) 0 := by
  rw [fixedJacobian, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', LinearMap.comp_apply]
  exact hv.output_deriv F k

#print axioms spin_diag
#print axioms PoseVelocity.relative_deriv
#print axioms physical_row_derivative

end PaperII.Regular
end

noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular Matrix

def patchAngular (E : Sides) (a : Six) :=
  normalizedAngular E (ux a 0) (ux a 1) (ux a 2)

/-- Left rotation changes the translation block. The angular block is body-fixed. -/
def patchTangent (E : Sides) (U : rotationGroup3) (a : Six) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (physical E (patchPose U a)).val⁻¹ 0 0 (patchAngular E a))

theorem patch_tangent_abs (E : Sides) (U : rotationGroup3) (a : Six) :
    |(patchTangent E U a).det| = density E * (8 / D (ux a 0) (ux a 1) (ux a 2) ^ 2) := by
  rw [← tangent_abs, patchTangent, Matrix.det_reindex_self, tangent,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_nonsing_inv,
    physical_det, Matrix.det_nonsing_inv, Matrix.det_mul, rotation_det, one_mul]
  rfl

theorem patch_split (E : Sides) (U : rotationGroup3) (a v : Six) :
    patchTangent E U a *ᵥ v =
    (Sum.elim ((physical E (patchPose U a)).val⁻¹ *ᵥ fun i => tx v i)
      (patchAngular E a *ᵥ fun i => ux v i)) ∘ finSumFinEquiv.symm := by
  unfold patchTangent
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  rfl

theorem patch_translation (E : Sides) (U : rotationGroup3) (a v : Six) :
    tx (patchTangent E U a *ᵥ v) =
      tensor ((physical E (patchPose U a)).val⁻¹ *ᵥ fun i => tx v i) := by
  ext i
  rw [patch_split]
  simp only [tx, tensor_get, Function.comp_apply,
    finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]

theorem patch_angle (E : Sides) (U : rotationGroup3) (a v : Six) :
    ux (patchTangent E U a *ᵥ v) =
      tensor (patchAngular E a *ᵥ ![ux v 0, ux v 1, ux v 2]) := by
  have h : (fun i => ux v i) = ![ux v 0, ux v 1, ux v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [patch_split, ← h]
  ext i
  simp only [ux, tensor_get, Function.comp_apply,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

theorem patch_motion (E : Sides) (U : rotationGroup3) (a v : Six) :
    PoseVelocity E (patchPose U a) (fun t => patchPose U (a + t • v))
      (tx (patchTangent E U a *ᵥ v)) (ux (patchTangent E U a *ᵥ v)) := by
  rw [patch_translation,patch_angle]
  constructor
  · rw [zero_smul,add_zero]
  · intro i
    simp only [tensor_get, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (physical E (patchPose U a)).property.ne'), Matrix.one_mulVec]
    exact path_deriv (tx a i) (tx v i)
  · intro i j
    simp only [patchPose, rotationMatrix_mul, rotationMatrix_rot]
    rw [Matrix.mul_assoc]
    exact left_mat_deriv (rotationMatrix U) _ _
      (angular_derivative E (ux a 0) (ux a 1) (ux a 2) (ux v 0) (ux v 1) (ux v 2)) i j

/-- The geometric realization at each point agrees with the fixed expression in
the chart, even when the jet was first obtained in a different neighborhood. -/
theorem patch_centered {P : Vec → ℝ} {A : Frame} {F G : Jet} (E : Sides) (U : rotationGroup3)
    (a : Six) (hf : Realizes P A F) (hg : Realizes P (frame E (patchPose U a)) G) (b : Six) :
    patchState F A E U b =
    observed (pull G (rel (frame E (patchPose U a)) (frame E (patchPose U b)))) (patchPose U b) := by
  have he := (moved hf (frame E (patchPose U b))).unique (moved hg (frame E (patchPose U b)))
  rw [patchState, he]
  rfl

def patchJacobian (E : Sides) (U : rotationGroup3) (a : Six) (G : Jet) :=
  fixedJacobian E.e (shapeRatios E) G (patchPose U a).2 * patchTangent E U a

theorem patch_row_derivative {P : Vec → ℝ} {A : Frame} {F G : Jet}
    (E : Sides) (U : rotationGroup3) (a v : Six) (hf : Realizes P A F)
    (hg : Realizes P (frame E (patchPose U a)) G) (k : Out) :
    HasDerivAt (fun t : ℝ => patchState F A E U (a + t • v) k)
      ((patchJacobian E U a G *ᵥ v) k) 0 := by
  simp only [patch_centered E U a hf hg, patchJacobian, ← Matrix.mulVec_mulVec]
  exact physical_row_derivative E _ _ _ (patch_motion E U a v) G k

theorem patch_projected_derivative {P : Vec → ℝ} {A : Frame} {F G : Jet}
    (E : Sides) (U : rotationGroup3) (a v : Six) (hf : Realizes P A F)
    (hg : Realizes P (frame E (patchPose U a)) G) (rows : Fin 6 ↪ Out) :
    HasDerivAt (fun (t : ℝ) i => patchState F A E U (a + t • v) (rows i))
      ((patchJacobian E U a G).submatrix rows id *ᵥ v) 0 := by
  have he (M : Matrix Out (Fin 6) ℝ) : M.submatrix rows id *ᵥ v = (M *ᵥ v) ∘ rows := rfl
  rw [he]
  exact hasDerivAt_pi.mpr (fun i => patch_row_derivative E U a v hf hg (rows i))

theorem patch_minor_bound (E : Sides) (U : rotationGroup3) (a : Six) (G : Jet) {σ : ℝ}
    (hs : 0 < σ) (hl : Lower (J E.e (shapeRatios E) G) σ) :
    ∃ rows : Fin 6 ↪ Out, (σ/51)^6 * (density E * (8 / D (ux a 0) (ux a 1) (ux a 2) ^ 2)) ≤
      |((patchJacobian E U a G).submatrix rows id).det| := by
  obtain ⟨rows,h⟩ := fixed_six_projection E.e (shapeRatios E) G (patchPose U a).2 hs hl
  refine ⟨rows,?_⟩
  rw [patchJacobian, Matrix.submatrix_mul _ _ rows id id Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.det_mul, abs_mul, patch_tangent_abs]
  have hp := density_pos E
  exact mul_le_mul_of_nonneg_right h (by positivity)

#print axioms patch_projected_derivative
#print axioms patch_minor_bound

end PaperII.Chart
end

noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular Matrix

theorem polynomial_smooth (p : MvPolynomial (Fin 6) ℝ) :
    ContDiff ℝ 1 (fun v : Arg => MvPolynomial.eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ ℝ i)

theorem Bound.smooth {j n : ℕ} {f : Arg → ℝ} (h : Bound j n f) : ContDiff ℝ 1 f := by
  obtain ⟨p,_,he⟩ := h
  have hd : ContDiff ℝ 1 den := by unfold den D; fun_prop
  have eq : f = fun v => MvPolynomial.eval v p / den v ^ j := by
    funext v
    rw [he, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero j (den_pos v).ne')]
  rw [eq]
  exact (polynomial_smooth p).div (hd.pow j) (fun v => pow_ne_zero j (den_pos v).ne')

def project (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (rows : Fin 6 ↪ Out)
    (a : Six) : Six := fun i => patchState F A E U a (rows i)

theorem projected_smooth (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3)
    (rows : Fin 6 ↪ Out) (hp : ∀ k, Bound 3 8 (fun a => patchState F A E U a k)) :
    ContDiff ℝ 1 (project F A E U rows) :=
  contDiff_pi.mpr (fun i => (hp (rows i)).smooth)

theorem projected_fderiv {P : Vec → ℝ} {A : Frame} {F G : Jet} (E : Sides)
    (U : rotationGroup3) (a : Six) (hf : Realizes P A F)
    (hg : Realizes P (frame E (patchPose U a)) G) (rows : Fin 6 ↪ Out)
    (hp : ∀ k, Bound 3 8 (fun b => patchState F A E U b k)) :
    (fderiv ℝ (project F A E U rows) a).toLinearMap =
      Matrix.toLin' ((patchJacobian E U a G).submatrix rows id) := by
  apply LinearMap.ext
  intro v
  have h := ((projected_smooth F A E U rows hp).differentiable le_rfl a).hasFDerivAt
  have hv : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a
  have H := h.comp_hasDerivAt_of_eq 0 hv (by simp)
  have hM (M : Matrix (Fin 6) (Fin 6) ℝ) : Matrix.toLin' M v = M *ᵥ v := rfl
  rw [hM]
  exact H.unique (patch_projected_derivative E U a v hf hg rows)

theorem projected_fderiv_bound {P : Vec → ℝ} {A : Frame} {F G : Jet}
    (E : Sides) (U : rotationGroup3) (a : Six) (hf : Realizes P A F)
    (hg : Realizes P (frame E (patchPose U a)) G)
    (hp : ∀ k, Bound 3 8 (fun b => patchState F A E U b k))
    {σ : ℝ} (hs : 0 < σ) (hl : Lower (J E.e (shapeRatios E) G) σ) :
    ∃ rows : Fin 6 ↪ Out, (σ/51)^6 * (density E * (8 / D (ux a 0) (ux a 1) (ux a 2) ^ 2)) ≤
      |LinearMap.det (fderiv ℝ (project F A E U rows) a).toLinearMap| := by
  obtain ⟨rows,h⟩ := patch_minor_bound E U a G hs hl
  refine ⟨rows,?_⟩
  have det_eq (L : Six →ₗ[ℝ] Six) (M : Matrix (Fin 6) (Fin 6) ℝ)
      (he : L = Matrix.toLin' M) : LinearMap.det L = M.det := by
    rw [he]
    exact LinearMap.det_toLin' M
  rw [det_eq _ _ (projected_fderiv E U a hf hg rows hp)]
  exact h

#print axioms projected_fderiv_bound

end PaperII.Chart
end
