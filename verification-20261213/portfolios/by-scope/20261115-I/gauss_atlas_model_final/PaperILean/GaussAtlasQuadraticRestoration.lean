import PaperILean.GaussAtlasNormalization
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The full quadratic graph jet changes linearly from the selected reference
basis to the physical basis. The two pure quadratic coefficients are retained
while forming the physical mixed row. -/

noncomputable section
namespace PaperI.GaussAtlas

open StrongAtlas StrongAtlasActualConstantColumn NormalFiltrationComplete
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)

private abbrev ey : Tangent := Pi.single 0 1
private abbrev ez : Tangent := Pi.single 1 1

/-- The quadratic-or-lower graph rows in Taylor normalization. -/
def quadraticGraphPair (i : Fin 6) : ℕ × ℕ := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)] i

def quadraticGraphTaylor (f : Tangent → ℝ) (i : Fin 6) : ℝ :=
  spatialTaylorCoeff (quadraticGraphPair i).1 (quadraticGraphPair i).2 f

/-- The four coordinates used in the physical normalization. -/
def physicalFourQuadraticIndex (i : Fin 4) : Fin 6 := ![0,1,2,4] i

theorem quadraticGraphTaylor_physicalFour (f : Tangent → ℝ) (i : Fin 4) :
    quadraticGraphTaylor f (physicalFourQuadraticIndex i) = physicalFourJet f i := by
  rw [physicalFourJet_taylor]
  fin_cases i <;> rfl

private def quadraticPullbackMatrix (a b c d : ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun q := ![q 0,a*q 1+c*q 2,b*q 1+d*q 2,
    a^2*q 3+a*c*q 4+c^2*q 5,
    2*a*b*q 3+(a*d+b*c)*q 4+2*c*d*q 5,
    b^2*q 3+b*d*q 4+d^2*q 5]
  map_add' u v := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' r u := by
    funext i
    fin_cases i <;> simp <;> ring

/-- Taylor coefficient substitution for a fixed tangential linear map. -/
def quadraticGraphPullback (R : Tangent →L[ℝ] Tangent) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
  quadraticPullbackMatrix (R ey 0) (R ez 0) (R ey 1) (R ez 1)

private theorem tangent_expand (v : Tangent) : v = v 0 • ey + v 1 • ez := by
  funext i
  fin_cases i <;> simp [Pi.single_apply]

private theorem clm_eval_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Tangent →L[ℝ] E) (v : Tangent) : D v = v 0 • D ey + v 1 • D ez := by
  conv_lhs => rw [tangent_expand v]
  rw [map_add,map_smul,map_smul]

private theorem quadraticPullbackMatrix_comp (a b c d e f g h : ℝ) (q : Fin 6 → ℝ) :
    quadraticPullbackMatrix e f g h (quadraticPullbackMatrix a b c d q) =
      quadraticPullbackMatrix (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) q := by
  funext i
  fin_cases i <;> simp [quadraticPullbackMatrix] <;> ring

theorem quadraticGraphPullback_comp (R S : Tangent →L[ℝ] Tangent) (q : Fin 6 → ℝ) :
    quadraticGraphPullback S (quadraticGraphPullback R q) = quadraticGraphPullback (R.comp S) q := by
  unfold quadraticGraphPullback
  rw [quadraticPullbackMatrix_comp]
  simp only [ContinuousLinearMap.comp_apply,clm_eval_pair R (S ey),clm_eval_pair R (S ez),
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 2 <;> ring

theorem quadraticGraphPullback_id (q : Fin 6 → ℝ) :
    quadraticGraphPullback (ContinuousLinearMap.id ℝ Tangent) q = q := by
  funext i
  fin_cases i <;> simp [quadraticGraphPullback,quadraticPullbackMatrix,Pi.single_apply]

/-- Reading the reference Taylor coefficients in physical axes uses the
inverse fixed frame. The inverse uses the original frame. -/
def quadraticGraphRestoration (R : Tangent ≃L[ℝ] Tangent) : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  { quadraticGraphPullback (R.symm : Tangent →L[ℝ] Tangent) with
    invFun := quadraticGraphPullback (R : Tangent →L[ℝ] Tangent)
    left_inv := fun q => by
      change quadraticGraphPullback _ (quadraticGraphPullback _ q) = q
      rw [quadraticGraphPullback_comp]
      have h : (R.symm : Tangent →L[ℝ] Tangent).comp (R : Tangent →L[ℝ] Tangent) =
          ContinuousLinearMap.id ℝ Tangent := ContinuousLinearMap.ext R.symm_apply_apply
      rw [h,quadraticGraphPullback_id]
    right_inv := fun q => by
      change quadraticGraphPullback _ (quadraticGraphPullback _ q) = q
      rw [quadraticGraphPullback_comp]
      have h : (R : Tangent →L[ℝ] Tangent).comp (R.symm : Tangent →L[ℝ] Tangent) =
          ContinuousLinearMap.id ℝ Tangent := ContinuousLinearMap.ext R.apply_symm_apply
      rw [h,quadraticGraphPullback_id] }

private theorem quadraticGraphTaylor_readout (f : Tangent → ℝ) :
    quadraticGraphTaylor f = ![f 0,(fderiv ℝ f 0) ey,(fderiv ℝ f 0) ez,
      (fderiv ℝ (fderiv ℝ f) 0) ey ey/2,(fderiv ℝ (fderiv ℝ f) 0) ey ez,
      (fderiv ℝ (fderiv ℝ f) 0) ez ez/2] := by
  funext i
  fin_cases i <;> simp [quadraticGraphTaylor,quadraticGraphPair,spatialTaylorCoeff,spatialSlots,
    iteratedFDeriv_two_apply] <;> ring

private theorem deriv_comp_at_zero (R : Tangent ≃L[ℝ] Tangent) (f : Tangent → ℝ) (i : ℕ) :
    iteratedFDeriv ℝ i (f ∘ R) 0 =
      (iteratedFDeriv ℝ i f 0).compContinuousLinearMap (fun _ => (R : Tangent →L[ℝ] Tangent)) := by
  simpa only [Set.preimage_univ,iteratedFDerivWithin_univ,map_zero] using
    R.iteratedFDerivWithin_comp_right f (s := Set.univ) uniqueDiffOn_univ
      (x := 0) (Set.mem_univ _) i

private theorem first_deriv_comp_at_zero (R : Tangent ≃L[ℝ] Tangent) (f : Tangent → ℝ) (u : Tangent) :
    fderiv ℝ (f ∘ R) 0 u = fderiv ℝ f 0 (R u) := by
  have h := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tangent) ℝ =>
    D (fun _ => u)) (deriv_comp_at_zero R f 1)
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_one_apply] using h

private theorem second_deriv_comp_at_zero (R : Tangent ≃L[ℝ] Tangent) (f : Tangent → ℝ) (u v : Tangent) :
    fderiv ℝ (fderiv ℝ (f ∘ R)) 0 u v = fderiv ℝ (fderiv ℝ f) 0 (R u) (R v) := by
  have h := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tangent) ℝ =>
    D ![u,v]) (deriv_comp_at_zero R f 2)
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using h

private theorem second_eval_pair (f : Tangent → ℝ) (h : IsSymmSndFDerivAt ℝ f 0) (u v : Tangent) :
    fderiv ℝ (fderiv ℝ f) 0 u v =
      u 0*v 0*fderiv ℝ (fderiv ℝ f) 0 ey ey +
      (u 0*v 1+u 1*v 0)*fderiv ℝ (fderiv ℝ f) 0 ey ez +
      u 1*v 1*fderiv ℝ (fderiv ℝ f) 0 ez ez := by
  conv_lhs => rw [clm_eval_pair (fderiv ℝ (fderiv ℝ f) 0) u]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    clm_eval_pair (fderiv ℝ (fderiv ℝ f) 0 ey) v,clm_eval_pair (fderiv ℝ (fderiv ℝ f) 0 ez) v,
    h.eq ez ey]
  ring

/-- The actual Taylor jet read in the fixed reference directions is the
linear pullback of the entire physical quadratic jet. -/
theorem quadraticGraphTaylor_comp (R : Tangent ≃L[ℝ] Tangent) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ 2 f 0) :
    quadraticGraphTaylor (f ∘ R) = quadraticGraphPullback (R : Tangent →L[ℝ] Tangent) (quadraticGraphTaylor f) := by
  have hs : IsSymmSndFDerivAt ℝ f 0 := hf.isSymmSndFDerivAt (by simp [minSmoothness])
  rw [quadraticGraphTaylor_readout,quadraticGraphTaylor_readout]
  funext i
  fin_cases i <;>
    simp [quadraticGraphPullback,quadraticPullbackMatrix,Function.comp_apply,
      first_deriv_comp_at_zero,second_deriv_comp_at_zero,
      clm_eval_pair (fderiv ℝ f 0) (R ey),clm_eval_pair (fderiv ℝ f 0) (R ez),smul_eq_mul,
      second_eval_pair f hs (R ey) (R ey), second_eval_pair f hs (R ey) (R ez),
      second_eval_pair f hs (R ez) (R ez)] <;> ring

/-- The fixed physical output change restores the six actual physical Taylor
coefficients, including the mixed row in the normalization. -/
theorem quadraticGraphRestoration_actual (R : Tangent ≃L[ℝ] Tangent) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ 2 f 0) :
    quadraticGraphRestoration R (quadraticGraphTaylor (f ∘ R)) = quadraticGraphTaylor f := by
  rw [quadraticGraphTaylor_comp R f hf]
  exact (quadraticGraphRestoration R).apply_symm_apply _

private theorem quadraticPullbackMatrix_bound (a b c d H : ℝ) (q : Fin 6 → ℝ)
    (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) :
    ‖quadraticPullbackMatrix a b c d q‖ ≤ 6*H^2*‖q‖ := by
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hq (i : Fin 6) : |q i| ≤ ‖q‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm q i
  have hq₀ : 0 ≤ ‖q‖ := norm_nonneg q
  have h₁ (x : ℝ) (hx : |x| ≤ H) (i : Fin 6) : |x*q i| ≤ H^2*‖q‖ := by
    rw [abs_mul]
    exact mul_le_mul (hx.trans (by nlinarith)) (hq i) (abs_nonneg _) (sq_nonneg _)
  have h₂ (x y : ℝ) (hx : |x| ≤ H) (hy : |y| ≤ H) (i : Fin 6) : |x*y*q i| ≤ H^2*‖q‖ := by
    simp only [abs_mul]
    rw [pow_two]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hH₀) (hq i) (abs_nonneg _) (by positivity)
  have hTwo (x y : ℝ) (hx : |x| ≤ H) (hy : |y| ≤ H) (i : Fin 6) : |2*x*y*q i| ≤ 2*(H^2*‖q‖) := by
    rw [show 2*x*y*q i=2*(x*y*q i) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (h₂ x y hx hy i) (by norm_num)
  have hSq (x : ℝ) (hx : |x| ≤ H) (i : Fin 6) : |x^2*q i| ≤ H^2*‖q‖ := by
    rw [pow_two]
    exact h₂ x x hx hx i
  have hthree (x y z : ℝ) : |x+y+z| ≤ |x|+|y|+|z| :=
    (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
  have hB : 0 ≤ H^2*‖q‖ := mul_nonneg (sq_nonneg _) hq₀
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [quadraticPullbackMatrix]
  · have h : ‖q‖ ≤ H^2*‖q‖ := le_mul_of_one_le_left hq₀ (by nlinarith)
    linarith [hq 0]
  · linarith [abs_add_le (a*q 1) (c*q 2),h₁ a ha 1,h₁ c hc 2]
  · linarith [abs_add_le (b*q 1) (d*q 2),h₁ b hb 1,h₁ d hd 2]
  · linarith [hthree (a^2*q 3) (a*c*q 4) (c^2*q 5),hSq a ha 3,h₂ a c ha hc 4,hSq c hc 5]
  · have hCenter : |(a*d+b*c)*q 4| ≤ 2*(H^2*‖q‖) := by
      rw [add_mul]
      linarith [abs_add_le (a*d*q 4) (b*c*q 4),h₂ a d ha hd 4,h₂ b c hb hc 4]
    linarith [hthree (2*a*b*q 3) ((a*d+b*c)*q 4) (2*c*d*q 5), hTwo a b ha hb 3,hTwo c d hc hd 5]
  · linarith [hthree (b^2*q 3) (b*d*q 4) (d^2*q 5),hSq b hb 3,h₂ b d hb hd 4,hSq d hd 5]

theorem quadraticGraphPullback_bound (R : Tangent →L[ℝ] Tangent) (H : ℝ) (q : Fin 6 → ℝ)
    (hH : 1 ≤ H) (hR : ‖R‖ ≤ H) : ‖quadraticGraphPullback R q‖ ≤ 6*H^2*‖q‖ := by
  have hE (i : Fin 2) : ‖(Pi.single i (1:ℝ) : Tangent)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases h : j=i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  have h (i j : Fin 2) : |R (Pi.single i 1) j| ≤ H := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans ((R.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg R) (hE i)).trans hR))
  exact quadraticPullbackMatrix_bound _ _ _ _ H q hH (h 0 0) (h 1 0) (h 0 1) (h 1 1)

def quadraticGraphRestorationContinuous (R : Tangent ≃L[ℝ] Tangent) :
    (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) := (quadraticGraphRestoration R).toContinuousLinearEquiv

/-- Uniform conditioned norm bounds for the linear output change and its inverse. -/
theorem quadraticGraphRestoration_bounds (R : Tangent ≃L[ℝ] Tangent) (H : ℝ)
    (hH : 1 ≤ H) (hR : ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H)
    (hRi : ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H) :
    ‖(quadraticGraphRestorationContinuous R : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))‖ ≤ 6*H^2 ∧
    ‖((quadraticGraphRestorationContinuous R).symm : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))‖ ≤ 6*H^2 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    exact quadraticGraphPullback_bound (R.symm : Tangent →L[ℝ] Tangent) H q hH hRi
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    exact quadraticGraphPullback_bound (R : Tangent →L[ℝ] Tangent) H q hH hR

private theorem quadraticGraphPair_order (i : Fin 6) :
    (quadraticGraphPair i).1+(quadraticGraphPair i).2 ≤ 2 := by
  fin_cases i <;> decide

/-- Every quadratic-or-lower Taylor pair is present in the selected graph
block of either atlas when its cutoff is at least two. -/
def quadraticGraphRow (k : ℕ) (n : Orders k) (h : 2 ≤ k-2*n.val) (w : Bool) (i : Fin 6) : Rows k :=
  if w then (weightedRowEquiv k).symm ⟨n,⟨quadraticGraphPair i,by
    have h₀ := quadraticGraphPair_order i
    omega⟩⟩
  else ⟨n,⟨⟨(quadraticGraphPair i).1,by have h₀ := quadraticGraphPair_order i; omega⟩,
    ⟨(quadraticGraphPair i).2,by have h₀ := quadraticGraphPair_order i; omega⟩⟩⟩

theorem quadraticGraphRow_order (k : ℕ) (n : Orders k) (h : 2 ≤ k-2*n.val) (w : Bool) (i : Fin 6) :
    (quadraticGraphRow k n h w i).1 = n := by
  cases w
  · rfl
  · unfold quadraticGraphRow
    simp only [if_true]
    let b : WeightedNormalRows k := ⟨n,⟨quadraticGraphPair i,by have h₀ := quadraticGraphPair_order i; omega⟩⟩
    change ((weightedRowEquiv k).symm b).1 = b.1
    change ((weightedRowEquiv k) ((weightedRowEquiv k).symm b)).1 = b.1
    rw [Equiv.apply_symm_apply]

theorem quadraticGraphRow_pair (k : ℕ) (n : Orders k) (h : 2 ≤ k-2*n.val) (w : Bool) (i : Fin 6) :
    rowPair w (quadraticGraphRow k n h w i) = quadraticGraphPair i := by
  cases w
  · rfl
  · exact congrArg (fun b : WeightedNormalRows k => b.2.val) ((weightedRowEquiv k).apply_symm_apply _)

theorem retainedQuadraticGraphRow {k : ℕ} (n : Orders k) (hn : n.val ≠ 0) (h : 2 ≤ k-2*n.val)
    (w : Bool) (i : Fin 6) : quadraticGraphRow k n h w i ≠ constantRow k w := by
  intro he
  have hi := congrArg (fun a : Rows k => a.1) he
  change (quadraticGraphRow k n h w i).1 = (constantRow k w).1 at hi
  rw [quadraticGraphRow_order,constantRow_order] at hi
  exact hn (congrArg Fin.val hi)

theorem quadraticGraphRow_injective (k : ℕ) (n : Orders k) (h : 2 ≤ k-2*n.val) (w : Bool) :
    Function.Injective (quadraticGraphRow k n h w) := by
  intro i j hij
  have hp := congrArg (rowPair w) hij
  rw [quadraticGraphRow_pair,quadraticGraphRow_pair] at hp
  have hPair : ∀ i j : Fin 6, quadraticGraphPair i = quadraticGraphPair j → i = j := by decide
  exact hPair i j hp

def quadraticGraphRowEmbedding (k : ℕ) (n : Orders k) (hn : n.val ≠ 0) (h : 2 ≤ k-2*n.val)
    (w : Bool) : Fin 6 ↪ RetainedRows k w where
  toFun i := ⟨quadraticGraphRow k n h w i,retainedQuadraticGraphRow n hn h w i⟩
  inj' _ _ he := quadraticGraphRow_injective k n h w (congrArg Subtype.val he)

theorem quadraticGraphRowEmbedding_order (k : ℕ) (n : Orders k) (hn : n.val ≠ 0)
    (h : 2 ≤ k-2*n.val) (w : Bool) (i : Fin 6) :
    (quadraticGraphRowEmbedding k n hn h w i).val.1 = n := quadraticGraphRow_order k n h w i

theorem quadraticGraphRowEmbedding_pair (k : ℕ) (n : Orders k) (hn : n.val ≠ 0)
    (h : 2 ≤ k-2*n.val) (w : Bool) (i : Fin 6) :
    rowPair w (quadraticGraphRowEmbedding k n hn h w i).val = quadraticGraphPair i :=
  quadraticGraphRow_pair k n h w i

theorem gaussAtlas_quadraticRows {k m : ℕ} (n : Orders k) (hn : n.val = m-1) (hn0 : n.val ≠ 0)
    (h : 2 ≤ k-2*n.val) (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (R : Tangent →L[ℝ] Tangent) (F : NonconstantCoefficients k) :
    (fun i => gaussAtlas k m w C Y ψ R F (quadraticGraphRowEmbedding k n hn0 h w i)) =
      quadraticGraphTaylor ((fun u => C (zeroInsert (zeroIndex k) F,u)) ∘ R) := by
  funext i
  unfold gaussAtlas quadraticGraphRowEmbedding fullGaussAtlas
  change spatialTaylorCoeff (rowPair w (quadraticGraphRow k n h w i)).1
    (rowPair w (quadraticGraphRow k n h w i)).2
    (fun u => rowGerm m C Y ψ R (quadraticGraphRow k n h w i) (zeroInsert (zeroIndex k) F,u)) = _
  rw [quadraticGraphRow_pair]
  simp only [quadraticGraphTaylor,rowGerm,quadraticGraphRow_order,hn,if_true,graphInReference,
    Function.comp_apply]
  rfl

/-- Applying the fixed output change to the literal retained six rows of the
actual atlas returns the physical Taylor jet at the chosen origin. -/
theorem gaussAtlas_restore_quadraticRows {k m : ℕ} (n : Orders k) (hn : n.val = m-1) (hn0 : n.val ≠ 0)
    (h : 2 ≤ k-2*n.val) (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (R : Tangent ≃L[ℝ] Tangent) (F : NonconstantCoefficients k)
    (hC : ContDiffAt ℝ 2 (fun u => C (zeroInsert (zeroIndex k) F,u)) 0) :
    quadraticGraphRestorationContinuous R
      (fun i => gaussAtlas k m w C Y ψ R F (quadraticGraphRowEmbedding k n hn0 h w i)) =
    quadraticGraphTaylor (fun u => C (zeroInsert (zeroIndex k) F,u)) := by
  rw [gaussAtlas_quadraticRows n hn hn0 h w C Y ψ _ F]
  exact quadraticGraphRestoration_actual R _ hC

end PaperI.GaussAtlas
