import PaperILean.PaperIIQuarticConnection
import PaperILean.CoefficientJetBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! II3644–3650. The two scalar restrictions use the same actual inflection graph.
The Gauss and ribbon conclusions control the actual derivatives of their pullbacks. -/

open Filter
open scoped Topology ContDiff

noncomputable section
namespace PaperII.InflectionScalars

open PaperI MvPolynomial Matrix
open QuarticConnection (Plane graphLift graphY graphZ graphYY graphYZ)

private abbrev ey : Plane := (1, 0)
private abbrev ez : Plane := (0, 1)
private abbrev axis (i : Fin 3) : PhysicalSpace := Pi.single i 1

/-- The full sextic on the graph. Its additive constant is harmless. -/
def phi (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane) : ℝ :=
  eval (graphLift c p) (coefficientPolynomial F)

/-- The first normal derivative on the graph, including its constant. -/
def psi (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane) : ℝ :=
  eval (graphLift c p) (pderiv 0 (coefficientPolynomial F))

/-- The original upper-unitriangular linear part with the graph tangent and
selected tangential shear at the base point. -/
def tangentMatrix (c : Plane → ℝ) (p : Plane) (d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,graphY c p,graphZ c p + d * graphY c p; 0,1,d; 0,0,1]

/-- The actual complete coefficient representative in that tangent frame. -/
def normalizedPhase (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane) (d : ℝ) :=
  coefficientPolynomial (affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F)

/-- Ordinary coordinatewise bounds inherited from the normalized sextic window. -/
def rowWindow (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane) (d M : ℝ) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, e ≠ 0 → |coeff e (normalizedPhase F c p d)| ≤ M

/-- The exact bridge from the original nonconstant coefficient coordinates to
the full ordinary polynomial coefficient window. -/
theorem rowWindow_of_coefficients (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane)
    (d M : ℝ) (hM : 0 ≤ M)
    (hW : ∀ α : MonomialIndex 6,
      |affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F α| ≤ M) :
    rowWindow F c p d M := by
  classical
  let J := affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F
  intro e _
  change |coeff e (coefficientPolynomial J)| ≤ M
  by_cases h : coeff e (coefficientPolynomial J) = 0
  · simpa [h] using hM
  · have hJ := (coefficientPolynomialEquiv 6 J).property
    change (↑(coefficientPolynomial J).support : Set (Fin 3 →₀ ℕ)) ⊆ nonconstantExponentSet 6 at hJ
    let e' : nonconstantExponentSet 6 := ⟨e, hJ (mem_support_iff.mpr h)⟩
    let α := (monomialIndexEquiv 6).symm e'
    have he : monomialExponent α = e := congrArg Subtype.val ((monomialIndexEquiv 6).apply_symm_apply e')
    rw [← he, coefficientPolynomial_coeff]
    exact hW α

theorem rowWindow_of_coefficient_norm (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane)
    (d M : ℝ) (hM : 0 ≤ M)
    (hW : ‖affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F‖ ≤ M) :
    rowWindow F c p d M := by
  apply rowWindow_of_coefficients F c p d M hM
  intro α
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F) α).trans hW

/-- Translation and tangential shear of the base coordinates. -/
def tangentBase (p : Plane) (d : ℝ) (u : Plane) : Plane := (p.1 + u.1 + d*u.2, p.2 + u.2)

private def shearMap (d : ℝ) : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + d • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem shearMap_apply (d : ℝ) (u : Plane) : shearMap d u = (u.1 + d*u.2, u.2) := rfl

private theorem tangentBase_at_zero (p : Plane) (d : ℝ) : tangentBase p d 0 = p := by
  simp [tangentBase]

private theorem tangentBase_hasFDerivAt (p : Plane) (d : ℝ) (u : Plane) :
    HasFDerivAt (tangentBase p d) (shearMap d) u := by
  have h : tangentBase p d = fun u => p + shearMap d u := by
    funext v
    ext <;> simp [tangentBase, shearMap_apply, add_assoc]
  rw [h]
  exact (shearMap d).hasFDerivAt.const_add p

private def graphLiftLinear (c : Plane → ℝ) (p : Plane) : Plane →L[ℝ] PhysicalSpace :=
  ContinuousLinearMap.pi ![fderiv ℝ c p, ContinuousLinearMap.fst ℝ ℝ ℝ,
    ContinuousLinearMap.snd ℝ ℝ ℝ]

private theorem graphLift_hasFDerivAt {c : Plane → ℝ} {p : Plane}
    (hc : DifferentiableAt ℝ c p) :
    HasFDerivAt (graphLift c) (graphLiftLinear c p) p := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · exact hc.hasFDerivAt
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private theorem graphEval_hasFDerivAt (H : MvPolynomial (Fin 3) ℝ) {c : Plane → ℝ}
    {p : Plane} (hc : DifferentiableAt ℝ c p) :
    HasFDerivAt (fun u => eval (graphLift c u) H)
      ((polynomialDifferential H (graphLift c p)).comp (graphLiftLinear c p)) p :=
  (hasFDerivAt_evalPolynomial H (graphLift c p)).comp p (graphLift_hasFDerivAt hc)

private theorem graphEval_diff (H : MvPolynomial (Fin 3) ℝ) {c : Plane → ℝ}
    {p : Plane} (hc : DifferentiableAt ℝ c p) :
    DifferentiableAt ℝ (fun u => eval (graphLift c u) H) p :=
  (graphEval_hasFDerivAt H hc).differentiableAt

private theorem evaluate_in_basis (L : Plane →L[ℝ] ℝ) (u : Plane) :
    L u = L ey * u.1 + L ez * u.2 := by
  have h : u = u.1 • ey + u.2 • ez := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  simp [mul_comm]

private theorem lifted_shear_y (c : Plane → ℝ) (p : Plane) (d : ℝ) :
    graphLiftLinear c p (shearMap d ey) = frameLinearMap (tangentMatrix c p d) (axis 1) := by
  ext i
  fin_cases i <;>
    simp [graphLiftLinear, shearMap_apply, frameLinearMap_apply, tangentMatrix, axis,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, graphY,
      QuarticConnection.graphPartial] 

private theorem lifted_shear_z (c : Plane → ℝ) (p : Plane) (d : ℝ) :
    graphLiftLinear c p (shearMap d ez) = frameLinearMap (tangentMatrix c p d) (axis 2) := by
  have hd : fderiv ℝ c p (d, 1) = graphZ c p + d * graphY c p := by
    rw [evaluate_in_basis]
    simp [graphY, graphZ, QuarticConnection.graphPartial, mul_comm, add_comm]
  ext i
  fin_cases i <;>
    simp [graphLiftLinear, shearMap_apply, frameLinearMap_apply, tangentMatrix, axis,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, hd]

private theorem matrix_normal_axis (c : Plane → ℝ) (p : Plane) (d : ℝ) :
    (tangentMatrix c p d) *ᵥ axis 0 = axis 0 := by
  ext i
  fin_cases i <;>
    simp [tangentMatrix, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]

private theorem normal_covariance (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane)
    (d : ℝ) (x : PhysicalSpace) :
    eval x (pderiv 0 (normalizedPhase F c p d)) =
      eval (affinePoint (graphLift c p) (tangentMatrix c p d) x)
        (pderiv 0 (coefficientPolynomial F)) := by
  have hr (J : CoefficientSpace 6) (w : PhysicalSpace) :
      fderiv ℝ (phase J) w (axis 0) = eval w (pderiv 0 (coefficientPolynomial J)) := by
    simpa [eval_coefficientPolynomial] using fderiv_evalPolynomial_single (coefficientPolynomial J) w 0
  have h := fderiv_phase_affine_apply 6 (graphLift c p) (tangentMatrix c p d) F x (axis 0)
  rw [hr, matrix_normal_axis] at h
  simpa [normalizedPhase, axis, Pi.single_apply, Fin.sum_univ_three] using h

private theorem normal_mixed_row (J : MvPolynomial (Fin 3) ℝ) (i : Fin 3) (hi : i ≠ 0) :
    coeff (Finsupp.single i 1) (pderiv 0 J) =
      coeff (Finsupp.single i 1 + Finsupp.single 0 1) J := by
  rw [coeff_polynomialPartial]
  simp [Finsupp.single_apply, eq_comm, hi]

private theorem graphEval_tangent (H : MvPolynomial (Fin 3) ℝ) {c : Plane → ℝ}
    {p : Plane} (d : ℝ) (hc : DifferentiableAt ℝ c p) :
    HasFDerivAt (fun u => eval (graphLift c (tangentBase p d u)) H)
      (((polynomialDifferential H (graphLift c p)).comp (graphLiftLinear c p)).comp
        (shearMap d)) 0 := by
  have h := graphEval_hasFDerivAt H hc
  rw [← tangentBase_at_zero p d] at h
  have h' := h.comp 0 (tangentBase_hasFDerivAt p d 0)
  simpa only [tangentBase_at_zero, Function.comp_def] using h'

/-- All five ordinary coefficients used in II3660 are derivatives or the value
of the actual scalar functions in the normalized tangent coordinates. -/
theorem tangent_rows (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane) (d : ℝ)
    (hc : DifferentiableAt ℝ c p) :
    let J := normalizedPhase F c p d
    let φ := phi F c ∘ tangentBase p d
    let ψ := psi F c ∘ tangentBase p d
    graphY φ 0 = coeff (Finsupp.single 1 1) J ∧
    graphZ φ 0 = coeff (Finsupp.single 2 1) J ∧
    graphY ψ 0 = coeff (Finsupp.single 1 1 + Finsupp.single 0 1) J ∧
    graphZ ψ 0 = coeff (Finsupp.single 2 1 + Finsupp.single 0 1) J ∧
    ψ 0 = coeff (Finsupp.single 0 1) J := by
  dsimp only
  let center := graphLift c p
  let B := tangentMatrix c p d
  let H := coefficientPolynomial F
  let J := normalizedPhase F c p d
  have hφ := (graphEval_tangent H d hc).fderiv
  have hψ := (graphEval_tangent (pderiv 0 H) d hc).fderiv
  have hJ : HasFDerivAt (fun x => eval x J)
      ((polynomialDifferential H center).comp (frameLinearMap B)) 0 := by
    simpa only [J, H, center, B, normalizedPhase, eval_coefficientPolynomial, affinePoint_zero]
      using hasFDerivAt_phase_affine 6 center B F 0
  have hJx : HasFDerivAt (fun x => eval x (pderiv 0 J))
      ((polynomialDifferential (pderiv 0 H) center).comp (frameLinearMap B)) 0 := by
    have hfun : (fun x => eval x (pderiv 0 J)) =
        fun x => eval (affinePoint center B x) (pderiv 0 H) := by
      funext x
      exact normal_covariance F c p d x
    rw [hfun]
    simpa only [Function.comp_def, affinePoint_zero] using
      (hasFDerivAt_evalPolynomial (pderiv 0 H) (affinePoint center B 0)).comp 0
        (hasFDerivAt_affinePoint center B 0)
  have h₁ : graphY (phi F c ∘ tangentBase p d) 0 = coeff (Finsupp.single 1 1) J := by
    unfold graphY QuarticConnection.graphPartial
    rw [← fderiv_evalPolynomial_zero_single J 1, hJ.fderiv]
    change fderiv ℝ (fun u => eval (graphLift c (tangentBase p d u)) H) 0 ey = _
    rw [hφ]
    simp only [ContinuousLinearMap.comp_apply, lifted_shear_y, center, B]
  have h₂ : graphZ (phi F c ∘ tangentBase p d) 0 = coeff (Finsupp.single 2 1) J := by
    unfold graphZ QuarticConnection.graphPartial
    rw [← fderiv_evalPolynomial_zero_single J 2, hJ.fderiv]
    change fderiv ℝ (fun u => eval (graphLift c (tangentBase p d u)) H) 0 ez = _
    rw [hφ]
    simp only [ContinuousLinearMap.comp_apply, lifted_shear_z, center, B]
  have h₃ : graphY (psi F c ∘ tangentBase p d) 0 =
        coeff (Finsupp.single 1 1 + Finsupp.single 0 1) J := by
    unfold graphY QuarticConnection.graphPartial
    rw [← normal_mixed_row J 1 (by decide), ← fderiv_evalPolynomial_zero_single (pderiv 0 J) 1,
      hJx.fderiv]
    change fderiv ℝ (fun u => eval (graphLift c (tangentBase p d u)) (pderiv 0 H)) 0 ey = _
    rw [hψ]
    simp only [ContinuousLinearMap.comp_apply, lifted_shear_y, center, B]
  have h₄ : graphZ (psi F c ∘ tangentBase p d) 0 =
        coeff (Finsupp.single 2 1 + Finsupp.single 0 1) J := by
    unfold graphZ QuarticConnection.graphPartial
    rw [← normal_mixed_row J 2 (by decide), ← fderiv_evalPolynomial_zero_single (pderiv 0 J) 2,
      hJx.fderiv]
    change fderiv ℝ (fun u => eval (graphLift c (tangentBase p d u)) (pderiv 0 H)) 0 ez = _
    rw [hψ]
    simp only [ContinuousLinearMap.comp_apply, lifted_shear_z, center, B]
  have h₅ : (psi F c ∘ tangentBase p d) 0 = coeff (Finsupp.single 0 1) J := by
    rw [Function.comp_apply, tangentBase_at_zero, ← constantCoeff_polynomialPartial]
    have h := (normal_covariance F c p d 0).symm
    simpa only [psi, normalizedPhase, affinePoint_zero, J, eval_zero] using h
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

private theorem tangent_derivs (f : Plane → ℝ) (p : Plane) (d : ℝ)
    (hf : DifferentiableAt ℝ f p) :
    graphY (f ∘ tangentBase p d) 0 = graphY f p ∧
    graphZ (f ∘ tangentBase p d) 0 = graphZ f p + d * graphY f p := by
  have h := (tangentBase_hasFDerivAt p d 0)
  have hf' : DifferentiableAt ℝ f (tangentBase p d 0) := by simpa only [tangentBase_at_zero] using hf
  have hh := (hf'.hasFDerivAt.comp 0 h).fderiv
  constructor
  · unfold graphY QuarticConnection.graphPartial
    rw [hh]
    simp [shearMap_apply, tangentBase_at_zero]
  · unfold graphZ QuarticConnection.graphPartial graphY
    rw [hh]
    simp only [ContinuousLinearMap.comp_apply, tangentBase_at_zero, shearMap_apply, mul_one, zero_add]
    rw [evaluate_in_basis]
    simp [QuarticConnection.graphPartial, add_comm, mul_comm]

private theorem row_bounds (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane) (d M : ℝ)
    (hc : DifferentiableAt ℝ c p) (hW : rowWindow F c p d M) :
    |graphY (phi F c) p| ≤ M ∧ |graphZ (phi F c) p + d * graphY (phi F c) p| ≤ M ∧
    |graphY (psi F c) p| ≤ M ∧ |graphZ (psi F c) p + d * graphY (psi F c) p| ≤ M ∧
    |psi F c p| ≤ M := by
  have hφ := tangent_derivs (phi F c) p d (graphEval_diff _ hc)
  have hψ := tangent_derivs (psi F c) p d (graphEval_diff _ hc)
  have h := tangent_rows F c p d hc
  dsimp only at h
  rw [hφ.1, hφ.2, hψ.1, hψ.2, Function.comp_apply, tangentBase_at_zero] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁]; exact hW _ (by simp)
  · rw [h₂]; exact hW _ (by simp)
  · rw [h₃]; exact hW _ (by simp [Finsupp.add_eq_zero_iff])
  · rw [h₄]; exact hW _ (by simp [Finsupp.add_eq_zero_iff])
  · rw [h₅]; exact hW _ (by simp)

/-- Derivatives in the original unsheared graph variables, with the chain term
in `phi` and its actual removal in `psi` by the inflection equation. -/
theorem original_rows (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane)
    (hc : DifferentiableAt ℝ c p)
    (hroot : eval (graphLift c p) (pderiv 0 (pderiv 0 (coefficientPolynomial F))) = 0) :
    let H := coefficientPolynomial F
    let x := graphLift c p
    graphY (phi F c) p = eval x (pderiv 1 H) + graphY c p * eval x (pderiv 0 H) ∧
    graphZ (phi F c) p = eval x (pderiv 2 H) + graphZ c p * eval x (pderiv 0 H) ∧
    graphY (psi F c) p = eval x (pderiv 1 (pderiv 0 H)) ∧
    graphZ (psi F c) p = eval x (pderiv 2 (pderiv 0 H)) := by
  dsimp only
  have hφ := (graphEval_hasFDerivAt (coefficientPolynomial F) hc).fderiv
  have hψ := (graphEval_hasFDerivAt (pderiv 0 (coefficientPolynomial F)) hc).fderiv
  change fderiv ℝ (phi F c) p = _ at hφ
  change fderiv ℝ (psi F c) p = _ at hψ
  simp only [graphY, graphZ, QuarticConnection.graphPartial, hφ, hψ,
    ContinuousLinearMap.comp_apply, polynomialDifferential_apply, Fin.sum_univ_three,
    graphLiftLinear, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  change eval (graphLift c p) (pderiv 0 (coefficientPolynomial F)) * fderiv ℝ c p ey +
        eval (graphLift c p) (pderiv 1 (coefficientPolynomial F)) * 1 +
        eval (graphLift c p) (pderiv 2 (coefficientPolynomial F)) * 0 = _ ∧
      eval (graphLift c p) (pderiv 0 (coefficientPolynomial F)) * fderiv ℝ c p ez +
        eval (graphLift c p) (pderiv 1 (coefficientPolynomial F)) * 0 +
        eval (graphLift c p) (pderiv 2 (coefficientPolynomial F)) * 1 = _ ∧
      eval (graphLift c p) (pderiv 0 (pderiv 0 (coefficientPolynomial F))) * fderiv ℝ c p ey +
        eval (graphLift c p) (pderiv 1 (pderiv 0 (coefficientPolynomial F))) * 1 +
        eval (graphLift c p) (pderiv 2 (pderiv 0 (coefficientPolynomial F))) * 0 = _ ∧
      eval (graphLift c p) (pderiv 0 (pderiv 0 (coefficientPolynomial F))) * fderiv ℝ c p ez +
        eval (graphLift c p) (pderiv 1 (pderiv 0 (coefficientPolynomial F))) * 0 +
        eval (graphLift c p) (pderiv 2 (pderiv 0 (coefficientPolynomial F))) * 1 = _
  simp [ey, ez, hroot, mul_comm, add_comm]

/-- The ordinary Gauss chart with coordinates `(c_y,z)` and selected inverse `Y`. -/
def gaussPoint (Y : Plane → ℝ) (w : Plane) : Plane := (Y w, w.2)

private theorem gaussPoint_hasFDerivAt {Y : Plane → ℝ} {w : Plane}
    (hY : DifferentiableAt ℝ Y w) :
    HasFDerivAt (gaussPoint Y)
      ((fderiv ℝ Y w).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
  hY.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

/-- Differentiate the actual inverse germ, recovering the manuscript's
`Y_p=1/r` and `Y_z=-c_yz/r` in either curvature sign. -/
theorem gauss_inverse_derivs (c Y : Plane → ℝ) (w : Plane)
    (hY : DifferentiableAt ℝ Y w)
    (hcy : DifferentiableAt ℝ (graphY c) (gaussPoint Y w))
    (hInv : (graphY c ∘ gaussPoint Y) =ᶠ[𝓝 w] (Prod.fst : Plane → ℝ))
    (hr : graphYY c (gaussPoint Y w) ≠ 0) :
    graphY Y w = 1 / graphYY c (gaussPoint Y w) ∧
    graphZ Y w = -graphYZ c (gaussPoint Y w) / graphYY c (gaussPoint Y w) := by
  have h := ((hcy.hasFDerivAt.comp w (gaussPoint_hasFDerivAt hY)).congr_of_eventuallyEq hInv.symm).fderiv
  have hfst : HasFDerivAt (Prod.fst : Plane → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [hfst.fderiv] at h
  have hy := (congrArg (fun L : Plane →L[ℝ] ℝ => L ey) h).symm
  have hz := (congrArg (fun L : Plane →L[ℝ] ℝ => L ez) h).symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at hy hz
  rw [evaluate_in_basis] at hy hz
  change graphYY c (gaussPoint Y w) * graphY Y w + graphYZ c (gaussPoint Y w) * 0 = 1 at hy
  change graphYY c (gaussPoint Y w) * graphZ Y w + graphYZ c (gaussPoint Y w) * 1 = 0 at hz
  constructor
  · apply (eq_div_iff hr).2
    linarith only [hy]
  · apply (eq_div_iff hr).2
    linarith only [hz]

private theorem gauss_derivs (f Y : Plane → ℝ) (w : Plane) (r d : ℝ)
    (hf : DifferentiableAt ℝ f (gaussPoint Y w)) (hY : DifferentiableAt ℝ Y w)
    (hy : graphY Y w = 1 / r) (hz : graphZ Y w = d) :
    graphY (f ∘ gaussPoint Y) w = graphY f (gaussPoint Y w) * (1 / r) ∧
    graphZ (f ∘ gaussPoint Y) w = graphZ f (gaussPoint Y w) + d * graphY f (gaussPoint Y w) := by
  have h := (hf.hasFDerivAt.comp w (gaussPoint_hasFDerivAt hY)).fderiv
  constructor
  · change fderiv ℝ (f ∘ gaussPoint Y) w ey = _
    rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, evaluate_in_basis]
    change graphY f (gaussPoint Y w) * graphY Y w + graphZ f (gaussPoint Y w) * 0 = _
    rw [hy, mul_zero, add_zero]
  · change fderiv ℝ (f ∘ gaussPoint Y) w ez = _
    rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, evaluate_in_basis]
    change graphY f (gaussPoint Y w) * graphZ Y w + graphZ f (gaussPoint Y w) * 1 = _
    rw [hz, mul_one, mul_comm _ d, add_comm]

/-- Sum of the four absolute values of the ordinary derivatives and the
retained normal-derivative value. This bounds the sum of Euclidean gradients. -/
def scalarSize (f g : Plane → ℝ) (w : Plane) : ℝ :=
  |graphY f w| + |graphZ f w| + |graphY g w| + |graphZ g w| + |g w|

private theorem gauss_size (F : CoefficientSpace 6) (c Y : Plane → ℝ) (w : Plane) (M K : ℝ)
    (hc : DifferentiableAt ℝ c (gaussPoint Y w)) (hY : DifferentiableAt ℝ Y w)
    (hcy : DifferentiableAt ℝ (graphY c) (gaussPoint Y w))
    (hInv : (graphY c ∘ gaussPoint Y) =ᶠ[𝓝 w] (Prod.fst : Plane → ℝ))
    (hr : graphYY c (gaussPoint Y w) ≠ 0)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hbound : |1 / graphYY c (gaussPoint Y w)| ≤ K)
    (hW : rowWindow F c (gaussPoint Y w)
      (-graphYZ c (gaussPoint Y w) / graphYY c (gaussPoint Y w)) M) :
    scalarSize (phi F c ∘ gaussPoint Y) (psi F c ∘ gaussPoint Y) w ≤ 5 * (M * K) := by
  obtain ⟨hYp,hYz⟩ := gauss_inverse_derivs c Y w hY hcy hInv hr
  obtain ⟨hφy,hφz,hψy,hψz,hψ⟩ := row_bounds F c _ _ M hc hW
  obtain ⟨h₁,h₂⟩ := gauss_derivs (phi F c) Y w _ _ (graphEval_diff _ hc) hY hYp hYz
  obtain ⟨h₃,h₄⟩ := gauss_derivs (psi F c) Y w _ _ (graphEval_diff _ hc) hY hYp hYz
  have habs (v : ℝ) (hv : |v| ≤ M) : |v * (1 / graphYY c (gaussPoint Y w))| ≤ M * K := by
    rw [abs_mul]
    exact mul_le_mul hv hbound (abs_nonneg _) hM
  have hMK : M ≤ M * K := by
    simpa using mul_le_mul_of_nonneg_left hK hM
  rw [scalarSize, h₁, h₂, h₃, h₄, Function.comp_apply]
  linarith only [habs _ hφy, hφz.trans hMK, habs _ hψy, hψz.trans hMK, hψ.trans hMK]

/-- The actual coframe applied to a pulled-back tangent vector. -/
def ribbonCoframe (R : Plane → Plane) (d : ℝ) (w : Plane) : Plane →L[ℝ] Plane :=
  (shearMap (-d)).comp (fderiv ℝ R w)

/-- Bounded entries of the actual coframe in the two ordinary ribbon
coordinate directions. The original bounded-coframe hypothesis implies these. -/
def ribbonCoframeBound (R : Plane → Plane) (d : ℝ) (w : Plane) (K : ℝ) : Prop :=
  |(ribbonCoframe R d w ey).1| ≤ K ∧ |(ribbonCoframe R d w ey).2| ≤ K ∧
  |(ribbonCoframe R d w ez).1| ≤ K ∧ |(ribbonCoframe R d w ez).2| ≤ K

theorem ribbonCoframeBound_of_opNorm (R : Plane → Plane) (d : ℝ) (w : Plane) (K : ℝ)
    (hK : ‖ribbonCoframe R d w‖ ≤ K) : ribbonCoframeBound R d w K := by
  have h (u : Plane) (hu : ‖u‖ = 1) : ‖ribbonCoframe R d w u‖ ≤ K := by
    have hr := (ribbonCoframe R d w).le_opNorm u
    rw [hu, mul_one] at hr
    exact hr.trans hK
  have h₁ := h ey (by simp)
  have h₂ := h ez (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using (norm_fst_le (ribbonCoframe R d w ey)).trans h₁
  · simpa only [Real.norm_eq_abs] using (norm_snd_le (ribbonCoframe R d w ey)).trans h₁
  · simpa only [Real.norm_eq_abs] using (norm_fst_le (ribbonCoframe R d w ez)).trans h₂
  · simpa only [Real.norm_eq_abs] using (norm_snd_le (ribbonCoframe R d w ez)).trans h₂

private theorem ribbon_deriv (f : Plane → ℝ) (R : Plane → Plane) (d : ℝ) (w u : Plane)
    (hf : DifferentiableAt ℝ f (R w)) (hR : DifferentiableAt ℝ R w) :
    fderiv ℝ (f ∘ R) w u = graphY f (R w) * (ribbonCoframe R d w u).1 +
      (graphZ f (R w) + d * graphY f (R w)) * (ribbonCoframe R d w u).2 := by
  rw [(hf.hasFDerivAt.comp w hR.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    evaluate_in_basis]
  change graphY f (R w) * (fderiv ℝ R w u).1 + graphZ f (R w) * (fderiv ℝ R w u).2 = _
  simp only [ribbonCoframe, ContinuousLinearMap.comp_apply, shearMap_apply]
  ring

private theorem ribbon_size (F : CoefficientSpace 6) (c : Plane → ℝ) (R : Plane → Plane)
    (d : ℝ) (w : Plane) (M K : ℝ)
    (hc : DifferentiableAt ℝ c (R w)) (hR : DifferentiableAt ℝ R w)
    (hM : 0 ≤ M) (hK : 1 ≤ K) (hRbound : ribbonCoframeBound R d w K)
    (hW : rowWindow F c (R w) d M) :
    scalarSize (phi F c ∘ R) (psi F c ∘ R) w ≤ 9 * (M * K) := by
  obtain ⟨hφy,hφz,hψy,hψz,hψ⟩ := row_bounds F c (R w) d M hc hW
  obtain ⟨hyy,hyz,hzy,hzz⟩ := hRbound
  have hMK : M ≤ M * K := by simpa using mul_le_mul_of_nonneg_left hK hM
  have hsum (f : Plane → ℝ) (u : Plane) (hf : DifferentiableAt ℝ f (R w))
      (hy : |graphY f (R w)| ≤ M) (hz : |graphZ f (R w) + d * graphY f (R w)| ≤ M)
      (h₁ : |(ribbonCoframe R d w u).1| ≤ K) (h₂ : |(ribbonCoframe R d w u).2| ≤ K) :
      |fderiv ℝ (f ∘ R) w u| ≤ 2 * (M * K) := by
    rw [ribbon_deriv f R d w u hf hR]
    have h₁' := mul_le_mul hy h₁ (abs_nonneg _) hM
    have h₂' := mul_le_mul hz h₂ (abs_nonneg _) hM
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    linarith only [h₁', h₂']
  have h₁ := hsum (phi F c) ey (graphEval_diff _ hc) hφy hφz hyy hyz
  have h₂ := hsum (phi F c) ez (graphEval_diff _ hc) hφy hφz hzy hzz
  have h₃ := hsum (psi F c) ey (graphEval_diff _ hc) hψy hψz hyy hyz
  have h₄ := hsum (psi F c) ez (graphEval_diff _ hc) hψy hψz hzy hzz
  change |fderiv ℝ (phi F c ∘ R) w ey| + |fderiv ℝ (phi F c ∘ R) w ez| +
    |fderiv ℝ (psi F c ∘ R) w ey| + |fderiv ℝ (psi F c ∘ R) w ez| +
    |psi F c (R w)| ≤ _
  linarith only [h₁, h₂, h₃, h₄, hψ.trans hMK]

private theorem tangent_size (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane) (d M : ℝ)
    (hc : DifferentiableAt ℝ c p) (hW : rowWindow F c p d M) :
    scalarSize (phi F c ∘ tangentBase p d) (psi F c ∘ tangentBase p d) 0 ≤ 5*M := by
  obtain ⟨hφy,hφz,hψy,hψz,hψ⟩ := row_bounds F c p d M hc hW
  obtain ⟨h₁,h₂⟩ := tangent_derivs (phi F c) p d (graphEval_diff _ hc)
  obtain ⟨h₃,h₄⟩ := tangent_derivs (psi F c) p d (graphEval_diff _ hc)
  rw [scalarSize, h₁, h₂, h₃, h₄, Function.comp_apply, tangentBase_at_zero]
  linarith only [hφy, hφz, hψy, hψz, hψ]

private theorem sqrt_sum_sq_le_abs_sum (a b : ℝ) :
    Real.sqrt (a^2+b^2) ≤ |a|+|b| := by
  apply (Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).2
  have ha := sq_abs a
  have hb := sq_abs b
  have h := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  nlinarith only [ha, hb, h]

/-- The manuscript's sum of Euclidean gradient norms and the retained value. -/
def euclideanScalarSize (f g : Plane → ℝ) (w : Plane) : ℝ :=
  Real.sqrt ((graphY f w)^2 + (graphZ f w)^2) +
    Real.sqrt ((graphY g w)^2 + (graphZ g w)^2) + |g w|

private theorem euclideanScalarSize_le (f g : Plane → ℝ) (w : Plane) :
    euclideanScalarSize f g w ≤ scalarSize f g w := by
  unfold euclideanScalarSize scalarSize
  linarith only [sqrt_sum_sq_le_abs_sum (graphY f w) (graphZ f w),
    sqrt_sum_sq_le_abs_sum (graphY g w) (graphZ g w)]

private theorem absorbChart (P : ℝ) (hP : 2 ≤ P) (a b : ℕ) :
    9 * (P^a * P^b) ≤ P^(a+b+4) := by
  have hP0 : 0 ≤ P := by linarith
  have h₄ : 9 ≤ P^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 4
    norm_num at h
    linarith
  rw [pow_add, pow_add, mul_comm 9]
  exact mul_le_mul_of_nonneg_left h₄ (mul_nonneg (pow_nonneg hP0 _) (pow_nonneg hP0 _))

/-- II3644–3650, with all chart estimates uniform in the phase and endpoint.
The chart parameters and the inverse germ are those of the original common
inflection sheet. `rowWindow` is the ordinary coefficient bound for the entire
normalized sextic, and `a,b` are fixed conditioning exponents. -/
theorem bounds_two_inflection_scalars_nat (a b : ℕ) :
    ∃ C : ℕ, ∀ (P : ℝ), 2 ≤ P → ∀ (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane)
      (_hc : ContDiffAt ℝ 2 c p)
      (_hRoot : ∀ᶠ u in 𝓝 p, eval (graphLift c u)
        (pderiv 0 (pderiv 0 (coefficientPolynomial F))) = 0),
    (∀ d : ℝ, rowWindow F c p d (P^a) →
      euclideanScalarSize (phi F c ∘ tangentBase p d) (psi F c ∘ tangentBase p d) 0 ≤ P^C) ∧
    (∀ (Y : Plane → ℝ) (w : Plane), gaussPoint Y w = p →
      DifferentiableAt ℝ Y w →
      (graphY c ∘ gaussPoint Y) =ᶠ[𝓝 w] (Prod.fst : Plane → ℝ) →
      graphYY c p ≠ 0 → |1 / graphYY c p| ≤ P^b →
      rowWindow F c p (-graphYZ c p / graphYY c p) (P^a) →
      euclideanScalarSize (phi F c ∘ gaussPoint Y) (psi F c ∘ gaussPoint Y) w ≤ P^C) ∧
    (∀ (R : Plane → Plane) (d : ℝ) (w : Plane), R w = p →
      DifferentiableAt ℝ R w → ribbonCoframeBound R d w (P^b) →
      rowWindow F c p d (P^a) →
      euclideanScalarSize (phi F c ∘ R) (psi F c ∘ R) w ≤ P^C) := by
  refine ⟨a+b+4, ?_⟩
  intro P hP F c p hc _
  have hP0 : 0 ≤ P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hM : 0 ≤ P^a := pow_nonneg hP0 _
  have hK : 1 ≤ P^b := one_le_pow₀ hP1
  have hMK : P^a ≤ P^a * P^b := by simpa using mul_le_mul_of_nonneg_left hK hM
  have hAbsorb := absorbChart P hP a b
  have hdiff := hc.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hcy : DifferentiableAt ℝ (graphY c) p :=
    ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := ey))).differentiableAt le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro d hW
    refine (euclideanScalarSize_le _ _ _).trans ((tangent_size F c p d _ hdiff hW).trans ?_)
    linarith only [hM, hMK, hAbsorb]
  · intro Y w hp hY hInv hr hbound hW
    rw [← hp] at hdiff hcy hr hbound hW
    exact (euclideanScalarSize_le _ _ _).trans
      ((gauss_size F c Y w _ _ hdiff hY hcy hInv hr hK hM hbound hW).trans
        (by linarith only [mul_nonneg hM (zero_le_one.trans hK), hAbsorb]))
  · intro R d w hp hR hRbound hW
    rw [← hp] at hdiff hW
    exact (euclideanScalarSize_le _ _ _).trans
      ((ribbon_size F c R d w _ _ hdiff hR hM hK hRbound hW).trans hAbsorb)

/-- The whole source lemma with real conditioning powers and the coefficient
and actual coframe bounds in their inherited norm interfaces. -/
theorem bounds_two_inflection_scalars (a b : ℝ) :
    ∃ C : ℝ, ∀ (P : ℝ), 2 ≤ P → ∀ (F : CoefficientSpace 6) (c : Plane → ℝ) (p : Plane)
      (_hc : ContDiffAt ℝ 2 c p)
      (_hRoot : ∀ᶠ u in 𝓝 p, eval (graphLift c u)
        (pderiv 0 (pderiv 0 (coefficientPolynomial F))) = 0),
    (∀ d : ℝ, ‖affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F‖ ≤ P^a →
      euclideanScalarSize (phi F c ∘ tangentBase p d) (psi F c ∘ tangentBase p d) 0 ≤ P^C) ∧
    (∀ (Y : Plane → ℝ) (w : Plane), gaussPoint Y w = p →
      DifferentiableAt ℝ Y w →
      (graphY c ∘ gaussPoint Y) =ᶠ[𝓝 w] (Prod.fst : Plane → ℝ) →
      graphYY c p ≠ 0 → |1 / graphYY c p| ≤ P^b →
      ‖affineCoefficientMap 6 (graphLift c p)
        (tangentMatrix c p (-graphYZ c p / graphYY c p)) F‖ ≤ P^a →
      euclideanScalarSize (phi F c ∘ gaussPoint Y) (psi F c ∘ gaussPoint Y) w ≤ P^C) ∧
    (∀ (R : Plane → Plane) (d : ℝ) (w : Plane), R w = p →
      DifferentiableAt ℝ R w → ‖ribbonCoframe R d w‖ ≤ P^b →
      ‖affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F‖ ≤ P^a →
      euclideanScalarSize (phi F c ∘ R) (psi F c ∘ R) w ≤ P^C) := by
  obtain ⟨A,hA⟩ := exists_nat_ge a
  obtain ⟨B,hB⟩ := exists_nat_ge b
  obtain ⟨C,hC⟩ := bounds_two_inflection_scalars_nat A B
  refine ⟨C, ?_⟩
  intro P hP F c p hc hRoot
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 ≤ P := by linarith
  have ha : P^a ≤ P^A := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hP1 hA
  have hb : P^b ≤ P^B := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hP1 hB
  have hW (d : ℝ) (h : ‖affineCoefficientMap 6 (graphLift c p) (tangentMatrix c p d) F‖ ≤ P^a) :
      rowWindow F c p d (P^A) :=
    rowWindow_of_coefficient_norm F c p d (P^A) (pow_nonneg hP0 A) (h.trans ha)
  obtain ⟨hT,hG,hR⟩ := hC P hP F c p hc hRoot
  rw [Real.rpow_natCast]
  refine ⟨fun d h => hT d (hW d h), ?_, ?_⟩
  · intro Y w hp hY hInv hr hbound h
    exact hG Y w hp hY hInv hr (hbound.trans hb) (hW _ h)
  · intro R d w hp hRdiff hbound h
    exact hR R d w hp hRdiff (ribbonCoframeBound_of_opNorm R d w _ (hbound.trans hb)) (hW d h)

end PaperII.InflectionScalars
