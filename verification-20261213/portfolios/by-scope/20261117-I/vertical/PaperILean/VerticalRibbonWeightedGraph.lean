import PaperILean.VerticalRibbonNativeDeterminant
import PaperILean.VerticalRibbonRowBounds

noncomputable section
namespace PaperI.VerticalRibbon

open MvPolynomial Preparation CollarNet WideRibbon NullSlice
open StrongAtlas StrongAtlasActualConstantColumn
open scoped BigOperators

def verticalLinearSeed (e : ℝ) : SeedPolynomial :=
  C e * X 0

theorem verticalLinearSeed_center (e : ℝ) : coeff 0 (verticalLinearSeed e)=0 := by
  simp [verticalLinearSeed,coeff_X]

theorem verticalLinearSeed_coordinates (e : ℝ) :
    verticalCoordinates (verticalLinearSeed e) = (verticalTangentEquiv e : Tangent → Tangent) := by
  funext v
  have hLift : eval (swapAxes v) (liftVertical (verticalLinearSeed e)) = e*v 0 := by
    unfold liftVertical
    rw [eval_rename]
    change eval (fun _ : Fin 1 => v 0) (verticalLinearSeed e) = e*v 0
    simp [verticalLinearSeed]
  have hMatrix : (verticalTangentEquiv e : Tangent → Tangent) v = ![v 1+e*v 0,v 0] := by
    change (verticalTangentEquiv e : Tangent →L[ℝ] Tangent) v = _
    exact verticalTangentEquiv_apply e v
  rw [hMatrix,verticalCoordinates,Function.comp_apply,shearCoordinates,hLift]
  rfl

theorem fixedSeedLinear_coeff {J : ℕ} (hJ : 1≤J) (c W L : ℝ) (a : SeedOrder J → ℤ) (t : ℝ) :
    coeff (Finsupp.single 0 1) (fixedWideSeedPolynomial c W L a t) =
      rounded c W L a (.inl ()) + t*W/L := by
  unfold fixedWideSeedPolynomial
  rw [coeff_sum,Finset.sum_eq_single 1]
  · rw [C_mul_X_pow_eq_monomial,coeff_monomial,if_pos rfl]
    norm_num
    exact fixedSeedDerivative_value c W L a t (.inl ())
  · intro n _ hn
    rw [C_mul_X_pow_eq_monomial,coeff_monomial]
    apply if_neg
    intro h
    have he := congrArg (fun x : Fin 1 →₀ ℕ => x 0) h
    simp only [Finsupp.single_eq_same] at he
    omega
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem fixedSeedNonlinear_coeff {J : ℕ} (hJ : 1≤J) (c W L : ℝ) (a : SeedOrder J → ℤ) (t : ℝ) :
    let e := rounded c W L a (.inl ()) + t*W/L
    let N := fixedWideSeedPolynomial c W L a t - verticalLinearSeed e
    ∀ s : Fin 1 →₀ ℕ, s 0<2 → coeff s N=0 := by
  dsimp only
  intro s hs
  have hCases : s 0=0 ∨ s 0=1 := by omega
  rcases hCases with h0 | h1
  · have he : s=0 := by
      apply Finsupp.ext
      intro j
      fin_cases j
      simpa using h0
    rw [he,coeff_sub,fixedWideSeedPolynomial_center,verticalLinearSeed_center,sub_self]
  · have he : s=Finsupp.single 0 1 := by
      apply Finsupp.ext
      intro j
      fin_cases j
      simpa using h1
    rw [he,coeff_sub,fixedSeedLinear_coeff hJ]
    simp only [verticalLinearSeed,coeff_C_mul,coeff_X,if_pos rfl,mul_one,sub_self]

private def verticalPlaneLinear (e : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ + e • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem verticalPlaneLinear_axis (e : ℝ) (b : Bool) :
    ‖verticalPlaneLinear e (axis b)‖ ≤ (if b=false then 1+|e| else 1) := by
  cases b
  · have h : max |e| 1≤1+|e| :=
      max_le (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (abs_nonneg _))
    simpa [verticalPlaneLinear,axis,Prod.norm_def,Real.norm_eq_abs] using h
  · simp [verticalPlaneLinear,axis,Prod.norm_def]

theorem linear_vertical_graph_width {N i j : ℕ} {c : Tangent → ℝ} (e : ℝ)
    (hc : ContDiffAt ℝ (N : ℕ) c 0) (hij : i+j≤N) {K : ℝ} (hK : 0≤K)
    (hBound : ∀ a b, a+b≤N → |spatialTaylorCoeff a b c|≤K) :
    |spatialTaylorCoeff i j (c ∘ verticalTangentEquiv e)| ≤
      ((2:ℝ)^N * ((N.factorial:ℝ)^2 * K)) * (1+|e|)^i := by
  let f := c ∘ tangentOfPlane
  let A := verticalPlaneLinear e
  let v := mixedAxisWord i j
  let M := 1+|e|
  let B := ((N.factorial:ℝ)^2*K)
  have hB : 0≤B := by dsimp [B]; positivity
  have hf : ContDiffAt ℝ (N:ℕ) f 0 :=
    (show ContDiffAt ℝ (N:ℕ) c (tangentOfPlane 0) by rwa [map_zero]).comp
      0 tangentOfPlane.contDiff.contDiffAt
  have hNorm : JetLE N f 0 ((2:ℝ)^N*B) := by
    apply mixedJet_operator_bound hf hB
    intro a b hab
    have hc' : ContDiffAt ℝ (a+b:ℕ) c 0 := hc.of_le (coe_order_le hab)
    have h := hBound a b hab
    rw [spatialTaylorCoeff_eq_mixedJet a b hc',abs_mul] at h
    have hp : 0<(a.factorial:ℝ)*(b.factorial:ℝ) := by positivity
    rw [abs_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_inv_mul] at h
    have ha : (a.factorial:ℝ)≤N.factorial := by
      exact_mod_cast Nat.factorial_le (show a≤N by omega)
    have hb : (b.factorial:ℝ)≤N.factorial := by
      exact_mod_cast Nat.factorial_le (show b≤N by omega)
    refine ((div_le_iff₀ hp).mp h).trans ?_
    have hb' : (a.factorial:ℝ)*(b.factorial:ℝ)≤(N.factorial:ℝ)*(N.factorial:ℝ) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hb' hK).trans_eq (by dsimp [B]; ring)
  have hC : ContDiffAt ℝ (i+j:ℕ) (c ∘ verticalTangentEquiv e) 0 :=
    (show ContDiffAt ℝ (i+j:ℕ) c ((verticalTangentEquiv e) 0) by
      simpa only [map_zero] using hc.of_le (coe_order_le hij)).comp
      0 (verticalTangentEquiv e).contDiff.contDiffAt
  have he : (c ∘ verticalTangentEquiv e) ∘ tangentOfPlane = f ∘ A := by
    funext x
    change c (verticalTangentEquiv e (tangentOfPlane x)) = c (tangentOfPlane (A x))
    congr 1
    rw [tangentOfPlane_apply,tangentOfPlane_apply]
    funext a
    fin_cases a <;> rfl
  have hfA : ContDiffAt ℝ (i+j:ℕ) (f ∘ A) 0 :=
    (show ContDiffAt ℝ (i+j:ℕ) f (A 0) by simpa only [map_zero] using hf.of_le (coe_order_le hij)).comp
      0 A.contDiff.contDiffAt
  have hNormProd : ∏ a : Fin (i+j), ‖A (axis (v a))‖≤M^i := by
    calc
      _ ≤ ∏ a : Fin (i+j), if v a=false then M else 1 :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun a _ => verticalPlaneLinear_axis e (v a))
      _ = _ := by
        rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one]
        exact congrArg (fun n : ℕ => M^n) (mixedAxisWord_counts i j).1
  have hMixed : |mixedJet (f ∘ A) i j 0|≤((2:ℝ)^N*B)*M^i := by
    rw [mixedJet_eq_axisJet _ i j hfA]
    unfold axisJet
    have hAt : ContDiffAt ℝ (N:ℕ) f (A 0) := by rwa [map_zero]
    rw [linear_pre_iterated A hAt hij,map_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [← Real.norm_eq_abs]
    exact ((iteratedFDeriv ℝ (i+j) f 0).le_opNorm (A ∘ axis ∘ v)).trans
      (mul_le_mul (hNorm (i+j) hij) hNormProd (by positivity) (by positivity))
  exact spatialTaylorCoeff_le_of_mixedJet i j hC (by positivity) (he ▸ hMixed)

end PaperI.VerticalRibbon
