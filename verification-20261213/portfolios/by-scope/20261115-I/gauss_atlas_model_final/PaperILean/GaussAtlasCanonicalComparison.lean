import PaperILean.GaussAtlasRootSelection
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The common normalized comparison has no hidden IFT radius. The two
true pivots at each normalized base come from raw linear coefficients. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Metric Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

private theorem normalAtZero_dx {k n : ℕ} (F : FullCoefficients k) :
    fderiv ℝ (normalValue k F n) 0 (![1,0,0] : Fin 3 → ℝ) = normalPivotLinear k n F := by
  let L : ℝ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![1,0,0]
  have hLa (t : ℝ) : L t = ![t,0,0] := by
    ext i
    fin_cases i <;> simp [L]
  have hLine : HasDerivAt (fun t => (![t,0,0] : Fin 3 → ℝ)) ![1,0,0] 0 := by
    have h : HasDerivAt L (L 1) 0 := L.hasFDerivAt.hasDerivAt
    rw [hLa] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => (hLa t).symm))
  have hz : (![0,0,0] : Fin 3 → ℝ)=0 := by ext i; fin_cases i <;> rfl
  have hd := ((normalValue_contDiff k F n 1).differentiable (by norm_num)).differentiableAt (x := 0)
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hz.symm
  rw [normalPivotLinear_apply]
  exact he.deriv.symm.trans (normalValue_hasDerivAt_x k F n 0 0).deriv

theorem graph_curvature_eq_raw {k n : ℕ} (F : FullCoefficients k)
    (C : FullCoefficients k × Tangent → ℝ) (hF : F ∈ physicalGaussSlice k n)
    (hC : ContDiffAt ℝ 2 C (F,0)) (hC0 : C (F,0)=0)
    (hR : ∀ᶠ q in 𝓝 (F,(0:Tangent)), physicalScalar n C q=0)
    (hκ : normalPivotLinear k n F ≠ 0) :
    graphDy C F 0=0 ∧
      fderiv ℝ (graphDy C F) 0 yDirection = -gaussNumeratorLinear k n F / normalPivotLinear k n F := by
  let c := fun v : Tangent => C (F,v)
  let G := normalValue k F n
  have hI : ContDiffAt ℝ 2 (fun v : Tangent => (F,v)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hc : ContDiffAt ℝ 2 c 0 := hC.comp 0 hI
  have hRoot : ∀ᶠ v in 𝓝 (0:Tangent), G (originalNormalLift c v)=0 := hI.continuousAt.eventually hR
  have hx : originalNormalLift c 0 = 0 := by
    ext i
    fin_cases i <;> simp [originalNormalLift,c,hC0]
  have hG : ContDiffAt ℝ 2 G (originalNormalLift c 0) := (normalValue_contDiff k F n 2).contDiffAt
  have hk0 : normalValue k F (n+1) 0≠0 := by
    simpa [normalPivotLinear,rawGaussConstraints,rawPhysicalFourJet] using hκ
  have hrows := (actual_physicalGauss_four_rows F 0 hC hC0 hR hk0 ((physicalGaussSlice_mem F).mp hF)).1
  have hy : fderiv ℝ c 0 yDirection=0 := congrFun hrows (1 : Fin 4)
  refine ⟨hy,?_⟩
  have hB : originalNormalLiftLinear c 0 yDirection = fullPhysicalY := by
    rw [originalNormalLiftLinear_apply,hy]
    ext j
    fin_cases j <;> simp [fullPhysicalY,yDirection]
  have hi := originalNormal_root_second_identity G c 0 yDirection yDirection hG hc hRoot
  rw [hx,hB,normalAtZero_dx] at hi
  change fderiv ℝ (fderiv ℝ G) 0 fullPhysicalY fullPhysicalY +
    fderiv ℝ (fderiv ℝ c) 0 yDirection yDirection * normalPivotLinear k n F = 0 at hi
  change fderiv ℝ (fun v => fderiv ℝ c v yDirection) 0 yDirection = _
  rw [originalGauss_partial_fderiv c 0 yDirection yDirection hc]
  apply (eq_div_iff hκ).mpr
  rw [gaussNumeratorLinear_apply]
  linarith

/-- The convex normalized comparison uses the same actual coefficient/point
functions at every point, with quantitative pivot data read directly from
the complete coefficient vector. -/
theorem canonical_normalized_comparison (k n : ℕ) (H : ℝ)
    (K : Set (GaussParameters k (GaussData (2*k))))
    (hK : Convex ℝ K) (hH : 1 ≤ H)
    (hb : ∀ q ∈ K, ‖(q,(0:Tangent))‖ ≤ H)
    (hSeed : ∀ q ∈ K, readGaussSeed k (2*k) (q,0) = 0)
    (hF : ∀ q ∈ K, q.1 ∈ physicalGaussSlice k n)
    (hκ : ∀ q ∈ K, normalPivotLinear k n q.1 ≠ 0)
    (hκinv : ∀ q ∈ K, |(normalPivotLinear k n q.1)⁻¹| ≤ H)
    (hyy : ∀ q ∈ K, gaussNumeratorLinear k n q.1 ≠ 0)
    (hyyRatio : ∀ q ∈ K, |normalPivotLinear k n q.1/gaussNumeratorLinear k n q.1| ≤ H) :
    NormalizedGaussComparison k n (selectedPhysicalGraph k n) (selectedGaussInverse k n) H K := by
  let C := selectedPhysicalGraph k n
  let Y := selectedGaussInverse k n
  have hκ' (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) :
      normalEquation k (n+1) ((q.1,0),0) ≠ 0 := by
    rw [← normalPivotLinear_apply]
    exact hκ q hq
  have hB (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) :=
    selectedPhysicalGraph_at_normalized k n (2*k+3) (by omega) q.1 (physicalGaussSlice_root q.1 (hF q hq)) (hκ' q hq)
  have hR (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) :=
    graph_curvature_eq_raw q.1 C (hF q hq) ((hB q hq).2.1.of_le (coe_order_le (show 2 ≤ 2*k+3 by omega)))
      (hB q hq).1 (hB q hq).2.2.1 (hκ q hq)
  have hr (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) :
      fderiv ℝ (graphDy C q.1) 0 yDirection ≠ 0 := by
    rw [(hR q hq).2]
    exact div_ne_zero (neg_ne_zero.mpr (hyy q hq)) (hκ q hq)
  have hY (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) :=
    selectedGaussInverse_at_normalized k n (2*k+2) (by omega) q.1 (hB q hq).2.1 (hR q hq).1 (hr q hq)
  refine ⟨hK,hH,hb,hSeed,fun q hq => (hB q hq).1,fun q hq => (hY q hq).1,
    fun q hq => (hB q hq).2.1,fun q hq => (hY q hq).2.1,
    fun q hq => (hB q hq).2.2.1,fun q hq => (hY q hq).2.2.1,hκ',?_,hr,?_⟩
  · intro q hq
    rw [← normalPivotLinear_apply]
    exact hκinv q hq
  · intro q hq
    change |(fderiv ℝ (graphDy C q.1) 0 yDirection)⁻¹| ≤ H
    rw [(hR q hq).2,inv_div,div_neg,abs_neg]
    exact hyyRatio q hq

end PaperI.GaussAtlas
