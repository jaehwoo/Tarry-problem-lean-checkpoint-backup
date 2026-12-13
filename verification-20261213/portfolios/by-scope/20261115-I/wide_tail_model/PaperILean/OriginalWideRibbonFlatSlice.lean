import PaperILean.OriginalWideRibbonNativeDeterminant
import PaperILean.NullSliceWideAssembly

/-! Read the actual vanishing first and second graph entries on the
four-row physical slice. The mixed entry remains available as a pivot. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set Matrix OrderMSlice OrderMIncidence NullSlice
open StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology Matrix

theorem widePhysical_flat_graph {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (Γ : CoefficientSpace k × Tangent → ℝ)
    (u : FreeCoordinates (rowIndex .null hm hk)) :
    let F := zeroNormal (rowIndex .null hm hk) u
    let c := fun v => Γ (F,v)
    ContDiffAt ℝ 3 Γ (F,0) → Γ (F,0)=0 →
    (∀ᶠ p in 𝓝 (F,0), originalNormalPhase p.1 (m-1) ![Γ p,p.2 0,p.2 1]=0) →
    originalNormalPhase F m 0≠0 →
    ContDiffAt ℝ 2 c 0 ∧ HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 ∧
      wideGraphZZ c=0 := by
  dsimp only
  let F := zeroNormal (rowIndex .null hm hk) u
  let c := fun v => Γ (F,v)
  intro hΓ hΓ0 hRoot hκ
  have hOrd : (2:WithTop ℕ∞)≤3 := by exact_mod_cast (show (2:ℕ)≤3 by omega)
  have hc : ContDiffAt ℝ 2 c 0 :=
    (hΓ.of_le hOrd).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hFlat : fourGraphRows Γ F = 0 :=
    (actual_null_graph_transverse hm hk Γ u hΓ hΓ0 hRoot hκ).1.eq_of_nhds
  have h10 : spatialTaylorCoeff 1 0 c = 0 := by
    have h := congrFun hFlat (1 : Fin 4)
    have hT := coeff_tangentTaylorPolynomial 2 c hc 1 0 (by norm_num)
    change MvPolynomial.coeff (nullGraphExponent (1:Fin 4)) (tangentTaylorPolynomial 2 c) = 0 at h
    have hR : nullGraphExponent (1:Fin 4)=StrongAtlasFixedInjectivity.rowExponent 1 0 := by
      simp [nullGraphExponent,OrderMSlice.Chart.yOrders,OrderMSlice.Chart.zOrders]
    rw [hR,hT] at h
    exact h
  have h01 : spatialTaylorCoeff 0 1 c = 0 := by
    have h := congrFun hFlat (2 : Fin 4)
    have hT := coeff_tangentTaylorPolynomial 2 c hc 0 1 (by norm_num)
    change MvPolynomial.coeff (nullGraphExponent (2:Fin 4)) (tangentTaylorPolynomial 2 c) = 0 at h
    have hR : nullGraphExponent (2:Fin 4)=StrongAtlasFixedInjectivity.rowExponent 0 1 := by
      simp [nullGraphExponent,OrderMSlice.Chart.yOrders,OrderMSlice.Chart.zOrders]
    rw [hR,hT] at h
    exact h
  have h02 : spatialTaylorCoeff 0 2 c = 0 := by
    have h := congrFun hFlat (3 : Fin 4)
    have hT := coeff_tangentTaylorPolynomial 2 c hc 0 2 (by norm_num)
    change MvPolynomial.coeff (nullGraphExponent (3:Fin 4)) (tangentTaylorPolynomial 2 c) = 0 at h
    have hR : nullGraphExponent (3:Fin 4)=StrongAtlasFixedInjectivity.rowExponent 0 2 := by
      simp [nullGraphExponent,OrderMSlice.Chart.yOrders,OrderMSlice.Chart.zOrders]
    rw [hR,hT] at h
    exact h
  have hd : fderiv ℝ c 0 = 0 := by
    have hy : fderiv ℝ c 0 (Pi.single (0:Fin 2) 1) = 0 := by
      simpa [spatialTaylorCoeff,spatialSlots,iteratedFDeriv_one_apply] using h10
    have hz : fderiv ℝ c 0 (Pi.single (1:Fin 2) 1) = 0 := by
      simpa [spatialTaylorCoeff,spatialSlots,iteratedFDeriv_one_apply] using h01
    apply ContinuousLinearMap.ext
    intro v
    let e₀ : Tangent := Pi.single 0 1
    let e₁ : Tangent := Pi.single 1 1
    have hV : v = v 0 • e₀ + v 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀,e₁,Pi.single_apply]
    conv_lhs => rw [hV]
    simp [e₀,e₁,hy,hz]
  exact ⟨hc,hd ▸ (hc.differentiableAt (by norm_num)).hasFDerivAt,wideGraphZZ_of_taylor_zero h02⟩

end PaperI.WideRibbon
