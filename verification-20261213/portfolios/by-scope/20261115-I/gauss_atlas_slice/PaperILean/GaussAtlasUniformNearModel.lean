import PaperILean.GaussAtlasNearModel
import PaperILean.GaussAtlasBranchGerms

/-! Uniform chart constants are chosen before the model, coefficient data,
external jets or scales. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Metric Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology

private theorem raw_model_conditioning {k m : ℕ} (hm : 2 ≤ m)
    (F : FullCoefficients k) (f : Polynomial ℝ) (H r b d ℓ ℓz K A B C' : ℝ)
    (G : Tangent ≃L[ℝ] Tangent)
    (hF : ∀ x : ℝ, ∀ v : Tangent, normalValue k F 0 ![x,v 0,v 1] =
      f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K)
    (hQ : ∀ u : Tangent, physicalQuadratic r b d (G u) = MvPolynomial.eval u (quadraticGraph A B C'))
    (hSlice : F ∈ physicalGaussSlice k (m-1)) (h0 : profileValue f K (m-1)=0)
    (hκ : profileValue f K m≠0) (hr : r≠0)
    (hκI : |(profileValue f K m)⁻¹| ≤ H) (hrI : |r⁻¹| ≤ H) :
    H⁻¹ ≤ |normalPivotLinear k (m-1) F| ∧ (H^2)⁻¹ ≤ |gaussNumeratorLinear k (m-1) F| := by
  let n := m-1
  have hn : n+1=m := by dsimp [n]; omega
  have hN : 1 ≤ n := by dsimp [n]; omega
  have hκ' : profileValue f K (n+1) ≠ 0 := by rwa [hn]
  have hκraw : normalPivotLinear k n F = profileValue f K m := by
    rw [normalPivotLinear_apply]
    change normalValue k F (n+1) ![(0:ℝ),(0:Tangent) 0,(0:Tangent) 1] = _
    rw [quadraticProfile_normal F f r b d ℓ ℓz K hF]
    simp [profileValue,physicalQuadratic,hn,show m≠0 by omega]
  have hkn : normalPivotLinear k n F ≠ 0 := hκraw.symm ▸ hκ
  obtain ⟨C,Y,hC0,hY0,hC,hY,hRoot,hGauss,hCu,hYu,hM⟩ :=
    actualQuadraticGaussModel n 2 hN (by decide) F f r b d ℓ ℓz K A B C' G hF hQ h0 hκ' hr
  have h := (graph_curvature_eq_raw F C hSlice (hC.of_le (by exact_mod_cast Nat.le_succ 2)) hC0 hRoot hkn).2
  rw [hM.curvature.self_of_nhds] at h
  have hν : gaussNumeratorLinear k n F = -(r * normalPivotLinear k n F) := by
    have hh := (eq_div_iff hkn).mp h
    linarith only [hh]
  have hkl : H⁻¹ ≤ |normalPivotLinear k n F| := by
    rw [hκraw]
    have h := inv_anti₀ (abs_pos.mpr (inv_ne_zero hκ)) hκI
    simpa only [abs_inv,inv_inv] using h
  have hrl : H⁻¹ ≤ |r| := by
    have h := inv_anti₀ (abs_pos.mpr (inv_ne_zero hr)) hrI
    simpa only [abs_inv,inv_inv] using h
  refine ⟨hkl,?_⟩
  rw [hν,abs_neg,abs_mul,← inv_pow,pow_two]
  apply mul_le_mul hrl hkl _ (abs_nonneg _)
  exact inv_nonneg.mpr ((abs_nonneg _).trans hκI)

/-- The uniform explicit comparison of the complete canonical Jacobian.
The functions giving the constants depend only on the degree, order and
Boolean chart, independently of all phase and strip data. -/
theorem uniform_actualGaussAtlas_near_quadratic (k m : ℕ) (hk : 6 ≤ k) (hm : 2 ≤ m) (hm' : m ≤ k/2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ s : ℕ,
    ∃ (M T : Bool → ℝ) (u t : Bool → ℕ), (∀ w, 1 ≤ M w) ∧ (∀ w, 1 ≤ T w) ∧
    ∀ (F₀ : FullCoefficients k) (f : Polynomial ℝ) (H r b d ℓ ℓz K A B C' : ℝ)
        (G : Tangent ≃L[ℝ] Tangent),
      (∀ x : ℝ, ∀ v : Tangent, normalValue k F₀ 0 ![x,v 0,v 1] =
        f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K) →
      (∀ v : Tangent, physicalQuadratic r b d (G v) = MvPolynomial.eval v (quadraticGraph A B C')) →
      F₀ ∈ physicalGaussSlice k (m-1) →
      profileValue f K (m-1)=0 → profileValue f K m≠0 → r≠0 →
      1 ≤ H → |A| ≤ H → |B| ≤ H → |C'| ≤ H → H⁻¹ ≤ |4*A*C'-B^2| →
      |profileValue f K m| ≤ H → |(profileValue f K m)⁻¹| ≤ H → |r⁻¹| ≤ H → ‖F₀‖ ≤ H →
      (∀ c : FullIndex k, ‖referenceBasis k G c‖ ≤ H) →
      let d₀ := affineModelData (2*k) (by omega) r b G
      ‖d₀‖ ≤ H →
      let q₀ := (F₀,d₀)
      let δ := quadraticModelLower k D s H / 2
      let n := m-1
      ∃ w : Bool,
        Fintype.card (RetainedRows k w) = dimension k ∧ 0 < δ ∧
        NormalizedGaussComparison k n (selectedPhysicalGraph k n) (selectedGaussInverse k n)
          (completeComparisonSize k n H) (completeComparisonWindow k n F₀ H) ∧
        (∀ q ∈ completeComparisonWindow k n F₀ H,
          let B₁ := M w*(completeComparisonSize k n H)^(u w)*H
          ‖q-q₀‖ ≤ min 1 (δ/(2*T w*(B₁+1)^(t w)))/B₁ →
          δ/2 ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w
            (selectedPhysicalGraph k n) (selectedGaussInverse k n) q (referenceBasis k G))|) := by
  classical
  obtain ⟨D,hD,s,hMain⟩ := canonical_actualGaussAtlas_near_quadratic k m hk hm hm'
  choose M hM u T hT t hStable using fun w : Bool => externalGaussJacobian_stable k (m-1) w
  refine ⟨D,hD,s,M,T,u,t,hM,hT,?_⟩
  intro F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice h0 hκ hr hH hA hB hC' hΔ hκU hκI hrI hF₀ hV d₀ hd₀ q₀ δ n
  let W := completeComparisonWindow k n F₀ H
  let Z := completeComparisonSize k n H
  obtain ⟨hκL,hνL⟩ := raw_model_conditioning hm F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice h0 hκ hr hκI hrI
  have hComp : NormalizedGaussComparison k n (selectedPhysicalGraph k n) (selectedGaussInverse k n) Z W :=
    completeComparisonWindow_conditioned H hH F₀ hF₀ hκL hνL
  have hD0 : fixedGaussSeed k (2*k) d₀ 0=0 := by
    change fixedGaussSeed k (2*k) (dataOfLinear (2*k) (by omega) (affineGaussSeedLinear r b G) G) 0=0
    rw [fixedGaussSeed_dataOfLinear]
    exact map_zero _
  have hRad : 0 ≤ pivotComparisonRadius k n H := by
    have hM := pivotOperatorSize_ge_one k n
    unfold pivotComparisonRadius
    positivity
  have hq₀ : q₀ ∈ W := ⟨⟨mem_closedBall_self hRad,hSlice⟩,(centeredData_mem d₀).mpr ⟨hd₀,hD0⟩⟩
  obtain ⟨w,M',hM',u',T',hT',t',hcard,hδ,hOld⟩ :=
    hMain F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice h0 hκ hr hH hA hB hC' hΔ hκU hκI hrI hF₀ hV hd₀
  have hBase : δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w
      (selectedPhysicalGraph k n) (selectedGaussInverse k n) q₀ (referenceBasis k G))| := by
    apply hOld q₀ hq₀
    rw [sub_self,norm_zero]
    have hZ := hComp.Hbound
    change 0 ≤ min 1 (quadraticModelLower k D s H/(2*T'*(M'*Z^u'*H+1)^t'))/(M'*Z^u'*H)
    positivity
  have hδ' : 0 < δ := by dsimp [δ]; positivity
  refine ⟨w,hcard,hδ',hComp,?_⟩
  intro q hq B₁ hClose
  exact hStable w _ _ Z W hComp q₀ hq₀ q hq _ H δ hH hV hδ' hBase hClose

end PaperI.GaussAtlas
