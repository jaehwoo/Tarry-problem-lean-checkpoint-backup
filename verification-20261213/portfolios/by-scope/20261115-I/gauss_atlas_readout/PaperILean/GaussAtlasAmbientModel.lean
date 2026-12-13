import PaperILean.GaussAtlasAmbientRetained
import PaperILean.GaussAtlasOperator

/-! The same model chart gives the full ambient coefficient estimate and
the quantitative comparison for fixed rounded external data. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Metric StrongAtlas StrongAtlasActualConstantColumn CollarNet
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology

theorem actual_completeGaussAtlas_model_ambient (k m : ℕ) (hk : 6 ≤ k) (hm : 2 ≤ m) (hm' : m ≤ k/2) :
    ∃ (D : ℝ) (s : ℕ), 1 ≤ D ∧
    ∃ (M T : Bool → ℝ) (u t : Bool → ℕ), (∀ w, 1 ≤ M w ∧ 1 ≤ T w) ∧
    ∀ (F₀ : FullCoefficients k) (f : Polynomial ℝ) (H r b d ℓ ℓz K A B C' : ℝ) (G : Tangent ≃L[ℝ] Tangent),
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
      let δ := quadraticModelLower k D s H / 4
      let n := m-1
      let W := completeComparisonWindow k n F₀ H
      let Z := completeComparisonSize k n H
      let C := selectedPhysicalGraph k n
      let Y := selectedGaussInverse k n
      let V := referenceBasis k G
      ∃ w : Bool,
        Fintype.card (RetainedRows k w) = dimension k ∧ 0 < δ ∧
        NormalizedGaussComparison k n C Y Z W ∧
        (∀ q ∈ W, let B₁ := M w*Z^(u w)*H
          ‖q-q₀‖ ≤ min 1 (δ/(T w*(B₁+1)^(t w)))/B₁ →
          δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w C Y q V)|) ∧
        (∃ (D' : ℝ) (s' : ℕ) (ε : ℝ), 1 ≤ D' ∧ 0 < ε ∧
          ∀ (a : NonconstantCoefficients k) (data : GaussData (2*k)),
            (zeroInsert (zeroIndex k) a,data) ∈ ball q₀ ε →
            (δ/2)/(1+D'*(H+1)^(s'+1)) ≤
              |atlasDet (retainedCoefficientGauge k w) (actualGaussStandardJacobian k m w a data)|) := by
  obtain ⟨D,hD,s,M,T,u,t,hM,hT,hMain⟩ := uniform_actualGaussAtlas_near_quadratic k m hk hm hm'
  refine ⟨D,s,hD,M,T,u,t,fun w => ⟨hM w,hT w⟩,?_⟩
  intro F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice h0 hκ hr hH hA hB hC' hΔ hκU hκI hrI hF₀ hG
    d₀ hd₀ q₀ δ n W Z C Y V
  obtain ⟨w,hcard,hδ,hW,hNear⟩ :=
    hMain F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice h0 hκ hr hH hA hB hC' hΔ hκU hκI hrI hF₀ hG hd₀
  have hδ' : 0 < δ := div_pos (quadraticModelLower_pos k s hD hH) (by norm_num)
  have hNear' (q : GaussParameters k (GaussData (2*k))) (hq : q∈W) :
      let B₁ := M w*Z^(u w)*H
      ‖q-q₀‖ ≤ min 1 (δ/(T w*(B₁+1)^(t w)))/B₁ →
      δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w C Y q V)| := by
    intro B₁ hClose
    have hClose' : ‖q-q₀‖ ≤ min 1 ((quadraticModelLower k D s H/2)/(2*T w*(B₁+1)^(t w)))/B₁ := by
      have hEq : (quadraticModelLower k D s H/2)/(2*T w*(B₁+1)^(t w)) =
        δ/(T w*(B₁+1)^(t w)) := by dsimp [δ]; ring
      rwa [hEq]
    simpa [δ,div_div,show (2:ℝ)*2=4 by norm_num] using hNear q hq hClose'
  have hSeed0 : fixedGaussSeed k (2*k) d₀ 0=0 := by
    change fixedGaussSeed k (2*k) (dataOfLinear (2*k) (by omega) (affineGaussSeedLinear r b G) G) 0=0
    rw [fixedGaussSeed_dataOfLinear]
    exact map_zero _
  have hRad : 0 ≤ pivotComparisonRadius k n H := by
    have hP := pivotOperatorSize_ge_one k n
    unfold pivotComparisonRadius
    positivity
  have hq₀ : q₀ ∈ W := ⟨⟨mem_closedBall_self hRad,hSlice⟩,(centeredData_mem d₀).mpr ⟨hd₀,hSeed0⟩⟩
  have hBase := hNear' q₀ hq₀ (by
    rw [sub_self,norm_zero]
    have := hM w
    have := hT w
    have := hW.Hbound
    positivity)
  have hS := normalizedGaussComparison_jointRows hW hq₀
  exact ⟨w,hcard,hδ',hW,hNear',actual_completeGaussAtlas_ambient_lower hm w q₀ G H δ hH hδ' hG hS hBase⟩

end PaperI.GaussAtlas

