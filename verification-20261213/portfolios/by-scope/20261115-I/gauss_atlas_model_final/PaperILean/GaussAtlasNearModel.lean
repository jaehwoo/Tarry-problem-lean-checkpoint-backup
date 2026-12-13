import PaperILean.GaussAtlasExplicitWindow
import PaperILean.GaussAtlasBranchGerms
import PaperILean.GaussAtlasMatrixComparison

/-! Complete actual coefficient determinant on a quantitative neighborhood
of the manuscript's conditioned quadratic profiles. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set Metric CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (tau)
open scoped Topology

def quadraticModelLower (k : ℕ) (D : ℝ) (s : ℕ) (H : ℝ) : ℝ :=
  let q := min ((8*H^2)⁻¹) ((2*H)⁻¹^tau k/(2*D*H^s))
  H⁻¹^Fintype.card (Rows k) * min (q^tau k) ((2*H)⁻¹^tau k/2)

theorem quadraticModelLower_pos (k : ℕ) {D H : ℝ} (s : ℕ) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < quadraticModelLower k D s H := by
  unfold quadraticModelLower
  apply mul_pos (by positivity)
  apply lt_min
  · apply pow_pos
    apply lt_min <;> positivity
  · positivity

def referenceBasis (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) (c : FullIndex k) : FullCoefficients k :=
  (referenceFullEquiv k G).symm (Pi.single c 1)

private theorem model_normalPivot {k n : ℕ} (F : FullCoefficients k) (f : Polynomial ℝ) (r b d ℓ ℓz K : ℝ)
    (hF : ∀ x : ℝ, ∀ v : Tangent, normalValue k F 0 ![x,v 0,v 1] =
      f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K) :
    normalPivotLinear k n F = profileValue f K (n+1) := by
  rw [normalPivotLinear_apply]
  change normalValue k F (n+1) ![(0:ℝ),(0:Tangent) 0,(0:Tangent) 1] = _
  rw [quadraticProfile_normal F f r b d ℓ ℓz K hF]
  simp [profileValue,physicalQuadratic]

/-- The source phase model and its two actual pivots select one chart. The
same chart works for the complete normalized coefficients and independently
fixed external data in the explicit comparison window. Both inequalities
that size the comparison are inverse-polynomial in the conditioning bound. -/
theorem canonical_actualGaussAtlas_near_quadratic (k m : ℕ)
    (hk : 6 ≤ k) (hm : 2 ≤ m) (hm' : m ≤ k/2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ s : ℕ,
    ∀ (F₀ : FullCoefficients k) (f : Polynomial ℝ) (H r b d ℓ ℓz K A B C' : ℝ)
        (G : Tangent ≃L[ℝ] Tangent),
      (∀ x : ℝ, ∀ v : Tangent, normalValue k F₀ 0 ![x,v 0,v 1] =
        f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K) →
      (∀ u : Tangent, physicalQuadratic r b d (G u) = MvPolynomial.eval u (quadraticGraph A B C')) →
      F₀ ∈ physicalGaussSlice k (m-1) →
      profileValue f K (m-1)=0 → profileValue f K m≠0 → r≠0 →
      1 ≤ H → |A| ≤ H → |B| ≤ H → |C'| ≤ H → H⁻¹ ≤ |4*A*C'-B^2| →
      |profileValue f K m| ≤ H → |(profileValue f K m)⁻¹| ≤ H → |r⁻¹| ≤ H → ‖F₀‖ ≤ H →
      (∀ c : FullIndex k, ‖referenceBasis k G c‖ ≤ H) →
      let d₀ := affineModelData (2*k) (by omega) r b G
      ‖d₀‖ ≤ H →
      let q₀ := (F₀,d₀)
      let δ := quadraticModelLower k D s H
      let n := m-1
      ∃ w : Bool, ∃ M : ℝ, 1 ≤ M ∧ ∃ u : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∃ t : ℕ,
        Fintype.card (RetainedRows k w) = dimension k ∧ 0 < δ ∧
        ∀ q ∈ completeComparisonWindow k n F₀ H,
          let B₁ := M*(completeComparisonSize k n H)^u*H
          ‖q-q₀‖ ≤ min 1 (δ/(2*T*(B₁+1)^t))/B₁ →
          δ/2 ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w
            (selectedPhysicalGraph k n) (selectedGaussInverse k n) q (referenceBasis k G))| := by
  obtain ⟨D,hD,s,hModel⟩ := actual_affineGaussAtlas_conditioned k hk
  refine ⟨D,hD,s,?_⟩
  intro F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice hnz hκ hr hH hA hB hC' hΔ hκU hκI hrI hF₀ hV
    d₀ hd₀ q₀ δ n
  obtain ⟨w,C,Y,hcard,hC0,hY0,hC,hY,hRoot,hGauss,hCu,hYu,hCurv,hSmooth,hBase⟩ :=
    hModel m hm hm' F₀ f H r b d ℓ ℓz K A B C' G hF hQ hnz hκ hr hH hA hB hC' hΔ hκU
  have hκraw : normalPivotLinear k n F₀ = profileValue f K m := by
    rw [model_normalPivot F₀ f r b d ℓ ℓz K hF]
    congr 1
    dsimp only [n]
    omega
  have hκraw₀ : normalPivotLinear k n F₀ ≠ 0 := hκraw.symm ▸ hκ
  have hs := (graph_curvature_eq_raw F₀ C hSlice (hC.of_le (coe_order_le (show 2 ≤ 2*k+3 by omega)))
    hC0 hRoot hκraw₀).2
  rw [hCurv] at hs
  have hν : gaussNumeratorLinear k n F₀ = -(r * normalPivotLinear k n F₀) := by
    have hh := (eq_div_iff hκraw₀).mp hs
    linarith only [hh]
  have hκlow : H⁻¹ ≤ |normalPivotLinear k n F₀| := by
    rw [hκraw]
    have h := inv_anti₀ (abs_pos.mpr (inv_ne_zero hκ)) hκI
    simpa only [abs_inv,inv_inv] using h
  have hrlow : H⁻¹ ≤ |r| := by
    have h := inv_anti₀ (abs_pos.mpr (inv_ne_zero hr)) hrI
    simpa only [abs_inv,inv_inv] using h
  have hνlow : (H^2)⁻¹ ≤ |gaussNumeratorLinear k n F₀| := by
    rw [hν,abs_neg,abs_mul,← inv_pow,pow_two]
    exact mul_le_mul hrlow hκlow (by positivity) (abs_nonneg _)
  let W := completeComparisonWindow k n F₀ H
  have hComp := completeComparisonWindow_conditioned H hH F₀ hF₀ hκlow hνlow
  have hψ : ContDiffAt ℝ 1 (affineGaussSeed r b G) 0 := (affineGaussSeed_contDiff r b G 1).contDiffAt
  have hψ0 : affineGaussSeed r b G 0=0 := by ext i; fin_cases i <;> simp [affineGaussSeed]
  have hdC : fixedGaussSeed k (2*k) d₀ 0=0 := by
    change fixedGaussSeed k (2*k) (dataOfLinear (2*k) (by omega) (affineGaussSeedLinear r b G) G) 0=0
    rw [fixedGaussSeed_dataOfLinear]
    exact map_zero _
  have hq₀ : q₀ ∈ W := by
    have hp : 0 ≤ pivotComparisonRadius k n H := by
      have hM := pivotOperatorSize_ge_one k n
      unfold pivotComparisonRadius
      positivity
    refine ⟨⟨mem_closedBall_self hp,hSlice⟩,?_⟩
    exact (centeredData_mem d₀).mpr ⟨hd₀,hdC⟩
  have hGerm := selectedRoots_agree F₀ C Y hC0 hY0 hC.continuousAt hY.continuousAt hRoot hGauss hCu hYu
  have hY1 : ContDiffAt ℝ 1 Y (F₀,0) := hY.of_le (coe_order_le (by omega : 1 ≤ 2*k+2))
  have he := fullGaussJacobian_branch_germs (m := m) w (selectedPhysicalGraph k n) C (selectedGaussInverse k n) Y
    F₀ (affineGaussSeed r b G) G hψ hψ0 hY1 hY0 hGerm.1 hGerm.2
  have hS (a : Rows k) : ContDiffAt ℝ (2*k+1 : ℕ)
      (parametricAtlasRow k n a.1.val (selectedPhysicalGraph k n) (selectedGaussInverse k n)) (q₀,0) := by
    obtain ⟨E,hE,e,h⟩ := actualGauss_JointJetBound k n a.1.val
    have hx := h F₀ d₀ _ _ _ hComp.Hbound (hComp.parameters q₀ hq₀) (hComp.seedCenter q₀ hq₀)
      (hComp.graphCenter q₀ hq₀) (hComp.gaussCenter q₀ hq₀) (hComp.graphSmooth q₀ hq₀)
      (hComp.gaussSmooth q₀ hq₀) (hComp.graphRoot q₀ hq₀) (hComp.gaussRoot q₀ hq₀)
      (hComp.normalNonzero q₀ hq₀) (hComp.normalInverse q₀ hq₀) (hComp.curvatureNonzero q₀ hq₀)
      (hComp.curvatureInverse q₀ hq₀)
    exact hx.1.of_le (coe_order_le (Nat.le_succ (2*k+1)))
  have hext := externalGaussJacobian_affine_model (m := m) (by omega : 1 ≤ k) (n := n) rfl w
    (selectedPhysicalGraph k n) (selectedGaussInverse k n) F₀ r b G hS
  change externalGaussJacobian k n w (selectedPhysicalGraph k n) (selectedGaussInverse k n)
    q₀ (referenceBasis k G) = _ at hext
  have hB₀ : δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w (selectedPhysicalGraph k n)
      (selectedGaussInverse k n) q₀ (referenceBasis k G))| := by rw [hext,he]; exact hBase
  have hδ : 0 < δ := quadraticModelLower_pos k s hD hH
  obtain ⟨M,hM,u,T,hT,t,hstable⟩ := externalGaussJacobian_stable k n w
  refine ⟨w,M,hM,u,T,hT,t,hcard,hδ,?_⟩
  intro q hq B₁ hNear
  exact hstable _ _ _ W hComp q₀ hq₀ q hq _ H δ hH hV hδ hB₀ hNear

end PaperI.GaussAtlas
