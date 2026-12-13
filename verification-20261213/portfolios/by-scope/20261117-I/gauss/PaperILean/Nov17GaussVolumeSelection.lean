import PaperILean.Nov17GaussVolumeOutput
import PaperILean.Nov17GaussAtlasSeparateSeedBudget
import PaperILean.GaussAtlasPolynomialRates

/-! Select the exact native chart at a long original Gauss strip endpoint. -/

noncomputable section
namespace PaperI.GaussVolume

open Filter Set MeasureTheory GaussAtlas CollarNet StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete OrderMSlice OrderMIncidence
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open ParentLift (coefficientsInDegree)
open scoped BigOperators ENNReal Topology

/-- The numerical I2686 inputs read from the actual stopped comparator and
the signed centerline slope at a point of the actual strip. -/
structure GaussEndpointAtlasModel (k m : ℕ) (F : FullCoefficients k)
    (dir : Fin 4) (T H B ρ : ℝ) where
  F₀ : FullCoefficients k
  f : Polynomial ℝ
  r : ℝ
  b : ℝ
  d : ℝ
  ℓ : ℝ
  ℓz : ℝ
  K : ℝ
  A' : ℝ
  B' : ℝ
  C' : ℝ
  hr : r≠0
  model : ∀ x : ℝ, ∀ v : Tangent, normalValue k F₀ 0 ![x,v 0,v 1] =
    f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K
  reference : ∀ v : Tangent, physicalQuadratic r b d (matchedGaussStripReference dir T r b hr v) =
    MvPolynomial.eval v (quadraticGraph A' B' C')
  model_slice : F₀∈physicalGaussSlice k (m-1)
  defect : ‖F-F₀‖≤ρ
  profile_stop : profileValue f K (m-1)=0
  profile_regular : profileValue f K m≠0
  reference_quad_a : |A'|≤H
  reference_quad_b : |B'|≤H
  reference_quad_c : |C'|≤H
  reference_quad_det : H⁻¹≤|4*A'*C'-B'^2|
  normal_upper : |profileValue f K m|≤H
  normal_inverse : |(profileValue f K m)⁻¹|≤H
  curvature_inverse : |r⁻¹|≤H
  model_norm : ‖F₀‖≤H
  reference_basis : ∀ i : IteratedNormalFiltrationBasis.FullIndex k,
    ‖referenceBasis k (matchedGaussStripReference dir T r b hr) i‖≤H
  reference_norm : ‖(matchedGaussStripReference dir T r b hr : Tangent→L[ℝ] Tangent)‖≤B
  reference_inverse_norm : ‖((matchedGaussStripReference dir T r b hr).symm : Tangent→L[ℝ] Tangent)‖≤B
  data_norm : ∀ hk : 1≤2*k, ‖affineModelData (2*k) hk r b (matchedGaussStripReference dir T r b hr)‖+1≤H

open private PaperI.GaussAtlas.model_normalPivot from PaperILean.GaussAtlasNearModel in
theorem GaussEndpointAtlasModel.complete_comparison {k m : ℕ}
    (hk : 6≤k) (hm : 2≤m) (hmk : m≤k/2) {F : FullCoefficients k} {dir : Fin 4} {T H B ρ : ℝ} (hH : 1≤H)
    (M : GaussEndpointAtlasModel k m F dir T H B ρ) :
    NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
      (completeComparisonSize k (m-1) H) (completeComparisonWindow k (m-1) M.F₀ H) := by
  let n := m-1
  have hκ : normalPivotLinear k n M.F₀ = profileValue M.f M.K m := by
    rw [PaperI.GaussAtlas.model_normalPivot M.F₀ M.f M.r M.b M.d M.ℓ M.ℓz M.K M.model]
    rw [show n+1=m by dsimp [n]; omega]
  have hκ' : normalPivotLinear k n M.F₀≠0 := hκ.symm ▸ M.profile_regular
  have hκL : H⁻¹≤|normalPivotLinear k n M.F₀| := by
    rw [hκ]
    have h := inv_anti₀ (abs_pos.mpr (inv_ne_zero M.profile_regular)) M.normal_inverse
    simpa only [abs_inv,inv_inv] using h
  have hrL : H⁻¹≤|M.r| := by
    have h := inv_anti₀ (abs_pos.mpr (inv_ne_zero M.hr)) M.curvature_inverse
    simpa only [abs_inv,inv_inv] using h
  obtain ⟨D,hD,s,hModel⟩ := actual_affineGaussAtlas_conditioned k hk
  obtain ⟨w,c,y,_,hc0,_,hcd,_,hcR,_,_,_,hr,_⟩ := hModel m hm hmk M.F₀ M.f H M.r M.b M.d
    M.ℓ M.ℓz M.K M.A' M.B' M.C' (matchedGaussStripReference dir T M.r M.b M.hr)
    M.model M.reference M.profile_stop M.profile_regular M.hr hH M.reference_quad_a M.reference_quad_b
    M.reference_quad_c M.reference_quad_det M.normal_upper
  have hcd₂ : ContDiffAt ℝ 2 c (M.F₀,0) := hcd.of_le
    (coe_order_le (by omega : 2≤2*k+3))
  have hCurv := (graph_curvature_eq_raw M.F₀ c M.model_slice hcd₂ hc0 hcR hκ').2
  rw [hr] at hCurv
  have hRaw : gaussNumeratorLinear k n M.F₀ = -(M.r*normalPivotLinear k n M.F₀) := by
    linarith only [(eq_div_iff hκ').mp hCurv]
  have hνL : (H^2)⁻¹≤|gaussNumeratorLinear k n M.F₀| := by
    rw [hRaw,abs_neg,abs_mul,← inv_pow,pow_two]
    exact mul_le_mul hrL hκL (by positivity) (abs_nonneg _)
  exact completeComparisonWindow_conditioned H hH M.F₀ M.model_norm hκL hνL

def GaussianLongRounded {k : ℕ} (Q L W c B ε : ℝ) (dir : Fin 4) (Γ : ℝ → ℝ)
    (s₀ : ℝ) (hk : 1≤2*k) (d : GaussData (2*k)) : Prop :=
  ∃ z∈stripCenterlineCatalogue (2*k) Q L W c, ∃ y∈stripReferenceCatalogue B ε,
    d=finiteGaussStripData (2*k) hk dir (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z)
      (roundedBoxPoint (fun _ => ε) y) ∧
    ∀ j : Fin (2*k), |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z j-
      stripCenterlineTaylor (2*k) Γ s₀ j|<stripCenterlineMesh (2*k) L W c j

structure GaussNativeEndpointChart (k m : ℕ) (hmk : m≤k/2)
    (F₀ : FullCoefficients k) (a : NonconstantCoefficients k)
    (H B Q L W c ε ρ : ℝ) where
  w : Bool
  data : GaussData (2*k)
  reference : Tangent ≃L[ℝ] Tangent
  catalogue : ∀ hk : 1≤2*k, data∈finiteGaussStripCatalogue (2*k) hk Q L W c B ε
  reference_readout : fixedGaussReference (2*k) data=(reference : Tangent→L[ℝ] Tangent)
  reference_norm : ‖(reference : Tangent→L[ℝ] Tangent)‖≤H
  reference_inverse_norm : ‖(reference.symm : Tangent→L[ℝ] Tangent)‖≤H
  window : (zeroInsert (zeroIndex k) a,data)∈completeComparisonWindow k (m-1) F₀ H
  determinant : ∀ hm : 2≤m,
    let n := gaussOrder k m hmk
    let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
    let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
    let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
    let eI := physicalGaussInputRows k n.val hdeg hn
    let eO := physicalGaussOutputRows k n (by omega) hg w
    ρ≤|atlasDet (sliceComplementEquiv eO eI (retainedCoefficientGauge k w))
      (actualGaussSliceJacobian (m:=m) n hn hdeg hg w a data reference)|

/-- Select the actual chart with the exact fixed normalizations. The ordinary
chart's head-k catalogue is applied at the subsequent long readout. -/
theorem published_gauss_native_endpoint_charts (k m b₀ : ℕ)
    (hk : 6≤k) (hm : 2≤m) (hmk : m≤k/2) :
    ∃ E A : ℕ, 0<E ∧ 0<A ∧
    (∀ (P H : ℝ), 2≤P → 1≤H → H≤P^b₀ → (P^E)⁻¹≤pivotComparisonRadius k (m-1) H) ∧
    ∀ (bQ : ℕ) (P H B Q L W : ℝ), 2≤P → 1≤H → H≤P^b₀ → 1≤B → 2*B≤H → 0≤Q → Q≤P^bQ →
      1≤W → W≤L →
    let ρ := (P^E)⁻¹
    let ε := (P^A)⁻¹
    let c := ε/2
    ∀ {Ω : Type*} [MeasurableSpace Ω] (S : OriginalBorelStripFamily Ω)
      (ω : Ω) (_hPrep : S.PhysicalPreparedAt (2*k) Q L ω) (s₀ : ℝ),
      s₀∈Icc (S.left ω) (S.right ω) →
    ∀ (a : NonconstantCoefficients k) (M : GaussEndpointAtlasModel k m (zeroInsert (zeroIndex k) a)
      (S.direction ω) (deriv (fun x => S.graph (ω,x)) s₀) H B ρ),
      zeroInsert (zeroIndex k) a∈physicalGaussSlice k (m-1) →
      ∃ T : GaussNativeEndpointChart k m hmk M.F₀ a H B Q L W c ε ρ,
        (P^(A+bQ+1)≤L ∧ GaussianLongRounded Q L W c B ε (S.direction ω)
          (fun x => S.graph (ω,x)) s₀ (by omega) T.data) ∨
        (L≤P^(A+bQ+1) ∧ ∃ x : ℝ, fixedGaussSeed k (2*k) T.data = stripFirstLinear (S.direction ω) x ∧
          |x-deriv (fun x => S.graph (ω,x)) s₀|<c*W/L ∧
          ∀ j : Fin (2*k), 1≤j.val →
            |stripCenterlineTaylor (2*k) (fun x => S.graph (ω,x)) s₀ j| ≤
              P^(bQ+(A+bQ+1))*W/L^(j.val+1)) := by
  obtain ⟨E,A,hE,hA,C₃,e₃,hC₃,hRho,hExists⟩ := published_paperI_complete_gauss_atlas_separate_seed_budget k m b₀ hk hm hmk
  refine ⟨E,A,hE,hA,hRho,?_⟩
  intro bQ P H B Q L W hP hH hHP hB hBH hQ hQP hW hWL ρ ε c Ω _ S ω hPrep s₀ hs a M hSlice
  have hN : 1≤2*k := by omega
  obtain ⟨w,d,hd,R,_,_,_,hR,hRN,hRi,hWin,_,_,hDet,_,hRound⟩ :=
    (hExists bQ P H B Q L W hP hH hHP hB hBH hQ hQP hW hWL).2.2 (Ω := Ω) S ω hPrep s₀ hs a M.F₀ M.f M.r M.b M.d M.ℓ M.ℓz M.K M.A' M.B' M.C' M.hr M.model
      M.reference M.model_slice hSlice M.defect M.profile_stop M.profile_regular M.reference_quad_a
      M.reference_quad_b M.reference_quad_c M.reference_quad_det M.normal_upper M.normal_inverse M.curvature_inverse
      M.model_norm M.reference_basis M.reference_norm M.reference_inverse_norm (M.data_norm hN)
  exact ⟨⟨w,d,R,fun _ => hd,hR,hRN,hRi,hWin,fun _ => hDet⟩,hRound⟩

theorem GaussNativeEndpointChart.long_tag {k m : ℕ} (hk : 6≤k) (_hm : 2≤m) {hmk : m≤k/2}
    {F₀ : FullCoefficients k} {a : NonconstantCoefficients k} {H B Q L W c ε ρ : ℝ}
    (T : GaussNativeEndpointChart k m hmk F₀ a H B Q L W c ε ρ)
    (hReg : regularGaussPhase k (m-1) (zeroInsert (zeroIndex k) a))
    {dir : Fin 4} {Γ : ℝ→ℝ} {s₀ : ℝ}
    (hLong : GaussianLongRounded Q L W c B ε dir Γ s₀ (by omega) T.data) :
    ∃ tag : NativeTag (chartCatalogue k (by omega) T.w Q L W c B ε),
      tag.reference=T.reference ∧ actualGaussOutput k m T.w T.data =ᶠ[𝓝 a] actualGaussOutput k m T.w tag.val := by
  cases hw : T.w
  · obtain ⟨z,hz,y,hy,he,_⟩ := hLong
    obtain ⟨_,hY0,hC,hY⟩ := regularGaussPhase_selected_roots (zeroInsert (zeroIndex k) a) hReg (2*k+1) (by omega)
    obtain ⟨d,hd,hRef,heq⟩ := gridPrefix_of_rounded_data (m:=m) (by omega : 1≤k) dir Q L W c B ε z y hz hy a
      hY0 (hY.of_le (coe_order_le (Nat.le_succ _))) (hC.of_le (coe_order_le (by omega : 2*k≤(2*k+1)+1)))
    have hd' : d∈chartCatalogue k (by omega) false Q L W c B ε := hd
    have hRef' : fixedGaussReference (2*k) d=(T.reference : Tangent→L[ℝ] Tangent) :=
      (hRef.trans (congrArg (fixedGaussReference (2*k)) he.symm)).trans T.reference_readout
    refine ⟨NativeTag.of_mem hd' T.reference hRef',NativeTag.of_mem_reference hd' T.reference hRef',?_⟩
    exact he ▸ heq
  · have hd : T.data∈chartCatalogue k (by omega) true Q L W c B ε := T.catalogue (by omega)
    refine ⟨NativeTag.of_mem hd T.reference T.reference_readout,
      NativeTag.of_mem_reference hd T.reference T.reference_readout,?_⟩
    exact Filter.EventuallyEq.rfl

end PaperI.GaussVolume
