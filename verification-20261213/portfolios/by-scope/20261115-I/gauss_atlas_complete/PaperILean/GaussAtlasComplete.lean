import PaperILean.GaussAtlasSliceActual
import PaperILean.GaussAtlasUniformNearModel

/-! Complete actual Gauss atlas with the literal physical normalization
slice and the independently fixed external and graph Taylor data. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Metric StrongAtlas StrongAtlasActualConstantColumn CollarNet
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open NormalFiltrationComplete (Orders)
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology

theorem actualGaussOutput_differentiable {k m : ℕ} (w : Bool) (a : NonconstantCoefficients k)
    (d : GaussData (2*k)) (H : ℝ) (W : Set (GaussParameters k (GaussData (2*k))))
    (hW : NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) H W)
    (hq : (zeroInsert (zeroIndex k) a,d) ∈ W) :
    DifferentiableAt ℝ (actualGaussOutput k m w d) a := by
  let F := zeroInsert (zeroIndex k) a
  let q : GaussParameters k (GaussData (2*k)) := (F,d)
  let C := selectedPhysicalGraph k (m-1)
  let Y := selectedGaussInverse k (m-1)
  let ψ := fixedGaussSeed k (2*k) d
  let R := fixedGaussReference (2*k) d
  have hSeed0 : ψ 0=0 := (fixedGaussSeed_applies k (2*k) F d 0).trans (hW.seedCenter q hq)
  have hSeed : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0 := by
    let I : Tangent → GaussJointInput k (GaussData (2*k)) := fun u => ((0,d),u)
    have hI : ContDiff ℝ (2*k+1 : ℕ) I := contDiff_const.prodMk contDiff_id
    exact ((readGaussSeed_polynomial_bound k (2*k) (2*k+1)).1.comp hI).contDiffAt
  have hCs : ContDiffAt ℝ (2*k+1 : ℕ) C (F,0) := (hW.graphSmooth q hq).of_le
    (coe_order_le (show 2*k+1 ≤ 2*k+3 by omega))
  have hYs : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,ψ 0) := by
    rw [hSeed0]
    exact (hW.gaussSmooth q hq).of_le (coe_order_le (Nat.le_succ (2*k+1)))
  have hCY : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (ψ 0)) := by
    have h0 : Y (F,0)=0 := hW.gaussCenter q hq
    rw [hSeed0,show sectionGaussY Y F 0=0 by ext i; fin_cases i <;> simp [sectionGaussY,h0]]
    exact hCs
  have hFull := fullGaussAtlas_contDiffAt (m := m) w C Y ψ R F hSeed hYs hCs hCY
  exact (gaussAtlas_fderiv w C Y ψ R a hFull).differentiableAt

/-- A quantitative bound on the actual physical slice. Only the global
constant and precisely the four stated physical normalization coordinates
are deleted. The derivative is the derivative of the literal restricted map. -/
theorem actual_physicalGaussSlice_conditioned (k : ℕ) (w : Bool) :
    ∃ (C₁ C₂ : ℝ) (e₁ e₂ : ℕ), 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
    ∀ {m : ℕ} (hm : 2 ≤ m) (n : Orders k) (hnm : n.val=m-1) (hn : 1 ≤ n.val)
      (hdeg : n.val+2 ≤ k) (hg : 2 ≤ k-2*n.val) (a : NonconstantCoefficients k) (d : GaussData (2*k))
      (G R : Tangent ≃L[ℝ] Tangent) (H Z δ : ℝ) (W : Set (GaussParameters k (GaussData (2*k)))),
      NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) Z W →
      (zeroInsert (zeroIndex k) a,d) ∈ W → zeroInsert (zeroIndex k) a ∈ physicalGaussSlice k n.val →
      1 ≤ H → (∀ c, ‖referenceBasis k G c‖ ≤ H) →
      fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent) →
      ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H → ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H →
      δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k (m-1) w (selectedPhysicalGraph k (m-1))
        (selectedGaussInverse k (m-1)) (zeroInsert (zeroIndex k) a,d) (referenceBasis k G))| →
      let eI := physicalGaussInputRows k n.val hdeg hn
      let eO := physicalGaussOutputRows k n (by omega) hg w
      let e := retainedCoefficientGauge k w
      let ρ := δ/(1+C₁*(H+1)^(e₁+1))
      Fintype.card (EmbeddingComplement eI) = dimension k-4 ∧ Fintype.card (EmbeddingComplement eO) = dimension k-4 ∧
      ρ ≤ |atlasDet e (actualGaussStandardJacobian k m w a d)| ∧
      ρ/(1+C₂*(6*H^2+1)^(e₂+1))/((n.val.factorial : ℝ)^4*Z^4) ≤
        |atlasDet (sliceComplementEquiv eO eI e) (actualGaussSliceJacobian (m := m) n hn hdeg hg w a d R)| := by
  obtain ⟨C₁,hC₁,e₁,hInput⟩ := actualGaussStandardJacobian_bound_from_reference k w
  obtain ⟨C₂,hC₂,e₂,hOutput⟩ := actualRestoredGaussJacobian_det_lower k w
  refine ⟨C₁,C₂,e₁,e₂,hC₁,hC₂,?_⟩
  intro m hm n hnm hn hdeg hg a d G R H Z δ W hW hq hSlice hH hG hR hRH hRiH hDet eI eO e ρ
  have hD := actualGaussOutput_differentiable w a d Z W hW hq
  have hReduced : δ ≤ |(actualReducedReferenceJacobian k m w a d G).det| := by
    rwa [actualReducedReferenceJacobian_det hm w a d G Z W hW hq]
  have hStd := hInput m a d G H δ hH hG hReduced
  have hOut := hOutput m n (by omega) hg d R a H ρ hD hH hRH hRiH hStd
  have hSplit := actualGaussSliceJacobian_det_factor n hnm hn hdeg hg w a d R hR hD Z W hW hq hSlice
  have hZ := hW.Hbound
  have hκ : |(normalValue k (zeroInsert (zeroIndex k) a) (n.val+1) 0)⁻¹| ≤ Z := by
    rw [hnm]
    have h := hW.normalInverse _ hq
    have h0 : (![0,0,0] : Fin 3 → ℝ)=0 := by ext j; fin_cases j <;> rfl
    simpa [normalEquation,h0] using h
  have hTrans : ((n.val.factorial : ℝ)^4) * (|(normalValue k (zeroInsert (zeroIndex k) a) (n.val+1) 0)⁻¹|^4)
      ≤ ((n.val.factorial : ℝ)^4) * Z^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hκ _) (by positivity)
  have hOcard := embeddingComplement_count eO
  rw [retainedRows_card] at hOcard
  have hIcard : Fintype.card (EmbeddingComplement eI) = dimension k-4 := by
    rw [embeddingComplement_count,← Fintype.card_congr e,retainedRows_card]
  refine ⟨hIcard,hOcard,hStd,?_⟩
  apply (div_le_iff₀ (by positivity : 0 < ((n.val.factorial : ℝ)^4*Z^4))).mpr
  rw [mul_comm |atlasDet _ _|]
  have h := hOut.trans_eq hSplit
  exact h.trans (mul_le_mul_of_nonneg_right hTrans (abs_nonneg _))

/-- The whole normalized coefficient family, with one fixed chart and
uniform constants, and the full and physical slice determinants together.
The coefficient derivative at each normalized base is ambient. -/
theorem actual_completeGaussAtlas_normalized (k m : ℕ) (hk : 6 ≤ k) (hm : 2 ≤ m) (hm' : m ≤ k/2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ s : ℕ,
    ∃ (M T C₁ C₂ : Bool → ℝ) (u t e₁ e₂ : Bool → ℕ),
      (∀ w, 1 ≤ M w ∧ 1 ≤ T w ∧ 1 ≤ C₁ w ∧ 1 ≤ C₂ w) ∧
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
      let δ := quadraticModelLower k D s H / 4
      let n : Orders k := ⟨m-1,by omega⟩
      let hn : 1 ≤ n.val := by dsimp [n]; omega
      let hdeg : n.val+2 ≤ k := by dsimp [n]; omega
      let hg : 2 ≤ k-2*n.val := by dsimp [n]; omega
      let Z := completeComparisonSize k n.val H
      ∃ w : Bool, Fintype.card (RetainedRows k w) = dimension k ∧ 0 < δ ∧
        ∀ (a : NonconstantCoefficients k) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent),
          let q := (zeroInsert (zeroIndex k) a,d)
          q ∈ completeComparisonWindow k n.val F₀ H →
          let B₁ := M w*Z^(u w)*H
          ‖q-q₀‖ ≤ min 1 (δ/(T w*(B₁+1)^(t w)))/B₁ →
          fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent) →
          ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H → ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H →
          let eI := physicalGaussInputRows k n.val hdeg hn
          let eO := physicalGaussOutputRows k n (by omega) hg w
          let e := retainedCoefficientGauge k w
          let ρ := δ/(1+C₁ w*(H+1)^(e₁ w+1))
          Fintype.card (EmbeddingComplement eI) = dimension k-4 ∧ Fintype.card (EmbeddingComplement eO) = dimension k-4 ∧
          ρ ≤ |atlasDet e (actualGaussStandardJacobian k m w a d)| ∧
          ρ/(1+C₂ w*(6*H^2+1)^(e₂ w+1))/((n.val.factorial : ℝ)^4*Z^4) ≤
            |atlasDet (sliceComplementEquiv eO eI e) (actualGaussSliceJacobian (m := m) n hn hdeg hg w a d R)| := by
  classical
  obtain ⟨D,hD,s,M,T,u,t,hM,hT,hNear⟩ := uniform_actualGaussAtlas_near_quadratic k m hk hm hm'
  choose C₁ C₂ e₁ e₂ hC₁ hC₂ hPhys using fun w : Bool => actual_physicalGaussSlice_conditioned k w
  refine ⟨D,hD,s,M,T,C₁,C₂,u,t,e₁,e₂,fun w => ⟨hM w,hT w,hC₁ w,hC₂ w⟩,?_⟩
  intro F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice h0 hκ hr hH hA hB hC' hΔ hκU hκI hrI hF₀ hG
    d₀ hd₀ q₀ δ n hn hdeg hg Z
  obtain ⟨w,hcard,hδ,hW,hNear'⟩ :=
    hNear F₀ f H r b d ℓ ℓz K A B C' G hF hQ hSlice h0 hκ hr hH hA hB hC' hΔ hκU hκI hrI hF₀ hG hd₀
  have hδ' : 0 < δ := by dsimp [δ]; exact div_pos (quadraticModelLower_pos k s hD hH) (by norm_num)
  refine ⟨w,hcard,hδ',?_⟩
  intro a data R q hq B₁ hClose hR hRH hRiH
  have hClose' : ‖q-q₀‖ ≤ min 1 ((quadraticModelLower k D s H/2)/(2*T w*(B₁+1)^(t w)))/B₁ := by
    have hEq : (quadraticModelLower k D s H/2)/(2*T w*(B₁+1)^(t w)) =
      δ/(T w*(B₁+1)^(t w)) := by dsimp [δ]; ring
    rwa [hEq]
  have hD' := hNear' q hq hClose'
  have hD'' : δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k (m-1) w (selectedPhysicalGraph k (m-1))
      (selectedGaussInverse k (m-1)) q (referenceBasis k G))| := by simpa [δ,div_div,show (2:ℝ)*2=4 by norm_num] using hD'
  exact hPhys w hm n rfl hn hdeg hg a data G R H Z δ _ hW hq hq.1.2 hH hG hR hRH hRiH hD''

end PaperI.GaussAtlas

