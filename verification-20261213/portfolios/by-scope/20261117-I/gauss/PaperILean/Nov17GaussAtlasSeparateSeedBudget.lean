import PaperILean.GaussAtlasPublished

/-! The atlas conditioning and reference mesh precede strip preparation.
The seed budget occurs only in the catalogue and in the long/short cut. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set Metric StrongAtlas StrongAtlasActualConstantColumn CollarNet
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open NormalFiltrationComplete (Orders)
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology

open private PaperI.GaussAtlas.atlasMesh_bounds PaperI.GaussAtlas.inversePower_le_one
  PaperI.GaussAtlas.atlasMesh_long PaperI.GaussAtlas.ambient_lower_with_degree_constants
  from PaperILean.GaussAtlasPublished in
theorem published_paperI_complete_gauss_atlas_separate_seed_budget
    (k m b₀ : ℕ) (hk : 6 ≤ k) (hm : 2 ≤ m) (hm' : m ≤ k/2) :
    ∃ E A : ℕ, 0 < E ∧ 0 < A ∧
    ∃ (C₃ : Bool → ℝ) (e₃ : Bool → ℕ), (∀ w, 1 ≤ C₃ w) ∧
    (∀ (P H : ℝ), 2≤P → 1≤H → H≤P^b₀ → (P^E)⁻¹≤pivotComparisonRadius k (m-1) H) ∧
    ∀ (bQ : ℕ) (P H B Q L W : ℝ), 2≤P → 1≤H → H≤P^b₀ → 1≤B → 2*B≤H → 0≤Q → Q≤P^bQ →
      1≤W → W≤L →
      let ρ := (P^E)⁻¹
      let ε := (P^A)⁻¹
      let c := ε/2
      let hN : 1 ≤ 2*k := by omega
      let n : Orders k := ⟨m-1,by omega⟩
      let hn : 1 ≤ n.val := by dsimp [n]; omega
      let hdeg : n.val+2 ≤ k := by dsimp [n]; omega
      let hg : 2 ≤ k-2*n.val := by dsimp [n]; omega
      let Cat := finiteGaussStripCatalogue (2*k) hN Q L W c B ε
      ((stripReferenceCatalogue B ε).card : ℝ) ≤ P^(4*(b₀+A+3)) ∧
      (Cat.card : ℝ) ≤ 4*(2*Q*L/(c*W)+3)^(2*k)*(2*B/ε+3)^4 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : OriginalBorelStripFamily Ω)
        (ω : Ω) (hPrep : S.PhysicalPreparedAt (2*k) Q L ω) (s₀ : ℝ), s₀ ∈ Icc (S.left ω) (S.right ω) →
      ∀ (a : NonconstantCoefficients k) (F₀ : FullCoefficients k) (f : Polynomial ℝ)
        (r b d ℓ ℓz K A' B' C' : ℝ) (hr : r≠0),
      let F := zeroInsert (zeroIndex k) a
      let dir := S.direction ω
      let Γ := fun x => S.graph (ω,x)
      let G := matchedGaussStripReference dir (deriv Γ s₀) r b hr
      let d₀ := affineModelData (2*k) hN r b G
      (∀ x : ℝ, ∀ v : Tangent, normalValue k F₀ 0 ![x,v 0,v 1] =
        f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K) →
      (∀ v : Tangent, physicalQuadratic r b d (G v) = MvPolynomial.eval v (quadraticGraph A' B' C')) →
      F₀∈physicalGaussSlice k n.val → F∈physicalGaussSlice k n.val → ‖F-F₀‖≤ρ →
      profileValue f K n.val=0 → profileValue f K m≠0 →
      |A'|≤H → |B'|≤H → |C'|≤H → H⁻¹≤|4*A'*C'-B'^2| →
      |profileValue f K m|≤H → |(profileValue f K m)⁻¹|≤H → |r⁻¹|≤H → ‖F₀‖≤H →
      (∀ i : FullIndex k, ‖referenceBasis k G i‖≤H) →
      ‖(G : Tangent →L[ℝ] Tangent)‖≤B → ‖(G.symm : Tangent →L[ℝ] Tangent)‖≤B → ‖d₀‖+1≤H →
      ∃ w : Bool, ∃ data ∈ Cat, ∃ R : Tangent ≃L[ℝ] Tangent,
        let eI := physicalGaussInputRows k n.val hdeg hn
        let eO := physicalGaussOutputRows k n (by omega) hg w
        let e := retainedCoefficientGauge k w
        Fintype.card (RetainedRows k w)=dimension k ∧
        Fintype.card (EmbeddingComplement eI)=dimension k-4 ∧ Fintype.card (EmbeddingComplement eO)=dimension k-4 ∧
        fixedGaussReference (2*k) data=(R : Tangent →L[ℝ] Tangent) ∧
        ‖(R : Tangent →L[ℝ] Tangent)‖≤H ∧ ‖(R.symm : Tangent →L[ℝ] Tangent)‖≤H ∧
        (F,data)∈completeComparisonWindow k n.val F₀ H ∧ ‖(F,data)-(F₀,d₀)‖≤ρ ∧
        ρ≤|atlasDet e (actualGaussStandardJacobian k m w a data)| ∧
        ρ≤|atlasDet (sliceComplementEquiv eO eI e) (actualGaussSliceJacobian (m := m) n hn hdeg hg w a data R)| ∧
        (∃ εopen : ℝ, 0<εopen ∧ ∀ a' d',
          (zeroInsert (zeroIndex k) a',d')∈ball (F,data) εopen →
          (ρ/2)/(1+C₃ w*(H+1)^(e₃ w+1))≤
            |atlasDet e (actualGaussStandardJacobian k m w a' d')|) ∧
        ((P^(A+bQ+1)≤L ∧
          ∃ z ∈ stripCenterlineCatalogue (2*k) Q L W c, ∃ y ∈ stripReferenceCatalogue B ε,
            data=finiteGaussStripData (2*k) hN dir (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z)
              (roundedBoxPoint (fun _ => ε) y) ∧
            ∀ j : Fin (2*k), |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z j-
              stripCenterlineTaylor (2*k) Γ s₀ j| < stripCenterlineMesh (2*k) L W c j) ∨
          (L≤P^(A+bQ+1) ∧ ∃ x : ℝ, fixedGaussSeed k (2*k) data=stripFirstLinear dir x ∧
            |x-deriv Γ s₀| < c*W/L ∧
            ∀ j : Fin (2*k), 1≤j.val →
              |stripCenterlineTaylor (2*k) Γ s₀ j|≤P^(bQ+(A+bQ+1))*W/L^(j.val+1))) := by
  classical
  obtain ⟨D,s,hD,M,T,u,t,hMT,hMain⟩ := actual_completeGaussAtlas_model_ambient k m hk hm hm'
  choose C₁ C₂ e₁ e₂ hC₁ hC₂ hPhysical using fun w : Bool => actual_physicalGaussSlice_conditioned k w
  choose C₃ hC₃ e₃ hStd using fun w : Bool => actualGaussStandardJacobian_bound_from_reference k w
  obtain ⟨E,hE,hRates⟩ := completeGaussAtlas_explicitRates k (m-1) s b₀ hD M T C₁ C₂ u t e₁ e₂
    (fun w => ⟨(hMT w).1,(hMT w).2,hC₁ w,hC₂ w⟩)
  let A := E+b₀+(2*k+2)+2
  refine ⟨E,A,hE,by dsimp [A]; omega,C₃,e₃,hC₃,?_,?_⟩
  · intro P H hP hH hHP
    obtain ⟨_,_,_,_,_,_,_,_,hR,_,_⟩ := hRates P H hP hH hHP false
    exact hR
  intro bQ P H B Q L W hP hH hHP hB hBH hQ hQP hW hWL ρ ε c hN n hn hdeg hg Cat
  have hBP : B≤P^b₀ := by linarith only [hBH,hB,hHP]
  have hP1 : 1≤P := by linarith
  have hρ0 : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨hε,hDataρ,hRefMesh,hεB⟩ := PaperI.GaussAtlas.atlasMesh_bounds k b₀ E P B hP hB hBP
  have hc : 0<c := half_pos hε
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  refine ⟨gauss_reference_mesh_card A b₀ P B hP (zero_le_one.trans hB) hBP,
    finiteGaussStripCatalogue_card (2*k) hN Q L W c B ε hQ (hW₀.trans_le hWL) hW₀ hc (zero_le_one.trans hB) hε,?_⟩
  intro Ω mΩ S ω hPrep s₀ hs a F₀ f r b d ℓ ℓz K A' B' C' hr F dir Γ G d₀ hFModel hQModel hSlice₀
    hSlice hFNear h0 hκ hA' hB' hC' hΔ hκH hκI hrI hF₀ hBasis hG hGi hD₀
  have hρ1 : ρ≤1 := PaperI.GaussAtlas.inversePower_le_one hP1 E
  have hd₀H : ‖d₀‖≤H := by linarith only [hD₀]
  obtain ⟨w,hCard,hδ,hWindow,hCompare,_⟩ := hMain F₀ f H r b d ℓ ℓz K A' B' C' G
    hFModel hQModel hSlice₀ h0 hκ hr hH hA' hB' hC' hΔ hκH hκI hrI hF₀ hBasis hd₀H
  obtain ⟨_,_,_,_,hρδ,hρTol,hρStd,hρSlice,hρPivot,_,_⟩ := hRates P H hP hH hHP w
  have hRefH : B+2*ε≤H := by linarith only [hεB,hBH]
  have hMesh : c≤ε/2 := le_rfl
  have hModelMargin : ‖d₀‖+((2*k:ℕ)+2 : ℝ)*ε≤H := by linarith only [hD₀,hDataρ,hρ1]
  let Λ := P^(A+bQ+1)
  let Readout (data : GaussData (2*k)) :=
    (Λ≤L ∧ ∃ z ∈ stripCenterlineCatalogue (2*k) Q L W c, ∃ y ∈ stripReferenceCatalogue B ε,
      data=finiteGaussStripData (2*k) hN dir (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z)
        (roundedBoxPoint (fun _ => ε) y) ∧
      ∀ j : Fin (2*k), |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z j-
        stripCenterlineTaylor (2*k) Γ s₀ j| < stripCenterlineMesh (2*k) L W c j) ∨
    (L≤Λ ∧ ∃ x : ℝ, fixedGaussSeed k (2*k) data=stripFirstLinear dir x ∧
      |x-deriv Γ s₀| < c*W/L ∧
      ∀ j : Fin (2*k), 1≤j.val →
        |stripCenterlineTaylor (2*k) Γ s₀ j|≤P^(bQ+(A+bQ+1))*W/L^(j.val+1))
  have hSelected : ∃ data∈Cat, ∃ R : Tangent ≃L[ℝ] Tangent,
      (F,data)∈completeComparisonWindow k n.val F₀ H ∧ ‖(F,data)-(F₀,d₀)‖≤ρ ∧
      fixedGaussReference (2*k) data=(R : Tangent →L[ℝ] Tangent) ∧
      ‖(R : Tangent →L[ℝ] Tangent)‖≤H ∧ ‖(R.symm : Tangent →L[ℝ] Tangent)‖≤H ∧ Readout data := by
    by_cases hLong : Λ≤L
    · have hLong' : Q≤ε/2*L := PaperI.GaussAtlas.atlasMesh_long A bQ P Q L hP hQP hLong
      obtain ⟨data,hData,R,hWin,hDist,hR,hRH,hRi,hRound⟩ :=
        preparedGaussStrip_select_atlasInput (by omega) hPrep s₀ r b hr hs hQ hW hWL hc hε
          (zero_lt_one.trans_le hB) hMesh hLong' hRefMesh hRefH hBH F F₀ hSlice
          (hFNear.trans hρPivot) hFNear hDataρ hG hGi hModelMargin
      exact ⟨data,hData,R,hWin,hDist,hR,hRH,hRi,Or.inl ⟨hLong,hRound⟩⟩
    · have hShort : L≤Λ := le_of_lt (lt_of_not_ge hLong)
      obtain ⟨data,hData,R,x,hWin,hDist,hR,hRH,hRi,hSeed,hFirst,hHigh⟩ :=
        preparedGaussStrip_select_affine_atlasInput (by omega) hPrep s₀ r b hr hs hQ hW hWL hShort hc hε
          (zero_lt_one.trans_le hB) hMesh hRefMesh hRefH hBH F F₀ hSlice
          (hFNear.trans hρPivot) hFNear hDataρ hG hGi hModelMargin
      refine ⟨data,hData,R,hWin,hDist,hR,hRH,hRi,Or.inr ⟨hShort,x,hSeed,hFirst,?_⟩⟩
      intro j hj
      apply (hHigh j hj).trans
      have hQL : Q*Λ ≤ P^(bQ+(A+bQ+1)) := by
        calc
          _ ≤ P^bQ*Λ := mul_le_mul_of_nonneg_right hQP (by dsimp [Λ]; positivity)
          _ = _ := (pow_add P bQ (A+bQ+1)).symm
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQL (zero_le_one.trans hW))
        (pow_nonneg (zero_le_one.trans (hW.trans hWL)) _ )
  obtain ⟨data,hData,R,hWin,hDist,hR,hRH,hRi,hRound⟩ := hSelected
  let Z := completeComparisonSize k n.val H
  let δ := quadraticModelLower k D s H/4
  have hDet := hCompare (F,data) hWin (hDist.trans hρTol)
  obtain ⟨hCardI,hCardO,hStdLower,hSliceLower⟩ := hPhysical w hm n rfl hn hdeg hg a data G R H Z δ _ hWindow hWin
    hSlice hH hBasis hR hRH hRi hDet
  have hAmb := PaperI.GaussAtlas.ambient_lower_with_degree_constants hm w (F,data) G H ρ (C₃ w) (e₃ w) hρ0
    (normalizedGaussComparison_jointRows hWindow hWin) (hρδ.trans hDet)
    (fun a' d' δ' => hStd w m a' d' G H δ' hH hBasis)
  exact ⟨w,data,hData,R,hCard,hCardI,hCardO,hR,hRH,hRi,hWin,hDist,hρStd.trans hStdLower,
    hρSlice.trans hSliceLower,hAmb,hRound⟩


end PaperI.GaussAtlas
