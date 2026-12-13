import PaperILean.GaussAtlasAmbientModel
import PaperILean.GaussAtlasOriginalSeed
import PaperILean.GaussAtlasPolynomialRates
import PaperILean.GaussAtlasCatalogueBounds

/-! Paper I, I2686–2696. The prepared strip, its rounded fixed data, the
actual full determinant, and the physical four-row deletion share one chart. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set Metric StrongAtlas StrongAtlasActualConstantColumn CollarNet
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open NormalFiltrationComplete (Orders)
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology

private theorem inversePower_le_one {P : ℝ} (hP : 1 ≤ P) (e : ℕ) :
    (P^e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP)

private theorem atlasMesh_bounds (k b E : ℕ) (P B : ℝ) (hP : 2 ≤ P) (hB : 1 ≤ B)
    (hBP : B ≤ P^b) :
    let A := E+b+(2*k+2)+2
    let τ := (P^E)⁻¹
    let ε := (P^A)⁻¹
    0 < ε ∧ ((2*k:ℕ)+2 : ℝ)*ε ≤ τ ∧ 2*ε ≤ (2*B)⁻¹ ∧ 2*ε ≤ B := by
  intro A τ ε
  have hp : 1 ≤ P := by linarith
  have hp' : 0 < P := by linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let n := 2*k+2
  have hk : ((2*k:ℕ)+2 : ℝ) ≤ P^n := by
    have h : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    simpa only [n,Nat.cast_add,Nat.cast_ofNat] using h.trans (pow_le_pow_left₀ (by norm_num) hP _)
  have h₀ : ((2*k:ℕ)+2 : ℝ)*P^E ≤ P^A := by
    calc
      _ ≤ P^n*P^E := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = P^(n+E) := (pow_add _ _ _).symm
      _ ≤ P^A := pow_le_pow_right₀ hp (by dsimp [A,n]; omega)
  have h₁ : 4*B ≤ P^A := by
    calc
      _ ≤ P^2*P^b := mul_le_mul (by nlinarith [mul_nonneg (show 0≤P-2 by linarith) (show 0≤P+2 by linarith)]) hBP
        (by positivity) (by positivity)
      _ = P^(2+b) := (pow_add _ _ _).symm
      _ ≤ P^A := pow_le_pow_right₀ hp (by dsimp [A]; omega)
  have hετ : ((2*k:ℕ)+2 : ℝ)*ε ≤ τ := by
    change ((2*k:ℕ)+2 : ℝ)*(P^A)⁻¹ ≤ (P^E)⁻¹
    rw [← div_eq_mul_inv,← one_div]
    exact (div_le_div_iff₀ (pow_pos hp' _) (pow_pos hp' _)).mpr (by simpa using h₀)
  have hεB : 2*ε ≤ (2*B)⁻¹ := by
    change 2*(P^A)⁻¹ ≤ (2*B)⁻¹
    rw [← div_eq_mul_inv,← one_div]
    exact (div_le_div_iff₀ (pow_pos hp' _) (by positivity : 0<2*B)).mpr (by nlinarith only [h₁])
  exact ⟨hε,hετ,hεB,hεB.trans ((inv_le_one_of_one_le₀ (by linarith : 1≤2*B)).trans hB)⟩

private theorem atlasMesh_long (A b : ℕ) (P Q L : ℝ) (hP : 2 ≤ P) (hQ : Q ≤ P^b)
    (hL : P^(A+b+1) ≤ L) : Q ≤ (P^A)⁻¹/2*L := by
  have hp : 0 < P := by linarith
  have hA : 0 < P^A := pow_pos hp _
  have hB : 0 ≤ P^b := by positivity
  have h₁ : 2 * P^A * Q ≤ L := by
    calc
      _ ≤ 2*P^A*P^b := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ P*P^A*P^b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hA.le) hB
      _ = P^(A+b+1) := by rw [pow_succ, pow_add]; ring
      _ ≤ L := hL
  have he : (P^A)⁻¹/2*L = L/(2*P^A) := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]; ring
  rw [he]
  exact (le_div_iff₀ (by positivity : 0<2*P^A)).mpr (by nlinarith only [h₁])

private theorem ambient_lower_with_degree_constants {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (q : GaussParameters k (GaussData (2*k))) (G : Tangent ≃L[ℝ] Tangent) (H δ C : ℝ) (e : ℕ)
    (hδ : 0 < δ)
    (hS : ∀ r : Rows k, ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k (m-1) r.1.val
      (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))) (q,0))
    (hDet : δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k (m-1) w (selectedPhysicalGraph k (m-1))
      (selectedGaussInverse k (m-1)) q (referenceBasis k G))|)
    (hRef : ∀ a d δ', δ' ≤ |(actualReducedReferenceJacobian k m w a d G).det| →
      δ'/(1+C*(H+1)^(e+1)) ≤
        |atlasDet (retainedCoefficientGauge k w) (actualGaussStandardJacobian k m w a d)|) :
    ∃ εopen : ℝ, 0 < εopen ∧ ∀ a d,
      (zeroInsert (zeroIndex k) a,d) ∈ ball q εopen →
      (δ/2)/(1+C*(H+1)^(e+1)) ≤
        |atlasDet (retainedCoefficientGauge k w) (actualGaussStandardJacobian k m w a d)| := by
  let C₀ := selectedPhysicalGraph k (m-1)
  let Y := selectedGaussInverse k (m-1)
  obtain ⟨ε,hε,hBall⟩ := externalGaussJacobian_ambient_neighborhood (m := m) w C₀ Y
    q (referenceBasis k G) hS δ hδ hDet
  have hNear : ∀ᶠ z in 𝓝 q, ∀ r : Rows k,
      ContDiffAt ℝ (2*k+1 : ℕ) (parametricAtlasRow k (m-1) r.1.val C₀ Y) (z,0) := by
    apply Filter.eventually_all.mpr
    intro r
    let N := (2*k+1 : ℕ)
    have hr := (hS r).of_le (coe_order_le (show N ≤ 2*k+2 by dsimp [N]; omega))
    obtain ⟨U,hU,hqU,hSU⟩ := hr.contDiffOn' (m := (N : WithTop ℕ∞)) le_rfl (by simp)
    have hsu : ContDiffOn ℝ N (parametricAtlasRow k (m-1) r.1.val C₀ Y) U := by
      simpa only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] using hSU
    have hi : ContinuousAt (fun z : GaussParameters k (GaussData (2*k)) => (z,(0:Tangent))) q :=
      continuousAt_id.prodMk continuousAt_const
    exact (hi.eventually (hU.eventually_mem hqU)).mono fun z hz => (hsu (z,0) hz).contDiffAt (hU.mem_nhds hz)
  obtain ⟨ρ,hρ,hB⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨min ε ρ,lt_min hε hρ,?_⟩
  intro a d hq
  apply hRef
  rw [actualReducedReferenceJacobian_det_ambient hm w a d G (hB _ (ball_subset_ball (min_le_right _ _) hq))]
  exact (hBall _ (ball_subset_ball (min_le_left _ _) hq)).1

/-- The original prepared-strip chart and its physical normalization.
All loss exponents and reference mesh choices precede the selected phase. -/
theorem published_paperI_complete_gauss_atlas
    (k m b₀ : ℕ) (hk : 6 ≤ k) (hm : 2 ≤ m) (hm' : m ≤ k/2) :
    ∃ E A : ℕ, 0 < E ∧ 0 < A ∧
    ∃ (C₃ : Bool → ℝ) (e₃ : Bool → ℕ), (∀ w, 1 ≤ C₃ w) ∧
    ∀ (P H B Q L W : ℝ), 2≤P → 1≤H → H≤P^b₀ → 1≤B → 2*B≤H → 0≤Q → Q≤P^b₀ →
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
        ((P^(A+b₀+1)≤L ∧
          ∃ z ∈ stripCenterlineCatalogue (2*k) Q L W c, ∃ y ∈ stripReferenceCatalogue B ε,
            data=finiteGaussStripData (2*k) hN dir (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z)
              (roundedBoxPoint (fun _ => ε) y) ∧
            ∀ j : Fin (2*k), |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z j-
              stripCenterlineTaylor (2*k) Γ s₀ j| < stripCenterlineMesh (2*k) L W c j) ∨
          (L≤P^(A+b₀+1) ∧ ∃ x : ℝ, fixedGaussSeed k (2*k) data=stripFirstLinear dir x ∧
            |x-deriv Γ s₀| < c*W/L ∧
            ∀ j : Fin (2*k), 1≤j.val →
              |stripCenterlineTaylor (2*k) Γ s₀ j|≤P^(b₀+(A+b₀+1))*W/L^(j.val+1))) := by
  classical
  obtain ⟨D,s,hD,M,T,u,t,hMT,hMain⟩ := actual_completeGaussAtlas_model_ambient k m hk hm hm'
  choose C₁ C₂ e₁ e₂ hC₁ hC₂ hPhysical using fun w : Bool => actual_physicalGaussSlice_conditioned k w
  choose C₃ hC₃ e₃ hStd using fun w : Bool => actualGaussStandardJacobian_bound_from_reference k w
  obtain ⟨E,hE,hRates⟩ := completeGaussAtlas_explicitRates k (m-1) s b₀ hD M T C₁ C₂ u t e₁ e₂
    (fun w => ⟨(hMT w).1,(hMT w).2,hC₁ w,hC₂ w⟩)
  let A := E+b₀+(2*k+2)+2
  refine ⟨E,A,hE,by dsimp [A]; omega,C₃,e₃,hC₃,?_⟩
  intro P H B Q L W hP hH hHP hB hBH hQ hQP hW hWL ρ ε c hN n hn hdeg hg Cat
  have hBP : B≤P^b₀ := by linarith only [hBH,hB,hHP]
  have hP1 : 1≤P := by linarith
  have hρ0 : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨hε,hDataρ,hRefMesh,hεB⟩ := atlasMesh_bounds k b₀ E P B hP hB hBP
  have hc : 0<c := half_pos hε
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  refine ⟨gauss_reference_mesh_card A b₀ P B hP (zero_le_one.trans hB) hBP,
    finiteGaussStripCatalogue_card (2*k) hN Q L W c B ε hQ (hW₀.trans_le hWL) hW₀ hc (zero_le_one.trans hB) hε,?_⟩
  intro Ω mΩ S ω hPrep s₀ hs a F₀ f r b d ℓ ℓz K A' B' C' hr F dir Γ G d₀ hFModel hQModel hSlice₀
    hSlice hFNear h0 hκ hA' hB' hC' hΔ hκH hκI hrI hF₀ hBasis hG hGi hD₀
  have hρ1 : ρ≤1 := inversePower_le_one hP1 E
  have hd₀H : ‖d₀‖≤H := by linarith only [hD₀]
  obtain ⟨w,hCard,hδ,hWindow,hCompare,_⟩ := hMain F₀ f H r b d ℓ ℓz K A' B' C' G
    hFModel hQModel hSlice₀ h0 hκ hr hH hA' hB' hC' hΔ hκH hκI hrI hF₀ hBasis hd₀H
  obtain ⟨_,_,_,_,hρδ,hρTol,hρStd,hρSlice,hρPivot,_,_⟩ := hRates P H hP hH hHP w
  have hRefH : B+2*ε≤H := by linarith only [hεB,hBH]
  have hMesh : c≤ε/2 := le_rfl
  have hModelMargin : ‖d₀‖+((2*k:ℕ)+2 : ℝ)*ε≤H := by linarith only [hD₀,hDataρ,hρ1]
  let Λ := P^(A+b₀+1)
  let Readout (data : GaussData (2*k)) :=
    (Λ≤L ∧ ∃ z ∈ stripCenterlineCatalogue (2*k) Q L W c, ∃ y ∈ stripReferenceCatalogue B ε,
      data=finiteGaussStripData (2*k) hN dir (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z)
        (roundedBoxPoint (fun _ => ε) y) ∧
      ∀ j : Fin (2*k), |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z j-
        stripCenterlineTaylor (2*k) Γ s₀ j| < stripCenterlineMesh (2*k) L W c j) ∨
    (L≤Λ ∧ ∃ x : ℝ, fixedGaussSeed k (2*k) data=stripFirstLinear dir x ∧
      |x-deriv Γ s₀| < c*W/L ∧
      ∀ j : Fin (2*k), 1≤j.val →
        |stripCenterlineTaylor (2*k) Γ s₀ j|≤P^(b₀+(A+b₀+1))*W/L^(j.val+1))
  have hSelected : ∃ data∈Cat, ∃ R : Tangent ≃L[ℝ] Tangent,
      (F,data)∈completeComparisonWindow k n.val F₀ H ∧ ‖(F,data)-(F₀,d₀)‖≤ρ ∧
      fixedGaussReference (2*k) data=(R : Tangent →L[ℝ] Tangent) ∧
      ‖(R : Tangent →L[ℝ] Tangent)‖≤H ∧ ‖(R.symm : Tangent →L[ℝ] Tangent)‖≤H ∧ Readout data := by
    by_cases hLong : Λ≤L
    · have hLong' : Q≤ε/2*L := atlasMesh_long A b₀ P Q L hP hQP hLong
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
      have hQL : Q*Λ ≤ P^(b₀+(A+b₀+1)) := by
        calc
          _ ≤ P^b₀*Λ := mul_le_mul_of_nonneg_right hQP (by dsimp [Λ]; positivity)
          _ = _ := (pow_add P b₀ (A+b₀+1)).symm
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQL (zero_le_one.trans hW))
        (pow_nonneg (zero_le_one.trans (hW.trans hWL)) _ )
  obtain ⟨data,hData,R,hWin,hDist,hR,hRH,hRi,hRound⟩ := hSelected
  let Z := completeComparisonSize k n.val H
  let δ := quadraticModelLower k D s H/4
  have hDet := hCompare (F,data) hWin (hDist.trans hρTol)
  obtain ⟨hCardI,hCardO,hStdLower,hSliceLower⟩ := hPhysical w hm n rfl hn hdeg hg a data G R H Z δ _ hWindow hWin
    hSlice hH hBasis hR hRH hRi hDet
  have hAmb := ambient_lower_with_degree_constants hm w (F,data) G H ρ (C₃ w) (e₃ w) hρ0
    (normalizedGaussComparison_jointRows hWindow hWin) (hρδ.trans hDet)
    (fun a' d' δ' => hStd w m a' d' G H δ' hH hBasis)
  exact ⟨w,data,hData,R,hCard,hCardI,hCardO,hR,hRH,hRi,hWin,hDist,hρStd.trans hStdLower,
    hρSlice.trans hSliceLower,hAmb,hRound⟩

end PaperI.GaussAtlas
