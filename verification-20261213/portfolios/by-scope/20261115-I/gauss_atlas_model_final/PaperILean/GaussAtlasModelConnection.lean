import PaperILean.GaussAtlasScalar
import PaperILean.GaussAtlasReference
import PaperILean.GaussAtlasModelNonsingular
import PaperILean.OriginalBivariatePolynomialJacobian

/-! Identify the complete quadratic model matrix with the actual Jacobian
read from a fixed affine Gauss seed and fixed physical graph directions. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (BiPoly)
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (Orders)
open scoped Topology

private theorem tends_referencePoint {k : ℕ} (F : FullCoefficients k) (G : Tangent ≃L[ℝ] Tangent) :
    Tendsto (fun u : Tangent => (F,G u)) (𝓝 0) (𝓝 (F,0)) := by
  have h : ContinuousAt (fun u : Tangent => (F,G u)) 0 :=
    continuousAt_const.prodMk G.continuous.continuousAt
  simpa only [ContinuousAt,G.map_zero] using h

private theorem tends_reference {G : Tangent ≃L[ℝ] Tangent} :
    Tendsto G (𝓝 0) (𝓝 0) := by
  have h := G.continuous.continuousAt (x := (0 : Tangent))
  rwa [ContinuousAt,G.map_zero] at h

private theorem eventually_parameter {E : Type*} [TopologicalSpace E] {F : E}
    {v : Tangent} {p : E × Tangent → Prop} (h : ∀ᶠ q in 𝓝 (F,v), p q) :
    ∀ᶠ w in 𝓝 v, ∀ᶠ P in 𝓝 F, p (P,w) := by
  rw [nhds_prod_eq] at h
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.mp h
  exact hpb.mono fun w hw => hpa.mono fun P hP => hp hP hw

private theorem eventually_contDiffAt_finite {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : E} {S : E → V} (N : ℕ) (hS : ContDiffAt ℝ (N : ℕ) S x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (N : ℕ) S y := by
  exact hS.eventually (by simp)

private theorem modelRestriction_eval (k r : ℕ) (A B C' : ℝ) (c : FullIndex k) (u : Tangent) :
    eval u (modelRestriction k r A B C' c) =
      normalValue k (Pi.single c 1) r ![eval u (quadraticGraph A B C'),u 0,u 1] := by
  change aeval u (aeval (quadraticCoordinates A B C')
    (NormalFiltrationAction.normalDerivative r (IteratedNormalFiltrationBasis.fullPolynomial k (Pi.single c 1)).val)) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i => aeval u (quadraticCoordinates A B C' i)) =
      (![eval u (quadraticGraph A B C'),u 0,u 1] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [quadraticCoordinates]
    rfl
  rw [he]
  rfl

private theorem modelVariation_eval {k : ℕ} (r : ℕ) (A B C' : ℝ)
    (c : FullIndex k) (C : FullCoefficients k × Tangent → ℝ) (F : FullCoefficients k)
    (G : Tangent ≃L[ℝ] Tangent) (u : Tangent)
    (hQ : C (F,G u) = eval u (quadraticGraph A B C')) :
    variationScalar r C F ((referenceFullEquiv k G).symm (Pi.single c 1)) (G u) =
      eval u (modelRestriction k r A B C' c) := by
  have h := referenceFullEquiv_normal k r G ((referenceFullEquiv k G).symm (Pi.single c 1))
    ![eval u (quadraticGraph A B C'),u 0,u 1]
  rw [LinearEquiv.apply_symm_apply,← modelRestriction_eval] at h
  rw [h]
  simp [variationScalar,graphPhysicalPoint,pointInReference,hQ]
  have hu : (![u 0,u 1] : Tangent) = u := by ext i; fin_cases i <;> rfl
  rw [hu]

private theorem physicalDirection_of_reference_germ (G : Tangent ≃L[ℝ] Tangent)
    (f : Tangent → ℝ) (P : BiPoly) (u : Tangent)
    (h : (fun v => f (G v)) =ᶠ[𝓝 u] fun v => eval v P) :
    fderiv ℝ f (G u) yDirection = eval u (modelDirectional (G.symm yDirection) P) := by
  have hp : Tendsto G.symm (𝓝 (G u)) (𝓝 u) := by
    simpa only [ContinuousAt,G.symm_apply_apply] using G.symm.continuous.continuousAt (x := G u)
  have hs : f =ᶠ[𝓝 (G u)] fun v => eval (G.symm v) P := by
    filter_upwards [hp.eventually h] with v hv
    change f (G (G.symm v)) = _ at hv
    rwa [G.apply_symm_apply] at hv
  have hEval : HasFDerivAt (fun y => eval y P) (originalBivariateDifferential P u)
      ((G.symm : Tangent →L[ℝ] Tangent) (G u)) := by
    simpa only [ContinuousLinearEquiv.coe_coe,G.symm_apply_apply] using originalBivariate_hasFDerivAt P u
  have hD := hEval.comp (G u) (G.symm : Tangent →L[ℝ] Tangent).hasFDerivAt
  have hD' : HasFDerivAt (fun v => eval (G.symm v) P)
      ((originalBivariateDifferential P u).comp (G.symm : Tangent →L[ℝ] Tangent)) (G u) := by
    simpa only [Function.comp_apply,G.symm_apply_apply,ContinuousLinearEquiv.coe_coe] using hD
  rw [hs.fderiv_eq,hD'.fderiv,ContinuousLinearMap.comp_apply,originalBivariateDifferential_apply,
    Fin.sum_univ_two]
  simp [modelDirectional,mul_comm]

private theorem modelParent_spatial_direction (f : Tangent → ℝ) (ℓ ℓz c : ℝ) (v : Tangent)
    (h : f =ᶠ[𝓝 v] fun w => c + ℓ * w 0 + ℓz * w 1) :
    fderiv ℝ f v yDirection = ℓ := by
  have h0 : HasFDerivAt (𝕜 := ℝ) (fun w : Tangent => w 0) (ContinuousLinearMap.proj (0 : Fin 2)) v :=
    hasFDerivAt_apply 0 v
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun w : Tangent => w 1) (ContinuousLinearMap.proj (1 : Fin 2)) v :=
    hasFDerivAt_apply 1 v
  have hA := ((h0.const_mul ℓ).const_add c).add (h1.const_mul ℓz)
  rw [h.fderiv_eq,hA.fderiv]
  simp [yDirection]

/-- These genuine model identities are in the fixed physical and reference
coordinates. Their value is determined by the exact profile and simple root. -/
structure AffineGaussModelGerms {k : ℕ} (C Y : FullCoefficients k × Tangent → ℝ)
    (F : FullCoefficients k) (ψ : Tangent → Tangent) (G : Tangent ≃L[ℝ] Tangent)
    (A B C' ℓ ℓz r₀ : ℝ) (φ : ℕ → ℝ) : Prop where
  graph : ∀ᶠ u in 𝓝 (0 : Tangent), C (F,G u) = eval u (quadraticGraph A B C')
  matched : ∀ᶠ u in 𝓝 (0 : Tangent), sectionGaussY Y F (ψ u) = G u
  curvature : ∀ᶠ v in 𝓝 (0 : Tangent), fderiv ℝ (graphDy C F) v yDirection = r₀
  parent : (fun v => physicalScalar 0 C (F,v)) =ᶠ[𝓝 (0 : Tangent)]
    fun v => φ 0 + ℓ * v 0 + ℓz * v 1
  normal : ∀ r, 1 ≤ r → (fun v => physicalScalar r C (F,v)) =ᶠ[𝓝 (0 : Tangent)] fun _ => φ r

/-- The actual full Jacobian entry on every reference monomial, including the
parent row at (0,0) and the original moving-root corrections. -/
theorem fullGaussAtlas_affine_model_entry {k m : ℕ} (n : Orders k) (hn : n.val = m-1)
    (hnPos : 1 ≤ n.val) (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (F : FullCoefficients k) (ψ : Tangent → Tangent) (G : Tangent ≃L[ℝ] Tangent)
    (A B C' ℓ ℓz r₀ : ℝ) (φ : ℕ → ℝ)
    (hκ : φ (n.val+1) ≠ 0) (hr₀ : r₀ ≠ 0)
    (hψ : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0) (hψ0 : ψ 0 = 0) (hY0 : Y (F,0) = 0)
    (hC : ContDiffAt ℝ (2*k+1 : ℕ) C (F,0)) (hY : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,0))
    (hGraphRoot : ∀ᶠ q in 𝓝 (F,(0 : Tangent)), physicalScalar n.val C q = 0)
    (hGaussRoot : ∀ᶠ q in 𝓝 (F,(0 : Tangent)),
      graphDy C q.1 (sectionGaussY Y q.1 q.2) = q.2 0)
    (hM : AffineGaussModelGerms C Y F ψ G A B C' ℓ ℓz r₀ φ)
    (a : Rows k) (c : FullIndex k) (hk : 1 ≤ k) :
    fderiv ℝ (fun P => fullGaussAtlas k m w C Y ψ G P a) F
        ((referenceFullEquiv k G).symm (Pi.single c 1)) =
      modelMovingMatrix k n w A B C' (φ (n.val+1)) ℓ r₀ (G.symm yDirection) φ a c := by
  let κ := φ (n.val+1)
  let R := (referenceFullEquiv k G).symm (Pi.single c 1)
  let K := modelRestriction k n.val A B C' c
  let W := MvPolynomial.C (-κ⁻¹) * K
  have hPos : (2 : WithTop ℕ∞) ≤ (2*k+1 : ℕ) := by exact_mod_cast (show 2 ≤ 2*k+1 by omega)
  have hCs := (tends_referencePoint F G).eventually (eventually_contDiffAt_finite 2 (hC.of_le hPos))
  have hY' : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,ψ 0) := by rwa [hψ0]
  have hCY : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (ψ 0)) := by
    have hz : sectionGaussY Y F (ψ 0) = 0 := by rw [hψ0]; ext i; fin_cases i <;> simp [sectionGaussY,hY0]
    rwa [hz]
  have hRs (r : ℕ) : ∀ᶠ u in 𝓝 (0 : Tangent), variationScalar r C F R (G u) =
      eval u (modelRestriction k r A B C' c) :=
    hM.graph.mono fun u hQ => modelVariation_eval r A B C' c C F G u hQ
  have hδ : (fun u => graphDirection C F R (G u)) =ᶠ[𝓝 (0 : Tangent)] fun u => eval u W := by
    filter_upwards [hCs,tends_reference.eventually (eventually_parameter hGraphRoot),
      tends_reference.eventually (hM.normal (n.val+1) (by omega)),hRs n.val] with u hs hz hp hv
    rw [actualGraph_direction n.val C F R (G u) (hs.of_le (by norm_num)) hz (hp.symm ▸ hκ),hp,hv]
    simp only [W,K,κ,map_mul,eval_C,neg_div,div_eq_mul_inv,neg_mul]
    ring
  have hTang : ∀ᶠ u in 𝓝 (0 : Tangent), fderiv ℝ (graphDirection C F R) (G u) yDirection =
      eval u (MvPolynomial.C (-κ⁻¹) * modelDirectional (G.symm yDirection) K) := by
    filter_upwards [hδ.eventually_nhds] with u hu
    rw [physicalDirection_of_reference_germ G _ W u hu]
    simp [W,modelDirectional,pderiv_mul,pderiv_C,left_distrib,mul_assoc,mul_left_comm]
  have hψt : Tendsto ψ (𝓝 (0 : Tangent)) (𝓝 0) := by
    simpa only [ContinuousAt,hψ0] using hψ.continuousAt
  have ht : Tendsto (fun u : Tangent => (F,ψ u)) (𝓝 0) (𝓝 (F,0)) := tendsto_const_nhds.prodMk_nhds hψt
  have hYs := ht.eventually (eventually_contDiffAt_finite 1 (hY.of_le (le_trans (by norm_num) hPos)))
  have hHs (r : ℕ) : ∀ᶠ u in 𝓝 (0 : Tangent), physicalScalar (r+1) C (F,G u) = φ (r+1) :=
    tends_reference.eventually (hM.normal (r+1) (by omega))
  have hYroot := hψt.eventually (eventually_parameter hGaussRoot)
  have hSder : ∀ᶠ u in 𝓝 (0 : Tangent), fderiv ℝ (fun v => physicalScalar a.1.val C (F,v))
      (G u) yDirection = if a.1.val = 0 then ℓ else 0 := by
    by_cases hzero : a.1.val = 0
    · rw [hzero,if_pos rfl]
      exact (tends_reference.eventually (hM.parent.eventually_nhds)).mono fun u hv =>
        modelParent_spatial_direction _ _ _ _ (G u) hv
    · rw [if_neg hzero]
      filter_upwards [(tends_reference (G := G)).eventually
        ((hM.normal a.1.val (by omega)).eventually_nhds)] with u hu
      have he : (fun v => physicalScalar a.1.val C (F,v)) =ᶠ[𝓝 (G u)]
          (fun _ : Tangent => φ a.1.val) := hu
      have hh : fderiv ℝ (fun v => physicalScalar a.1.val C (F,v)) (G u) =
          fderiv ℝ (fun _ : Tangent => φ a.1.val) (G u) := he.fderiv_eq
      simp [hh]
  have hRow : (fun u => fderiv ℝ (fun P => rowGerm m C Y ψ G a (P,u)) F R) =ᶠ[𝓝 (0 : Tangent)]
      fun u => eval u (modelRowPolynomial k n A B C' κ ℓ r₀ (G.symm yDirection) φ a c) := by
    by_cases ha : a.1 = n
    · have ha' : a.1.val = m-1 := (congrArg Fin.val ha).trans hn
      simpa only [rowGerm,if_pos ha',graphInReference,graphDirection,modelRowPolynomial,if_pos ha,W] using hδ
    · have ha' : a.1.val ≠ m-1 := fun hh => ha (Fin.ext (hh.trans hn.symm))
      simp only [rowGerm,if_neg ha',modelRowPolynomial,if_neg ha]
      filter_upwards [hM.matched,hCs,hYs,hYroot,tends_reference.eventually hM.curvature,
        hRs a.1.val,hHs a.1.val,hδ,hTang,hSder] with u hu hcs hys hyroot hcur hrs hφ hδu htu hsd
      have hP : fderiv ℝ (graphDy C F) (sectionGaussY Y F (ψ u)) yDirection ≠ 0 :=
        by rwa [hu,hcur]
      have hd := gaussScalarInSeed_direction a.1.val C Y ψ F R u (hu.symm ▸ hcs) hys hyroot hP
      dsimp only at hd
      rw [hu,hcur,hrs,hφ,hδu,htu,hsd] at hd
      change fderiv ℝ (fun P => gaussScalarInSeed a.1.val C Y ψ (P,u)) F R = _
      rw [hd]
      by_cases h : a.1.val = 0
      · simp only [if_pos h,W,K,map_add,map_sub,map_mul,eval_C]
        ring
      · simp only [if_neg h,W,K,map_add,map_sub,map_mul,map_zero,eval_C]
        ring
  have hRow' : (fun u => fderiv ℝ (fun P => rowGerm m C Y ψ G a (P,u)) F R) =ᶠ[𝓝[Set.univ] (0 : Tangent)]
      fun u => eval u (modelRowPolynomial k n A B C' κ ℓ r₀ (G.symm yDirection) φ a c) := by
    simpa using hRow
  have hD := hRow'.iteratedFDerivWithin_eq (𝕜 := ℝ) hRow.eq_of_nhds
    ((rowPair w a).1 + (rowPair w a).2)
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at hD
  have he : spatialTaylorCoeff (rowPair w a).1 (rowPair w a).2
      (fun u => fderiv ℝ (fun P => rowGerm m C Y ψ G a (P,u)) F R) =
      spatialTaylorCoeff (rowPair w a).1 (rowPair w a).2
        (fun u => eval u (modelRowPolynomial k n A B C' κ ℓ r₀ (G.symm yDirection) φ a c)) := by
    unfold spatialTaylorCoeff
    rw [hD]
  rw [fullGaussAtlas_row_fderiv w C Y ψ G F R a hψ hY' hC hCY,he,spatialTaylorCoeff_eval,
    modelMovingMatrix_read_poly]
  rfl

end PaperI.GaussAtlas
