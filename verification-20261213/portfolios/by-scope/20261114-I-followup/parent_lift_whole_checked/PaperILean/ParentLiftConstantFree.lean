import PaperILean.ParentLiftBlock

noncomputable section

namespace PaperI.ParentLift

open MvPolynomial Filter Set
open scoped Topology
open IteratedNormalFiltrationBasis StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotient (outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DerivativeAtlasClosure (coordinateJacobian)

attribute [local irreducible] fullPolynomial normalValue

theorem basePolynomial (k : ℕ) (F : CoefficientSpace k) :
    (fullPolynomial k (zeroInsert (zeroIndex k) (coefficientsInDegree k F))).val =
      coefficientPolynomial F := by
  classical
  let Q := fullPolynomial k (zeroInsert (zeroIndex k) (coefficientsInDegree k F))
  apply MvPolynomial.ext
  intro e
  by_cases he : e.sum (fun _ n => n) ≤ k
  · let q : FullIndex k := ⟨fun i => e i, by
      rw [sourceDegree] at he
      change e 0 + e 1 + e 2 + 2 ≤ k + 2
      omega⟩
    have hq : QuadraticMonomialSpan.sourceExponent q.val = e := by
      ext i
      fin_cases i <;> simp [QuadraticMonomialSpan.sourceExponent, q, Finsupp.single_apply]
    have hget := fullCoefficientEquiv_apply k Q q
    change _ = coeff _ Q.val at hget
    rw [hq] at hget
    have hread : fullCoefficientEquiv k Q =
        zeroInsert (zeroIndex k) (coefficientsInDegree k F) := by
      unfold Q fullPolynomial
      exact LinearEquiv.apply_symm_apply _ _
    rw [hread] at hget
    change coeff e Q.val = _
    rw [← hget]
    by_cases hz : q=zeroIndex k
    · have he0 : e=0 := by
        rw [← hq,hz]
        ext i
        fin_cases i <;> simp [QuadraticMonomialSpan.sourceExponent, zeroIndex]
      rw [hz, StrongAtlasFixedQuotientAlgebra.zeroInsert_at,he0]
      exact (coefficientPolynomial_constantCoeff F).symm
    · let q' : NonconstantIndex k := ⟨q,hz⟩
      let a := (nonconstantIndexEquiv k).symm q'
      have hcoef : monomialExponent a = e := by
        have hna := (nonconstantIndexEquiv k).apply_symm_apply q'
        have hval := congrArg (fun t : NonconstantIndex k => t.val.val) hna
        ext i
        have hi := congrFun hval i
        change monomialExponent a i = e i at hi
        exact hi
      rw [← hcoef, coefficientPolynomial_coeff]
      exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ _ q'
  · have hQ : coeff e Q.val = 0 := by
      by_cases hn : coeff e Q.val = 0
      · exact hn
      · exact (he ((le_totalDegree (mem_support_iff.mpr hn)).trans
          ((mem_restrictTotalDegree _ _ _).mp Q.property))).elim
    have hF : coeff e (coefficientPolynomial F) = 0 := by
      by_cases hn : coeff e (coefficientPolynomial F) = 0
      · exact hn
      · exact (he ((le_totalDegree (mem_support_iff.mpr hn)).trans (coefficientPolynomial_totalDegree F))).elim
    exact hQ.trans hF.symm

theorem baseNormal (k : ℕ) (F : CoefficientSpace k) (j : ℕ) (u : Fin 3 → ℝ) :
    normalValue k (zeroInsert (zeroIndex k) (coefficientsInDegree k F)) j u =
      originalNormalPhase F j u := by
  unfold normalValue
  rw [basePolynomial k F, DerivativeAtlasGraphParameter.normalPhase_eq_eval_dX, dX_eq_normalDerivative]

def retainedSquare (D : ℕ) (hD : 6≤D) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D) : NonconstantCoefficients D :=
  fun i => retainedActualOutput D w ψ Γ a (outputComplementEquiv w D hD i)

theorem retainedSquare_det (D : ℕ) (hD : 6≤D) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (ha : ContDiffAt ℝ 1 (retainedActualOutput D w ψ Γ) a) :
    (coordinateJacobian (retainedSquare D hD w ψ Γ) a).det = actualRetainedJacobian D hD w ψ Γ a := by
  let E := (LinearEquiv.funCongrLeft ℝ ℝ (outputComplementEquiv w D hD)).toContinuousLinearEquiv
  have h : HasFDerivAt (retainedSquare D hD w ψ Γ)
      ((E : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D).comp
        (fderiv ℝ (retainedActualOutput D w ψ Γ) a)) a :=
    (E : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D).hasFDerivAt.comp
      a (ha.differentiableAt le_rfl).hasFDerivAt
  rw [coordinateJacobian_eq_toMatrix _ _ h.differentiableAt, h.fderiv]
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, LinearMap.toMatrix'_apply]
  rfl

def baseAtlas (D : ℕ) (hD : 6≤D) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (F : CoefficientSpace D) : CoefficientSpace D :=
  (coefficientsInDegree D).symm (retainedSquare D hD w ψ Γ (coefficientsInDegree D F))

theorem baseAtlas_signed {D : ℕ} (hD : 6≤D) (F : CoefficientSpace D)
    (c : Tangent → ℝ) (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
    (hc0 : c 0=0) (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hc : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1]=0)
    (hp : originalNormalPhase F 2 0 ≠ 0)
    (hψ0 : ψ 0=0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) :
    ∃ (Γ : CoefficientParameters D → ℝ) (Ω : Set (CoefficientParameters D)),
      IsOpen Ω ∧ (coefficientsInDegree D F,0) ∈ Ω ∧
      (∀ p∈Ω, normalAtParameter D p 1 (Γ p)=0 ∧ normalAtParameter D p 2 (Γ p)≠0) ∧
      ((fun v => Γ (coefficientsInDegree D F,v)) =ᶠ[𝓝 (0:Tangent)] c) ∧
      (∀ w, retainedActualOutput D w ψ Γ (coefficientsInDegree D F) =
        fun row => actualOutputWithGraph D w ψ c
          (zeroInsert (zeroIndex D) (coefficientsInDegree D F)) row.val) ∧
      ∀ w, ContDiffAt ℝ 1 (baseAtlas D hD w ψ Γ) F ∧
        (-originalNormalPhase F 2 0)^((D-2)^2+2) * (coordinateJacobian (baseAtlas D hD w ψ Γ) F).det =
          quadraticDet D hD w (spatialTaylorCoeff 2 0 (c ∘ ψ))
            (spatialTaylorCoeff 1 1 (c ∘ ψ)) (spatialTaylorCoeff 0 2 (c ∘ ψ)) *
          (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ chi D := by
  let a := coefficientsInDegree D F
  have hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), normalAtParameter D (a,v) 1 (c v)=0 := by
    filter_upwards [hc] with v hv
    exact (baseNormal D F 1 _).trans hv
  have hPivotEq : normalAtParameter D (a,0) 2 0 = originalNormalPhase F 2 0 := by
    unfold normalAtParameter
    exact (congrArg (normalValue D (zeroInsert (zeroIndex D) a) 2)
      (show (![0,(0:Tangent) 0,(0:Tangent) 1]:Fin 3→ℝ)=0 by ext i; fin_cases i <;> rfl)).trans
      (baseNormal D F 2 0)
  obtain ⟨_, hg⟩ := strong_atlas_selected_jacobians D hD
  obtain ⟨g,K,hg0,hdeg,hK,hSelected⟩ := hg
  obtain ⟨Γ,Ω,hΩ,hb,hΓ,hgood,hΓc,hOutput,hDiff,_⟩ :=
    hSelected a c ψ M hc0 hc1 hRoot (fun h => hp (hPivotEq.symm.trans h)) hψ0 hψ1 hψ
  refine ⟨Γ,Ω,hΩ,hb,hgood,hΓc,hOutput,?_⟩
  intro w
  let E := (LinearEquiv.funCongrLeft ℝ ℝ (outputComplementEquiv w D hD)).toContinuousLinearEquiv
  have hSq : ContDiffAt ℝ 1 (retainedSquare D hD w ψ Γ) a :=
    E.contDiff.contDiffAt.comp a (hDiff w)
  have hTotal : ContDiffAt ℝ 1 (baseAtlas D hD w ψ Γ) F := by
    unfold baseAtlas
    have hh := hSq.comp F (coefficientsInDegree D).contDiff.contDiffAt
    exact (coefficientsInDegree D).symm.contDiff.contDiffAt.comp F hh
  refine ⟨hTotal,?_⟩
  have hGauge := coordinateJacobian_reindex (nonconstantIndexEquiv D).symm
    (retainedSquare D hD w ψ Γ) F (hSq.differentiableAt le_rfl)
  change (coordinateJacobian (baseAtlas D hD w ψ Γ) F).det =
    (coordinateJacobian (retainedSquare D hD w ψ Γ) a).det at hGauge
  rw [hGauge, retainedSquare_det D hD w ψ Γ a (hDiff w), ← hPivotEq]
  exact actual_strongAtlas_signed_formula D hD w ψ M a c Γ Ω hΩ hb hΓ
    (fun p hp => (hgood p hp).1) (fun p hp => (hgood p hp).2) hψ0 hψ1 hψ hc0 hc1 hΓc

end PaperI.ParentLift
