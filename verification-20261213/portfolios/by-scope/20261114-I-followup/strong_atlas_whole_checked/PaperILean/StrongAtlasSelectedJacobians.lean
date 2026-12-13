import PaperILean.StrongAtlasAbsoluteJacobians
import PaperILean.IndexCombinatorics

noncomputable section

namespace PaperI.StrongAtlas

open Filter MvPolynomial
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)

theorem literal_strongAtlas_retained_count (w : Bool) (D : ℕ) (hD : 6≤D) :
    Fintype.card (RetainedRows w D) = PaperI.dimension D := by
  classical
  exact (Fintype.card_congr (outputComplementEquiv w D hD).symm).trans
    ((Fintype.card_congr (nonconstantIndexEquiv D).symm).trans (card_monomialIndex D))

private theorem fullOutput_contDiffAt_of_seed (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (F : FullCoefficients D) (Ω : Set (CoefficientParameters D))
    (hΩ : IsOpen Ω) (hB : baseParameter D F ∈ Ω)
    (hΓ : ContDiffOn ℝ (2*D+3 : ℕ) Γ Ω)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0) :
    ContDiffAt ℝ 1 (actualOutput D w ψ Γ) F := by
  obtain ⟨v,hv0,hv,_,he⟩ :=
    actualOutput_polynomial_seed_replacement D hD Γ ψ F Ω hΩ hB hΓ hψ hψ0
  have hG : ContDiffAt ℝ (2*D+1 : ℕ) Γ (baseParameter D F) :=
    (hΓ.contDiffAt (hΩ.mem_nhds hB)).of_le
      (by exact_mod_cast (show 2*D+1 ≤ 2*D+3 by omega))
  have ha := actualOutput_joint_contDiffAt D hD w Γ v F hv0 (hv.of_le le_top).contDiffAt hG
  exact ha.congr_of_eventuallyEq (he w).symm

private theorem retainedOutput_contDiffAt_of_full (D : ℕ) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (hF : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) (zeroInsert (zeroIndex D) a)) :
    ContDiffAt ℝ 1 (retainedActualOutput D w ψ Γ) a := by
  let i := zeroInsertContinuous D
  let o := keepOutputContinuous D w
  have heq : retainedActualOutput D w ψ Γ = o ∘ (actualOutput D w ψ Γ) ∘ i := by
    funext x r
    change _ = actualOutput D w ψ Γ (zeroInsertContinuous D x) r.val
    rw [zeroInsertContinuous_apply]
    rfl
  have h' : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) (i a) := by
    simpa only [i,zeroInsertContinuous_apply] using hF
  rw [heq]
  exact o.contDiff.contDiffAt.comp a (h'.comp a i.contDiff.contDiffAt)

/-- Actual normalized selected root, its two original lists, and the exact
derivatives, including the polynomial ordinary formula at zero mixed term. -/
theorem strong_atlas_selected_jacobians (D : ℕ) (hD : 6≤D) :
    (∀ w, Fintype.card (RetainedRows w D) = PaperI.dimension D) ∧
    ∃ (g : Polynomial ℝ) (K : ℝ), g.eval 0 ≠ 0 ∧ g.natDegree ≤ tD D/2 ∧ 0<K ∧
      ∀ (a : NonconstantCoefficients D) (c : Tangent → ℝ)
        (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent),
        c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
        (∀ᶠ t in 𝓝 (0 : Tangent), normalAtParameter D (a,t) 1 (c t)=0) →
        normalAtParameter D (a,0) 2 0 ≠ 0 →
        ψ 0=0 → HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0 →
        ContDiffAt ℝ (2*D : ℕ) ψ 0 →
        ∃ (Γ : CoefficientParameters D → ℝ) (Ω : Set (CoefficientParameters D)),
          IsOpen Ω ∧ (a,0)∈Ω ∧ ContDiffOn ℝ (2*D+3 : ℕ) Γ Ω ∧
          (∀ p ∈ Ω, normalAtParameter D p 1 (Γ p)=0 ∧ normalAtParameter D p 2 (Γ p)≠0) ∧
          ((fun v => Γ (a,v)) =ᶠ[𝓝 (0 : Tangent)] c) ∧
          (∀ w, retainedActualOutput D w ψ Γ a =
            fun r => actualOutputWithGraph D w ψ c (zeroInsert (zeroIndex D) a) r.val) ∧
          (∀ w, ContDiffAt ℝ 1 (retainedActualOutput D w ψ Γ) a) ∧
          let A := spatialTaylorCoeff 2 0 (c ∘ ψ)
          let b := spatialTaylorCoeff 1 1 (c ∘ ψ)
          let C := spatialTaylorCoeff 0 2 (c ∘ ψ)
          let p := normalAtParameter D (a,0) 2 0
          let J := |(tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det|^(chi D) *
            |p|⁻¹^((D-2)^2+2)
          |actualRetainedJacobian D hD false ψ Γ a| = J *
              |∑ j ∈ Finset.range (tD D/2+1), g.coeff j * (A*C)^j * b^(tD D-2*j)| ∧
          (b≠0 → |actualRetainedJacobian D hD false ψ Γ a| =
            J * |b^(tD D)*g.eval (A*C/b^2)|) ∧
          |actualRetainedJacobian D hD true ψ Γ a| = K * J * |A|^(tD D) := by
  refine ⟨fun w => literal_strongAtlas_retained_count w D hD,?_⟩
  obtain ⟨g,K,hg,hdeg,hK,hMain⟩ := actual_strongAtlas_absolute_formulas D hD
  refine ⟨g,K,hg,hdeg,hK,?_⟩
  intro a c ψ M hc0 hc1 hc hp hψ0 hψ1 hψ
  let F := zeroInsert (zeroIndex D) a
  have hd : dropConstant D F = a := by
    funext r
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ a r
  have hroot : ∀ᶠ v in 𝓝 (0 : Tangent), normalValue D F 1 ![c v,v 0,v 1]=0 :=
    hc.mono (fun v hv => hv)
  have hP : normalValue D F 2 0 ≠ 0 := by
    have hZ : (![0,0,0] : Fin 3 → ℝ)=0 := by
      ext i
      fin_cases i <;> rfl
    simpa only [normalAtParameter,Prod.fst,Prod.snd,Pi.zero_apply,hZ] using hp
  obtain ⟨Γ,Ω,U,hΩ,hB,hSmooth,hΓ0,hR,hPiv,hU,hUbase,hUnique,hsource⟩ :=
    actual_critical_graph_family D F c hc0 hc1.continuousAt hroot hP
  have hb : (a,0)∈Ω := by simpa only [baseParameter,hd] using hB
  have hsrc : (fun t => Γ (a,t)) =ᶠ[𝓝 (0 : Tangent)] c := by simpa only [hd] using hsource
  refine ⟨Γ,Ω,hΩ,hb,hSmooth,fun p hp => ⟨hR p hp,hPiv p hp⟩,hsrc,?_,?_,?_⟩
  · intro w
    funext r
    exact congrFun (actualOutput_eq_source_graph D w ψ Γ F c hψ.continuousAt hψ0 hsource) r.val
  · intro w
    exact retainedOutput_contDiffAt_of_full D w ψ Γ a
      (fullOutput_contDiffAt_of_seed D hD w ψ Γ F Ω hΩ hB hSmooth hψ hψ0)
  · exact hMain ψ M a c Γ Ω hΩ hb hSmooth hR hPiv hψ0 hψ1 hψ hc0 hc1 hsrc

end PaperI.StrongAtlas
