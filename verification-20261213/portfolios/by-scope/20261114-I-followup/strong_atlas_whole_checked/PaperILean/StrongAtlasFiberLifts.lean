import PaperILean.StrongAtlasFiberRelation
import PaperILean.StrongAtlasReducedMap

noncomputable section

namespace PaperI.StrongAtlas

open Filter Set MvPolynomial
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)

attribute [local irreducible] normalValue substitutedRestriction

private theorem root_coeff_order (e : Fin 2 →₀ ℕ) : e.degree = e 0+e 1 := by
  rw [Finsupp.degree_eq_weight_one,← rowExponent_expand e,weight_rowExponent]
  simp [rowExponent_coordinates]

def actualAtlasSeed (D : ℕ) (ψ : Tangent → Tangent) : AtlasSeed D → ℝ :=
  fun a => coeff a.2.val (tangentTaylorPolynomial (2*D) (fun u => ψ u a.1))

theorem atlasFiber_seed_actual (D : ℕ) (ψ : Tangent → Tangent) (i : Fin 2) :
    atlasFiber_seed D (actualAtlasSeed D ψ) i =
      tangentTaylorPolynomial (2*D) (fun u => ψ u i) := by
  unfold atlasFiber_seed actualAtlasSeed
  exact (tangentTaylorPolynomial_eq_tangentJetPolynomial (2*D) (fun u => ψ u i)).symm

def actualAtlasLift (D : ℕ) (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D) : AtlasFiberPoint D → ℝ :=
  let F := zeroInsert (zeroIndex D) a
  Sum.elim F (fun e => coeff e.val
    (tangentTaylorPolynomial (2*D) (graphInSeed D ψ Γ F)))

theorem atlasFiber_graph_actual (D : ℕ) (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D) :
    atlasFiber_graph D (actualAtlasLift D ψ Γ a) =
      tangentTaylorPolynomial (2*D) (graphInSeed D ψ Γ (zeroInsert (zeroIndex D) a)) :=
  (tangentTaylorPolynomial_eq_tangentJetPolynomial _ _).symm

theorem actualAtlasLift_phase (D : ℕ) (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D) :
    atlasFiber_phase D (actualAtlasLift D ψ Γ a) = zeroInsert (zeroIndex D) a := rfl

theorem actualAtlasLift_phase_recovery (D : ℕ) (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D) :
    dropConstant D (atlasFiber_phase D (actualAtlasLift D ψ Γ a)) = a := by
  ext j
  change zeroInsert (zeroIndex D) a j.val = _
  exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ a j

private theorem actualAtlasLift_coord (D : ℕ) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D) (i : Fin 3) :
    atlasFiber_coordinates D (actualAtlasSeed D ψ) (actualAtlasLift D ψ Γ a) i =
      tangentTaylorPolynomial (2*D) (fun u =>
        physicalCoordinates D Γ ψ (zeroInsert (zeroIndex D) a) u i) := by
  fin_cases i
  · exact atlasFiber_graph_actual D ψ Γ a
  · exact atlasFiber_seed_actual D ψ 0
  · exact atlasFiber_seed_actual D ψ 1

private theorem atlasLift_physical_jet_smooth (D : ℕ) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (a,0)) :
    ContDiffAt ℝ (2*D : ℕ) (physicalCoordinates D Γ ψ (zeroInsert (zeroIndex D) a)) 0 := by
  have hbase : baseParameter D (zeroInsert (zeroIndex D) a) = (a,0) := by
    exact Prod.ext (actualAtlasLift_phase_recovery D ψ Γ a) rfl
  have hg := graphInSeed_joint_contDiffAt D (2*D) (zeroInsert (zeroIndex D) a)
    Γ ψ hψ0 hψ (hbase.symm ▸ hΓ)
  have hs : ContDiffAt ℝ (2*D : ℕ) (graphInSeed D ψ Γ (zeroInsert (zeroIndex D) a)) 0 :=
    hg.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hs
  · exact (contDiffAt_pi.mp hψ) 0
  · exact (contDiffAt_pi.mp hψ) 1

private theorem atlasLift_restriction (D : ℕ) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (a,0)) (r i j : ℕ) (hle : i+j≤2*D) :
    coeff (rowExponent i j)
      (substitutedRestriction D (atlasFiber_coordinates D (actualAtlasSeed D ψ)
        (actualAtlasLift D ψ Γ a)) r (atlasFiber_phase D (actualAtlasLift D ψ Γ a))) =
      spatialTaylorCoeff i j (scalarInSeed D ψ Γ (zeroInsert (zeroIndex D) a) r) := by
  unfold substitutedRestriction
  rw [actualAtlasLift_phase]
  have heq := funext (actualAtlasLift_coord D ψ Γ a)
  rw [heq]
  rw [coeff_substituted_tangentTaylor _ _ _ _ _
    (atlasLift_physical_jet_smooth D ψ Γ a hψ hψ0 hΓ) hle]
  unfold scalarInSeed normalValue
  rfl

private theorem atlasLift_graph_smooth (D : ℕ) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (a,0)) :
    ContDiffAt ℝ (2*D : ℕ) (graphInSeed D ψ Γ (zeroInsert (zeroIndex D) a)) 0 := by
  let q := physicalCoordinates D Γ ψ (zeroInsert (zeroIndex D) a)
  change ContDiffAt ℝ (2*D : ℕ) (fun u => q u 0) 0
  exact (contDiffAt_pi.mp (atlasLift_physical_jet_smooth D ψ Γ a hψ hψ0 hΓ)) 0

theorem atlasFiber_graph_actual_center (D : ℕ) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (a,0)) :
    constantCoeff (atlasFiber_graph D (actualAtlasLift D ψ Γ a)) = Γ (a,0) := by
  rw [atlasFiber_graph_actual,
    constantCoeff_tangentTaylorPolynomial _ _ (atlasLift_graph_smooth D ψ Γ a hψ hψ0 hΓ)]
  rw [graphInSeed,graphSection,hψ0]
  exact congrArg Γ (Prod.ext (actualAtlasLift_phase_recovery D ψ Γ a) rfl)

theorem atlasFiber_seed_actual_center (D : ℕ) (ψ : Tangent → Tangent)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0) (i : Fin 2) :
    constantCoeff (atlasFiber_seed D (actualAtlasSeed D ψ) i) = 0 := by
  rw [atlasFiber_seed_actual,constantCoeff_tangentTaylorPolynomial _ _ ((contDiffAt_pi.mp hψ) i)]
  simp [hψ0]

theorem atlasFiber_projection_actual (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (a,0))
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), normalAtParameter D (a,v) 1 (Γ (a,v)) = 0) :
    actualAtlasLift D ψ Γ a ∈ projectionFiber (atlasFiberRelation D w)
      (Sum.elim (actualAtlasSeed D ψ) (retainedActualOutput D w ψ Γ a)) := by
  apply (atlasFiber_projection_iff D w _ _ _).2
  refine ⟨StrongAtlasFixedQuotientAlgebra.zeroInsert_at _ _,?_,?_⟩
  · intro e
    have he : e.val 0+e.val 1≤2*D := (root_coeff_order _).symm ▸ e.property
    have heq := atlasLift_restriction D ψ Γ a hψ hψ0 hΓ 1 (e.val 0) (e.val 1) he
    rw [rowExponent_expand] at heq
    rw [heq]
    have hψcast : Tendsto ψ (𝓝 (0 : Tangent)) (𝓝 (0 : Tangent)) := by
      simpa only [ContinuousAt,hψ0] using hψ.continuousAt
    have ha : (fun v => scalarInSeed D ψ Γ (zeroInsert (zeroIndex D) a) 1 v) =ᶠ[𝓝 (0 : Tangent)]
        (fun _ => 0) := by
      filter_upwards [hψcast.eventually hRoot] with u hu
      have hdrop := actualAtlasLift_phase_recovery D ψ Γ a
      unfold scalarInSeed graphInSeed graphSection
      rw [show dropConstant D (zeroInsert (zeroIndex D) a)=a from hdrop]
      unfold normalAtParameter at hu
      exact hu
    rw [spatialTaylorCoeff_eq_of_germ _ _ ha]
    simpa only [map_zero,coeff_zero] using
      (spatialTaylorCoeff_eval (e.val 0) (e.val 1) (0 : BiPoly))
  · intro row
    unfold atlasFiber_readout retainedActualOutput
    rw [actualOutput_apply]
    by_cases hr : row.val.val.1=1
    · rw [if_pos hr,if_pos hr,atlasFiber_graph_actual]
      exact coeff_tangentTaylorPolynomial _ _ (atlasLift_graph_smooth D ψ Γ a hψ hψ0 hΓ) _ _
        (selectedRow_tangent_order_le D hD w row.val)
    · rw [if_neg hr,if_neg hr]
      exact atlasLift_restriction D ψ Γ a hψ hψ0 hΓ _ _ _
        (selectedRow_tangent_order_le D hD w row.val)

end PaperI.StrongAtlas
