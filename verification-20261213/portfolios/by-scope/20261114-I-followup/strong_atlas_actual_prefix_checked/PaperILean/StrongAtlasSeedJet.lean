import PaperILean.StrongAtlasJetAlgebra

noncomputable section

namespace PaperI.StrongAtlas

open Filter
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open MvPolynomial

/-- The actual output map takes equal values for two fixed representatives with
the same admissible seed jet, throughout the same coefficient neighborhood. -/
theorem actualOutput_seed_jet_germ (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (Γ : CoefficientParameters D → ℝ) (ψ v : Tangent → Tangent)
    (F : FullCoefficients D) (Ω : Set (CoefficientParameters D))
    (hΩ : IsOpen Ω) (hbase : baseParameter D F ∈ Ω)
    (hΓ : ContDiffOn ℝ ((2*D+3 : ℕ) : WithTop ℕ∞) Γ Ω)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hv : ContDiffAt ℝ (2*D : ℕ) v 0)
    (hψ0 : ψ 0 = 0) (hv0 : v 0 = ψ 0)
    (hjet : ∀ n ≤ 2*D, iteratedFDeriv ℝ n v 0 = iteratedFDeriv ℝ n ψ 0) :
    actualOutput D w v Γ =ᶠ[𝓝 F] actualOutput D w ψ Γ := by
  have hdrop : ContinuousAt (dropConstant D) F := by
    apply continuousAt_pi.mpr
    intro a
    exact (continuous_apply a.val).continuousAt
  have hpar : ContinuousAt (fun P : FullCoefficients D => baseParameter D P) F :=
    hdrop.prodMk continuousAt_const
  filter_upwards [hpar.eventually (hΩ.eventually_mem hbase)] with P hP
  ext row
  have hle := selectedRow_tangent_order_le D hD w row
  have hid : ContDiffAt ℝ (2*D : ℕ) (id : Tangent → Tangent) 0 := contDiffAt_id
  simpa only [actualOutput_apply] using
    (show (if row.val.1 = 1 then
      spatialTaylorCoeff row.val.2.1 row.val.2.2 (graphInSeed D v Γ P)
      else spatialTaylorCoeff row.val.2.1 row.val.2.2 (scalarInSeed D v Γ P row.val.1)) =
      if row.val.1 = 1 then
        spatialTaylorCoeff row.val.2.1 row.val.2.2 (graphInSeed D ψ Γ P)
      else spatialTaylorCoeff row.val.2.1 row.val.2.2 (scalarInSeed D ψ Γ P row.val.1) from by
        split_ifs
        · have hg := graphInSeed_contDiffAt D id Γ P Ω hΩ hP hΓ hid rfl
          have hg' : ContDiffAt ℝ (2*D : ℕ) (graphSection D Γ P) (ψ 0) := by
            simpa only [graphInSeed,id_eq,hψ0] using hg
          simp only [spatialTaylorCoeff]
          rw [show graphInSeed D v Γ P = graphSection D Γ P ∘ v from rfl,
            show graphInSeed D ψ Γ P = graphSection D Γ P ∘ ψ from rfl,
            jet_comp_of_representatives hle hψ hv hg' hv0 hjet]
        · have hs := scalarInSeed_contDiffAt D id Γ P Ω hΩ hP hΓ hid rfl row.val.1
          have hp : ContDiffAt ℝ (2*D : ℕ) (scalarInSeed D id Γ P row.val.1) (ψ 0) := by
            simpa only [hψ0] using hs
          simp only [spatialTaylorCoeff]
          rw [show scalarInSeed D v Γ P row.val.1 =
              scalarInSeed D id Γ P row.val.1 ∘ v from rfl,
            show scalarInSeed D ψ Γ P row.val.1 =
              scalarInSeed D id Γ P row.val.1 ∘ ψ from rfl,
            jet_comp_of_representatives hle hψ hv hp hv0 hjet])

/-- A smooth polynomial replacement of the fixed tangential seed gives the same
actual output and coefficient derivative, using exactly the displayed finite
external data. -/
theorem actualOutput_polynomial_seed_replacement (D : ℕ) (hD : 6 ≤ D)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent)
    (F : FullCoefficients D) (Ω : Set (CoefficientParameters D))
    (hΩ : IsOpen Ω) (hbase : baseParameter D F ∈ Ω)
    (hΓ : ContDiffOn ℝ ((2*D+3 : ℕ) : WithTop ℕ∞) Γ Ω)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0 = 0) :
    ∃ v : Tangent → Tangent, v 0 = 0 ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) v ∧
      fderiv ℝ v 0 = fderiv ℝ ψ 0 ∧
      ∀ w, actualOutput D w v Γ =ᶠ[𝓝 F] actualOutput D w ψ Γ := by
  let v : Tangent → Tangent :=
    fun x a => eval x (tangentTaylorPolynomial (2*D) (fun y => ψ y a))
  obtain ⟨h0,hv,htens⟩ := jet_representative_pi (2*D) ψ hψ
  refine ⟨v,h0.trans hψ0,hv,?_,?_⟩
  · ext u a
    have ht := congrArg (fun T : Tangent[×1]→L[ℝ] Tangent => T (fun _ => u) a)
      (htens 1 (by omega))
    simpa only [iteratedFDeriv_one_apply] using ht
  · intro w
    exact actualOutput_seed_jet_germ D hD w Γ ψ v F Ω hΩ hbase hΓ hψ
      (hv.of_le le_top).contDiffAt hψ0 h0 htens

end PaperI.StrongAtlas
