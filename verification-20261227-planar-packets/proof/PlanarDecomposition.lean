import WindowBounds
import WindowIdentity
import PacketFamiliesUniform

/-! The Supplement's affine frequency decomposition, S118–145. The family,
cell grid, cutoffs and overlap exponent precede β. One lower radius works
for all requested error orders, frequencies, amplitudes and refinements.
All three estimates and the identity use the same catalogue and windows. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction Filter
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.PlanarPacket.Projected
open Retained

theorem planar_decomposition (qe : PublishedRealSemialgebraicity)
    (pc : PublishedPrincipalMinorCriterion)
    (CX ε W : ℝ) (hW : 1 ≤ W) (hCX : 2 ≤ CX) (hε : 0 < ε) :
    ∃ eps η c₁ c₂ κ Ccount M : ℝ,
      ∃ (hη : 0 < η) (hκ : 0 < κ),
      0 < eps ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < Ccount ∧ 0 < M ∧
      ∃ derivativeBound : ℕ → ℝ, (∀ m, 0 < derivativeBound m) ∧
      ∃ (h : ℝ) (T : Finset Label) (A : ℝ),
        0 < h ∧ 0 < A ∧ PlanarStoppedJetCellProperties M (1/4) ε h T ∧
        Enlarged T M (1/4) h A ∧
        ∃ D : ℝ, 0 < D ∧
        ∃ ψ : ∀ R : ℝ, 2 ≤ R →
          Catalogue (κ/(2*R)) η (c₂*(c₁*(eps/(Real.log (CX*R))^2))) →
            (Fin 9 → ℝ) → Plane → ℝ,
        (∀ (R : ℝ) (hR : 2 ≤ R),
        let ρ := c₁*(eps/(Real.log (CX*R))^2)
        let ζ := c₂*ρ
        let L := κ/(2*R)
        let center : Catalogue L η ζ → Plane :=
          fun i => catalogueCenter L (η/240) (η/240) ζ i.val
        let frame : Catalogue L η ζ → Frame :=
          fun i => cataloguePositiveFrame L η (div_pos hκ (by linarith)) hη i.val
        let ax := fun i : Catalogue L η ζ => catalogueAxes L (η/240) i.val
        SourceCatalogueGeometry κ η R ζ ∧
        ((sourceCatalogueAxisPairs κ η R ζ).card : ℝ) ≤ Ccount*(sourceLogScale CX R)^2 ∧
        (∀ j, Measurable (fun p : Plane × (Fin 9 → ℝ) => ψ R hR j p.2 p.1)) ∧
        ∀ ξ : Fin 9 → ℝ, coordinateL2Norm ξ ≤ 2*R →
          active_data ξ M ρ derivativeBound center frame (fun j => ψ R hR j ξ)
            (fun i => (ax i).1) (fun i => (ax i).2)) ∧
        ∃ E : ℝ, 0 < E ∧
        ∀ β : ℝ, 0 < β → β < 1/1000 → ∃ B R₀ : ℝ, 0 < B ∧ 2 ≤ R₀ ∧
          (∀ R : ℝ, R₀ ≤ R →
            let ρ := c₁*(eps/(Real.log (CX*R))^2)
            let ζ := c₂*ρ
            0 < ρ ∧ ρ ≤ 1 ∧ 0 < ζ ∧ ζ ≤ 1 ∧
            typeBounds CX eps η c₁ c₂ κ R ζ D W (R^β) M h A Ccount B E T) ∧
          ∀ m : ℝ, ∃ (n : ℕ) (C : ℝ), 2*m/β < n ∧ 0 < C ∧
          ∀ R : ℝ, R₀ ≤ R → ∀ hR : 2 ≤ R,
          let ρ := c₁*(eps/(Real.log (CX*R))^2)
          let ζ := c₂*ρ
          ∀ ξ : Fin 9 → ℝ, R ≤ 1 + coordinateL2Norm ξ ∧ 1 + coordinateL2Norm ξ < 2*R →
          ∀ f : Plane → ℂ, AllDim.SmoothCompactAmplitude f → (∀ u ∉ amplitudeWindow, f u = 0) →
          ∀ U : ℝ, 0 ≤ U → (∀ j ≤ n+2, ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ U) →
            typeFormula κ η R ζ D T M h W (R^β) ρ (packetConstant U derivativeBound)
              (C*U*R^(-m)) (fun j => ψ R hR j ξ) f ξ := by
  obtain ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,N,hN,h,T,A,hh,hA,ht,hg,D,hD,
    ψ,geo,Rp,series⟩ := packet_families_uniform CX ε W hW hCX hε
  obtain ⟨E,hE,hb⟩ := window_bounds (D := D) (Ccount := Ccount) qe pc hCX he hη h₁ h₂ hκ
    hW hA hg
  refine ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,N,hN,h,T,A,hh,hA,ht,hg,D,hD,
    ψ,geo,E,hE,?_⟩
  intro β hβ hβ'
  obtain ⟨B,hB,hev⟩ := hb β hβ
  obtain ⟨Rw,hw⟩ := eventually_atTop.mp (hev.and (small_scales hCX he h₁ h₂))
  let R₀ := max 2 (max Rp Rw)
  have hr : 2 ≤ R₀ := le_max_left _ _
  refine ⟨B,R₀,hB,hr,?_,?_⟩
  · intro R hR ρ ζ
    have h := hw R ((le_max_right Rp Rw).trans ((le_max_right _ _).trans hR))
    obtain ⟨hρ,hρ',hζ,hζ',_⟩ := h.2
    have hr' := hr.trans hR
    exact ⟨hρ,hρ',hζ,hζ',h.1 hr' (geo R hr').1 (geo R hr').2.1⟩
  · intro m
    obtain ⟨n,C,hn,hc,hs⟩ := series β hβ (by linarith) m
    refine ⟨n,C,hn,hc,?_⟩
    intro R hR hr' ρ ζ ξ hann f hf hu U hU hd
    have hpr : Rp ≤ R := (le_max_left Rp Rw).trans ((le_max_right _ _).trans hR)
    have hp := (hs R hpr hr').2.2.2.2 ξ hann f hf hu U hU hd
    exact type_reconstruction hκ hη hr' (geo R hr').1 hp

#print axioms planar_decomposition
end PaperI.PlanarPacket.Projected
