import PacketUniform
import PacketFamilies

/-! S694–720. The physical construction and all loss constants precede
the amplitude and its finite derivative bound. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.PlanarPacket.Retained
open Filter

theorem finite_bound (f : Plane → ℂ) (hf : AllDim.SmoothCompactAmplitude f) (n : ℕ) :
    ∃ U : ℝ, 0 < U ∧ ∀ j ≤ n+2, ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ U :=
  PlanarShrinking.amplitude_derivatives_bounded f hf (n+2)

#print axioms finite_bound

theorem packet_families_uniform (CX ε W : ℝ) (hW : 1 ≤ W) (hCX : 2 ≤ CX) (hε : 0 < ε) :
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
        ∃ R₀ : ℝ, ∀ β : ℝ, 0 < β → β ≤ 2/3 → ∀ m : ℝ,
          ∃ (n : ℕ) (C : ℝ), 2*m/β < n ∧ 0 < C ∧
          ∀ R : ℝ, R₀ ≤ R → ∀ hR : 2 ≤ R,
          let ρ := c₁*(eps/(Real.log (CX*R))^2)
          let ζ := c₂*ρ
          let L := κ/(2*R)
          let center : Catalogue L η ζ → Plane :=
            fun i => catalogueCenter L (η/240) (η/240) ζ i.val
          let frame : Catalogue L η ζ → Frame :=
            fun i => cataloguePositiveFrame L η (div_pos hκ (by linarith)) hη i.val
          let ax := fun i : Catalogue L η ζ => catalogueAxes L (η/240) i.val
          0 < ρ ∧ ρ ≤ 1 ∧ 0 < ζ ∧ ζ ≤ 1 ∧
          ∀ ξ : Fin 9 → ℝ, R ≤ 1 + coordinateL2Norm ξ ∧ 1 + coordinateL2Norm ξ < 2*R →
          ∀ f : Plane → ℂ, AllDim.SmoothCompactAmplitude f → (∀ u ∉ amplitudeWindow, f u = 0) →
          ∀ U : ℝ, 0 ≤ U → (∀ j ≤ n+2, ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ U) →
            packetFormula T M h D R W (R^β) ρ (packetConstant U derivativeBound) (C*U*R^(-m))
              center frame
              (fun j => ψ R hR j ξ) (fun i => (ax i).1) (fun i => (ax i).2) f ξ := by
  obtain ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,N,hN,h,T,A,hh,hA,ht,hg,D,hD,hr⟩ :=
    retained_low_cutoffs CX ε W (zero_le_one.trans hW) hCX hε
  choose ψ hψ using fun (R : ℝ) (hR : 2 ≤ R) => (hr R hR).2.2
  refine ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,N,hN,h,T,A,hh,hA,ht,hg,D,hD,ψ,?_,?_⟩
  · intro R hR ρ ζ L center frame ax
    refine ⟨(hr R hR).1,(hr R hR).2.1,(hψ R hR).1,?_⟩
    intro ξ hξ
    obtain ⟨hs,ha⟩ := (hψ R hR).2 ξ hξ
    exact ⟨hs,fun j hj => (ha j hj).1⟩
  obtain ⟨R₀,hreg⟩ := eventually_atTop.mp ((small_scales hCX he h₁ h₂).and
    (eventually_ge_atTop ((4*(1+2*D))^3)))
  refine ⟨R₀,?_⟩
  intro β hβ hβ' m
  obtain ⟨n,C,hn,hc,hseries⟩ := packet_series_uniform (by linarith : 1 ≤ CX) hβ
    (by positivity : 0 < (c₁*eps)⁻¹) M m N hN
  refine ⟨n,C,hn,hc,?_⟩
  intro R hR₀
  obtain ⟨hs,hrD⟩ := hreg R hR₀
  intro hR ρ ζ L center frame ax
  obtain ⟨hp,hp',hz,hz',hmesh⟩ := hs
  refine ⟨hp,hp',hz,hz',?_⟩
  intro ξ hann f hf hu U hU hbound
  obtain ⟨hcut,hact⟩ := (hψ R hR).2 ξ (by linarith [hann.2])
  refine hseries f hf hu U hU hbound hh hR hW hp hp' hmesh center frame _ _ _ ξ hann ?_
    ⟨hcut,fun j hj => (hact j hj).1⟩ ?_
  · intro j
    exact ((hr R hR).1.1 j.val j.property).2.2.2.2.2.1
  · intro j hj hl
    obtain ⟨ha,hb⟩ := (hact j hj).2 β hβ' hann.1 hl
    exact ⟨⟨ha,(hb hrD).1⟩,(hb hrD).2⟩

#print axioms packet_families_uniform
end PaperI.PlanarPacket.Retained
