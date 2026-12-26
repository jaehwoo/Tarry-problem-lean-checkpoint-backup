import PacketSeries

/-! S694–720. The cutoffs and half-open cells are chosen before the
amplitude, decay order, exponent and fine subdivision. The error bound
holds simultaneously for all frequencies on each sufficiently large shell. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.PlanarPacket.Retained
open Filter

theorem small_scales {CX eps c₁ c₂ : ℝ} (hx : 2 ≤ CX) (he : 0 < eps)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∀ᶠ R : ℝ in atTop,
      let ρ := c₁*(eps/(Real.log (CX*R))^2)
      0 < ρ ∧ ρ ≤ 1 ∧ 0 < c₂*ρ ∧ c₂*ρ ≤ 1 ∧
        ρ⁻¹ ≤ (c₁*eps)⁻¹ * Real.log (CX*R)^2 := by
  let V := c₁*eps + c₂*(c₁*eps) + 1
  filter_upwards [eventually_ge_atTop (Real.exp V)] with R hR
  have hR₀ := (Real.exp_pos V).trans_le hR
  have h : V ≤ Real.log (CX*R) := by
    rw [← Real.log_exp V]
    exact Real.log_le_log (Real.exp_pos _) (hR.trans
      (le_mul_of_one_le_left hR₀.le (by linarith)))
  have hpos : 0 < c₁*eps := by positivity
  have hpos' : 0 < c₂*(c₁*eps) := by positivity
  unfold V at h
  have hl : 1 ≤ Real.log (CX*R) := by linarith
  have hl' : Real.log (CX*R) ≤ Real.log (CX*R)^2 := by nlinarith
  have hp : 0 < Real.log (CX*R) := by linarith
  dsimp only
  rw [← mul_div_assoc,← mul_div_assoc]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith),
    by positivity,(div_le_one (by positivity)).mpr (by linarith),?_⟩
  rw [inv_div,div_eq_mul_inv,mul_comm]

theorem packet_families (CX ε W : ℝ) (hW : 1 ≤ W) (hCX : 2 ≤ CX) (hε : 0 < ε) :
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
        ∀ β : ℝ, 0 < β → β ≤ 2/3 → ∀ f : Plane → ℂ, AllDim.SmoothCompactAmplitude f →
          (∀ u ∉ amplitudeWindow, f u = 0) →
          ∀ m : ℝ, ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
          ∀ᶠ R : ℝ in atTop, ∀ hR : 2 ≤ R,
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
            packetFormula T M h D R W (R^β) ρ H (C * R^(-m)) center frame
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
  intro β hβ hβ' f hf hu m
  obtain ⟨C,H,hc,hH,hseries⟩ := packet_series f hf hu (by linarith : 1 ≤ CX) hβ
    (by positivity : 0 < (c₁*eps)⁻¹) M m N hN
  refine ⟨C,H,hc,hH,?_⟩
  filter_upwards [small_scales hCX he h₁ h₂,
    eventually_ge_atTop ((4*(1+2*D))^3)] with R hs hrD
  intro hR ρ ζ L center frame ax
  obtain ⟨hp,hp',hz,hz',hmesh⟩ := hs
  refine ⟨hp,hp',hz,hz',?_⟩
  intro ξ hann
  obtain ⟨hcut,hact⟩ := (hψ R hR).2 ξ (by linarith [hann.2])
  refine hseries hh hR hW hp hp' hmesh center frame _ _ _ ξ hann ?_
    ⟨hcut,fun j hj => (hact j hj).1⟩ ?_
  · intro j
    exact ((hr R hR).1.1 j.val j.property).2.2.2.2.2.1
  · intro j hj hl
    obtain ⟨ha,hb⟩ := (hact j hj).2 β hβ' hann.1 hl
    exact ⟨⟨ha,(hb hrD).1⟩,(hb hrD).2⟩

#print axioms small_scales
#print axioms packet_families
end PaperI.PlanarPacket.Retained
