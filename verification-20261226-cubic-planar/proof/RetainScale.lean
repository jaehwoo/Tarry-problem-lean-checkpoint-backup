import RetainResolved
import PaperILean.PlanarRetainedScale

/-! S701–708. For the active indices of the very same physical cutoff
family, the low-linear condition implies the cap and hence ownership. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
namespace PaperI.PlanarPacket.Retained

theorem jet_linear (ξ : Fin 9 → ℝ) (x : Plane) (B : BinaryQuad) :
    retainedLinearJet ξ x B = (planarRawBinaryJetCoordinates ξ x B).1 := by
  rw [← planarBinaryJetCoordinates_raw]
  funext i
  rw [retainedLinearJet_actual_derivative]
  change planarAffineJetTensor (lowerRawToOrdinary ξ) x B 1 (fun _ => Pi.single i 1) =
    planarAffineJetTensor (lowerRawToOrdinary ξ) x B 1 ![Pi.single i 1]
  apply congrArg _
  funext j
  fin_cases j
  rfl

theorem frame_eq (a b θ : ℝ) (ha : 0 < a) :
    planarWindowRotation θ * Matrix.diagonal ![a,a/(a/b)] = libraryMatrix a b θ := by
  have hd : a/(a/b) = b := by field_simp
  rw [hd,libraryMatrix]
  apply congrArg (fun D => planarWindowRotation θ * D)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem scale_bound (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ξ : Fin 9 → ℝ) (x : Plane) (B : BinaryQuad)
      (a b θ R β : ℝ), x ∈ physicalWindow → 2 ≤ R → R ≤ 1 + coordinateL2Norm ξ →
      β ≤ 2/3 → 0 < a → a ≤ b → b ≤ 1 → B = libraryMatrix a b θ →
      SourceActiveClauses (lowerRawToOrdinary ξ) x B a b M →
      coordinateL2Norm (planarRawBinaryJetCoordinates ξ x B).1 ≤ L * R^β →
      a ≤ (1+2*A)*R^(-1/3:ℝ) ∧ ((4*(1+2*A))^3 ≤ R → a ≤ 1/4) := by
  obtain ⟨A,hA,hall⟩ := retainedScale_stage 5 L M (by norm_num) hL hM
  refine ⟨A,hA,?_⟩
  intro ξ x B a b θ R β hx hR hann hβ ha hab hb hB hs hl
  have hp := ha.trans_le hab
  have ht := hall ξ x θ R β a (a/b) (physicalWindow_eNorm_bound x hx) hR hann hβ ha
    (le_div_iff₀ hp |>.mpr (mul_le_of_le_one_right ha.le hb)) ((div_le_one hp).mpr hab)
  rw [frame_eq a b θ ha, ← hB,jet_linear] at ht
  have hm := hs.1
  rw [quadraticMatrix_HSNorm] at hm
  have hq := (le_add_of_nonneg_right (planarTensorHSNorm_nonneg _)).trans hm
  have hc := (le_add_of_nonneg_left (planarTensorHSNorm_nonneg _)).trans hm
  exact (ht hl hq hc).2.2.2

#print axioms jet_linear
#print axioms frame_eq
#print axioms scale_bound

theorem retained_low_cutoffs (CX ε W : ℝ) (hW : 0 ≤ W) (hCX : 2 ≤ CX) (hε : 0 < ε) :
    ∃ eps η c₁ c₂ κ Ccount M : ℝ,
      ∃ (hη : 0 < η) (hκ : 0 < κ),
      0 < eps ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < Ccount ∧ 0 < M ∧
      ∃ derivativeBound : ℕ → ℝ, (∀ m, 0 < derivativeBound m) ∧
      ∃ (h : ℝ) (T : Finset Label) (A : ℝ),
        0 < h ∧ 0 < A ∧ PlanarStoppedJetCellProperties M (1/4) ε h T ∧
        Enlarged T M (1/4) h A ∧
        ∃ D : ℝ, 0 < D ∧ ∀ (R : ℝ) (hR : 2 ≤ R),
        let lam := eps/(Real.log (CX*R))^2
        let ρ := c₁*lam
        let ζ := c₂*ρ
        let L := κ/(2*R)
        let center : Catalogue L η ζ → Plane :=
          fun i => catalogueCenter L (η/240) (η/240) ζ i.val
        let frame : Catalogue L η ζ → Frame :=
          fun i => cataloguePositiveFrame L η (div_pos hκ (by linarith)) hη i.val
        SourceCatalogueGeometry κ η R ζ ∧
        ((sourceCatalogueAxisPairs κ η R ζ).card : ℝ) ≤ Ccount*(sourceLogScale CX R)^2 ∧
        ∃ ψ : Catalogue L η ζ → (Fin 9 → ℝ) → Plane → ℝ,
          (∀ j, Measurable (fun p : Plane × (Fin 9 → ℝ) => ψ j p.2 p.1)) ∧
          ∀ ξ : Fin 9 → ℝ, coordinateL2Norm ξ ≤ 2*R →
            SourceCutoffClauses center frame ρ (fun j => ψ j ξ) derivativeBound ∧
            ∀ j ∈ activeCutoffs (fun j => ψ j ξ),
              let axes := catalogueAxes L (η/240) j.val
              SourceActiveClauses (lowerRawToOrdinary ξ) (center j) (frame j).val
                axes.1 axes.2 M ∧
                (∀ β : ℝ, β ≤ 2/3 → R ≤ 1 + coordinateL2Norm ξ →
                  coordinateL2Norm (planarRawBinaryJetCoordinates ξ (center j) (frame j).val).1 ≤
                    W * R^β →
                  axes.1 ≤ (1+2*D)*R^(-1/3:ℝ) ∧
                  ((4*(1+2*D))^3 ≤ R → axes.1 ≤ 1/4 ∧
                    Owned T M h axes.2 (planarRawBinaryJetCoordinates ξ (center j) (frame j).val))) := by
  obtain ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,N,hN,h,T,A,hh,hA,ht,hg,hr⟩ :=
    retained_cutoffs CX ε hCX hε
  obtain ⟨D,hD,hs⟩ := scale_bound W M hW hM.le
  refine ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,N,hN,h,T,A,hh,hA,ht,hg,D,hD,?_⟩
  intro R hR
  obtain ⟨hgeo,hcount,ψ,hm,hphase⟩ := hr R hR
  refine ⟨hgeo,hcount,ψ,hm,?_⟩
  intro ξ hξ
  obtain ⟨hψ,hact⟩ := hphase ξ hξ
  refine ⟨hψ,?_⟩
  intro j hj
  obtain ⟨hc,ho⟩ := hact j hj
  refine ⟨hc,?_⟩
  intro β hβ hann hl
  obtain ⟨ha,hab,hb,hB,_,_,_,_,hx⟩ := hgeo.1 j.val j.property
  have hpos := (div_pos hκ (show 0 < 2*R by linarith)).trans_le ha
  obtain ⟨hbnd,hcap⟩ := hs ξ _ _ _ _ _ R β hx hR hann hβ hpos hab hb hB hc hl
  exact ⟨hbnd,fun hr => ⟨hcap hr,ho (hcap hr)⟩⟩

#print axioms retained_low_cutoffs
end PaperI.PlanarPacket.Retained
