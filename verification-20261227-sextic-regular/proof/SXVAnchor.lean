import SXYSRoster
import SXVMajorant
import SXVAnchorTails
import SXVBranch

/-! II1285–1301 and II1407. On the actual prepared catalogue, any selected
subcollection belonging to the regular region in a fixed RQ bin
obeys the sextic incidence estimate. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.SVChart

variable {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 6, Family b K M r N U}

def regularBranch (A : Universal G L) (ℓ : Fin 3 → ℝ) (z : Gp) (Y : CoefficientSpace 6) : Prop :=
  ∃ i : Mode 6, input (FollowLabel.diagonalState ℓ Y) z ∈ A.E i

/-- One bin and chart preparation, with stronger decay on the allocated D chart. -/
def AnchorEstimate (m r a b v : ℕ) (τ β : ℝ) : Prop :=
  ∃ T : Parameters 6, ∃ l E s t : ℕ,
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 6)) (sel : CoefficientSpace 6 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (PaperII.SYChart.Swap.jointAgenda 6) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 6
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ (sub : CoefficientSpace 6 → ↥J → Prop) (j : ↥J),
          ∀ e : ℕ, coefficientMeasure 6 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^s * ((2:ℝ)^e)^(-(148:ℝ)))) ∧
        (∀ (sub : CoefficientSpace 6 → ↥J → Prop) (j : ↥J),
          (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
          ∀ e : ℕ, coefficientMeasure 6 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^t * ((2:ℝ)^e)^(-(164:ℝ))))

end PaperII.SVChart
