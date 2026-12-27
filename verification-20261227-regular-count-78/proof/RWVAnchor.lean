import RWVLevels
import RWVNetApplication
import DNetAnchor
import RWYSRoster
import RWVBranch

/-! II1425–1439, II1560–1562. Use the RQ comparison on the same subcollection.
The representative map contributes at most 8 to each determinant
factor, hence a budget exponent of three times the character. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open scoped Classical
namespace PaperII.WVChart

variable {κ ρ : Type} {r N : ℕ} {K M W D : ℝ} {F : ∀ z : Five 8, Family z K M r N W}

theorem assigned_tails {c : κ → PhysicalSpace} {B H : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {Q : ℝ} {s t : ℕ}
    (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 8)) (sub : CoefficientSpace 8 → κ → Prop)
    (hf : ∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j))
    (hQ : 2 ≤ Q) (ht : s + 3*chi 8 ≤ t)
    (hvol : ∀ j n, 0 < n → coefficientMeasure 8 (rqPart A q ℓ g S sub j n) ≤
      ENNReal.ofReal (Q^s * ((2:ℝ)^n)^(-(382:ℝ)))) :
    Tails c B sub S (assigned A q ℓ g) (fun i => level i.2) Q t := by
  intro j n hn
  refine (DChart.restricted_anchor (hf j) (phasePart A q ℓ g S sub j n)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hvol j n hn) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ (Q^s)]
  apply ENNReal.ofReal_le_ofReal
  have hQ1 : 1 ≤ Q := by linarith
  have h8 : (8:ℝ) ≤ Q^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hQ 3)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ hQ1 ht)) (by positivity)
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity)

#print axioms assigned_tails
end PaperII.WVChart
end

/-! II1425–1439, II1560–1562. On the actual prepared catalogue, any selected
subcollection belonging to the regular region in a fixed RQ bin
obeys the degree-8 incidence estimate. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.WVChart

variable {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 8, Family b K M r N U}

def regularBranch (A : Universal G L) (ℓ : Fin 3 → ℝ) (z : Gp) (Y : CoefficientSpace 8) : Prop :=
  ∃ i : Mode 8, input (FollowLabel.diagonalState ℓ Y) z ∈ A.E i

/-- One bin and chart preparation, retaining the bound on the allocated D chart. -/
def AnchorEstimate (m r a b v : ℕ) (τ β : ℝ) : Prop :=
  ∃ T : Parameters 8, ∃ l E s t : ℕ,
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 8)) (sel : CoefficientSpace 8 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (PaperII.WYChart.Swap.jointAgenda 8) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 8
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ (sub : CoefficientSpace 8 → ↥J → Prop) (j : ↥J),
          ∀ e : ℕ, coefficientMeasure 8 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^s * ((2:ℝ)^e)^(-(382:ℝ)))) ∧
        (∀ (sub : CoefficientSpace 8 → ↥J → Prop) (j : ↥J),
          (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
          ∀ e : ℕ, coefficientMeasure 8 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^t * ((2:ℝ)^e)^(-(382:ℝ))))

end PaperII.WVChart
end
