import CurveAnchor
import QuarticReceive

/-! II875–878 and II5150–5163. Fixed RQ anchor estimates suffice for
every selected original event. The factor from the right frame change is
independent of the three physical sides and of the number of labels. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel MeasureTheory
namespace PaperII.Quartic

variable {κ ι ρ : Type} {r N : ℕ} {K M W D Q : ℝ} {s t : ℕ}
    {F : ∀ b : Five 4, Family b K M r N W}

def FixedTails (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (Q : ℝ) (s : ℕ) : Prop :=
  ∀ j n, 0 < n → coefficientMeasure 4 (Fixed A (ℓ (q j)) (g j) (some n)) ≤
    ENNReal.ofReal (Q^s * ((2:ℝ)^n)^(-(36:ℝ)))

theorem fixed_tails (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    {c : κ → PhysicalSpace} {B A' : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {sel : CoefficientSpace 4 → κ → Prop} {U : Set (CoefficientSpace 4)}
    {R : CoefficientSpace 4 → ι → κ → Prop} {lev : ι → Option ℕ}
    (hf : ∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (A' j))
    (hQ : 2 ≤ Q) (ht : s + 3*chi 4 ≤ t)
    (hvol : FixedTails A q ℓ g Q s)
    (hz : ∀ J ∈ U, ∀ j, sel J j → ∀ i, R J i j → J ∈ phases A q ℓ g j (lev i)) :
    Tails c B sel U R lev Q t := by
  intro j n hn
  let E := {J | J ∈ U ∧ sel J j ∧ ∃ i, R J i j ∧ lev i = some n}
  have he : E ⊆ phases A q ℓ g j (some n) := by
    rintro J ⟨hJ,hsel,i,hi,hi'⟩
    rw [← hi']
    exact hz J hJ j hsel i hi
  refine (CurveSection.anchor_volume A q ℓ g j (hf j) (some n) he).trans ?_
  refine (mul_le_mul_of_nonneg_left (hvol j n hn) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ (Q^s)]
  apply ENNReal.ofReal_le_ofReal
  have hQ1 : 1 ≤ Q := by linarith
  have h8 : (8:ℝ) ≤ Q^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hQ 3)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ hQ1 ht)) (by positivity)
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity)

#print axioms fixed_tails
end PaperII.Quartic
