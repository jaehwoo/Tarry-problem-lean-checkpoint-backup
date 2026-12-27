import RQFAssignment
import VAllocatedTail

/-! II1163–1169. Exact decomposition of the original RQ event on a
specified dyadic level and a direct estimate at short lengths. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.VChart (rqPart)
open RegularIntervalPreparation PaperI.FollowLabel
open scoped Classical
namespace PaperII.RFChart
variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 5} {r m a b v : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

def chartPart (A : Universal F (P^a)) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 5)) (sub : CoefficientSpace 5 → κ → Prop)
    (j : κ) (e : ℕ) (w : RegularClockComponent) : Set (CoefficientSpace 5) :=
  rqPart A q ℓ g S (fun Y i => sub Y i ∧ ∃ z : Five 5, z.1 = w ∧
    input (FollowLabel.diagonalState (ℓ (q i)) Y) (g i) ∈ A.E (.inr z)) j e

theorem short_event (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 5)) (sub : CoefficientSpace 5 → κ → Prop) (j : κ) (e d : ℕ)
    (hP : 2 ≤ P) (hh : (2:ℝ)^e ≤ P^d) :
    coefficientMeasure 5 (rqPart A q ℓ g S sub j e) ≤
      ENNReal.ofReal (P^((a+1)*dimension 5 + d*73) * ((2:ℝ)^e)^(-(73:ℝ))) := by
  have hsub : rqPart A q ℓ g S sub j e ⊆ Fixed A (ℓ (q j)) (g j) (some e) := by
    rintro _ ⟨Y,hY,rfl⟩
    have hm := hY.2.2
    rw [FollowLabel.phase_eq] at hm
    exact hm
  refine (MeasureTheory.measure_mono hsub).trans
    ((fixed A _ _ _).2.2.trans ((SharpUnion.bounded hP A (g j) _).trans ?_))
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity),show (73:ℝ) = ((73:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),pow_add,pow_mul P d]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)

#print axioms short_event
end PaperII.RFChart
