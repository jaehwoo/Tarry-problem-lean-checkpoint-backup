import SXVFamily
import SXVShape
import SXVPhysicalSum
import SXVRadius

/-! Paper I 540–554 at degree six. Both sums are on the same radii,
labels and coefficient annuli. Their upper bounds are uniform over
amplitudes on the chosen support. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.SVChart

variable {p U V Z η : ℝ}

def annularSize (D : MainAssemblyDecember.Family 6 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (C : ℝ) : ℝ≥0∞ :=
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      let μ := (coefficientMeasure 6).restrict (coefficientAnnulus 6 R)
      max (eLpNorm (positiveSum L θ hL N γ hγ X hX ρ f C e) (ENNReal.ofReal p) μ)
        (eLpNorm (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) (ENNReal.ofReal p) μ)

theorem annular_shape_bound
    {T : Parameters 6} {m r a b v l E s : ℕ} {τ β : ℝ}
    (D : MainAssemblyDecember.Family 6 p U V Z)
    (hp : 129 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 148) (hnet : 0 ≤ Z)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    {C W B : ℝ} (hB : 0 ≤ B) (e : ∀ R hR, Rule D K hK R hR)
    (he : ∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR))
    (A c : ℝ) (hA : 0 ≤ A) (hc : 1 ≤ c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : PhysicalSpace → ℂ), SmoothCompactAmplitude f →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ A) →
      ∀ R : ℝ, ∀ hR : 2 ≤ R, ∀ z : Rule D K hK R hR,
        (∀ d Y j, z d Y j → e R hR d Y j) →
        annularSize D K hK R hR z f c ≤ ENNReal.ofReal
          (M*R^(D.δ*U/p-(1-D.δ)*(p-(chi 6:ℝ)-3)/(2*(6:ℝ)*p))*(sourceLogScale 2 R)^(V/p)) := by
  obtain ⟨M,hM,hcost⟩ := shape_budget D hp hη hq hnet K hK A B c hA hB hc
  refine ⟨M,hM,?_⟩
  intro f hf hfK hA' R hR z hz
  let L := D.c_len K hK / R
  let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
  let θ := D.θ K hK
  let lam := sourceRegularization 2 2 R
  let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
  let ρ := D.c0 K hK * Real.sqrt lam
  let γ := 1 * θ * ρ
  let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
    (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
  let N := D.N K hK R hR
  let X := D.X K hK
  let hX := D.hX K hK
  let cost := fun d : CoarseShapeIndex L hL =>
    B*(R^D.δ)^U*(sourceLogScale 2 R)^V*(d.val 1)^(-middleLoss 6 ((1+η)*(p-1)))
  have hcost₀ (d) : 0 ≤ cost d := by
    have hR₀ : 0 < R := by linarith
    have hlog := sourceLogScale_pos 2 R le_rfl hR
    have hd := ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 1).1
    unfold cost
    positivity
  have hw := (D.cover K hK f hf hfK R hR).2.1
  obtain ⟨hpos,hosc⟩ := physical_sum L θ hL N γ hγ X hX ρ lam hlam K f R (R^D.δ) c p
    (by linarith) hc hf (fun F hF => hw F hF.2) cost hcost₀ z
    (fun d Y j hj => (he R hR d).2.1 Y j (hz d Y j hj))
    (fun d => (he R hR d).2.2 (z d) (fun Y _ => hz d Y))
  exact (max_le hpos hosc).trans (ENNReal.ofReal_le_ofReal (hcost f hf hfK hA' R hR))

#print axioms annularSize
#print axioms annular_shape_bound
end PaperII.SVChart
