import SXVConvergence
import SXVMeasSum

/-! For measurable subcollections the two norm estimates are Lᵖ
estimates of measurable functions. The maximum is summable over the
dyadic radii with one constant for the whole bounded amplitude class. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.SVChart

variable {p U V Z σ : ℝ}

def InLp (D : MainAssemblyDecember.Family 6 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (c : ℝ) : Prop :=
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
      MemLp (positiveSum L θ hL N γ hγ X hX ρ f c e) (ENNReal.ofReal p) μ ∧
      MemLp (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) (ENNReal.ofReal p) μ

theorem Summed.memLp {D : MainAssemblyDecember.Family 6 p U V Z}
    {K : Set PhysicalSpace} {hK : IsCompact K}
    {e : ∀ R hR, Rule D K hK R hR}
    (h : Summed D K hK e σ)
    (z : ∀ R hR, Rule D K hK R hR)
    (hz : ∀ R hR d Y j, z R hR d Y j → e R hR d Y j)
    (hm : ∀ R hR d j, MeasurableSet {Y | z R hR d Y j})
    (f : PhysicalSpace → ℂ) (hf : SmoothCompactAmplitude f) (hK' : tsupport f ⊆ K)
    (c : ℝ) (hc : 1 ≤ c) :
    (∀ R hR, InLp D K hK R hR (z R hR) f c) ∧
    (∑' n : ℕ, annularSize D K hK _ (radius_ge_two n) (z _ (radius_ge_two n)) f c) < ⊤ := by
  obtain ⟨A,hA⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  obtain ⟨M,_,hb⟩ := h A c ((norm_nonneg _).trans (hA 0)) hc
  obtain ⟨hu,hs⟩ := hb f hf hK' hA z hz
  refine ⟨?_,hs⟩
  intro R hR
  exact physical_memLp D K hK R hR (z R hR) f c hf hK' (hm R hR)
    (lt_of_le_of_lt (hu R hR) ENNReal.ofReal_lt_top)

#print axioms Summed.memLp
end PaperII.SVChart
