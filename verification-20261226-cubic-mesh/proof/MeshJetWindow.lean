import CubicSumMass
import WeightedSubincidence
/-! The jet of a retained phase and label in II624–645. In particular,
the smaller linear cutoff is retained at cubic equality. -/
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison
open scoped Classical Matrix Matrix.L2OpNorm
noncomputable section
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

def jetCap : ℝ := (9*2)^3 * 20

theorem jetCap_ge : 1 ≤ jetCap := by norm_num [jetCap]

theorem hit_window (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b R : ℝ) (hK : 1 ≤ K) (C : ℕ → ℝ)
    (hres : Resolution g U a C R L hL (cubicThreshold K) b)
    (above : Bool) (i : g.Key) (P : CoefficientSpace 3)
    (hP : P ∈ coefficientAnnulus 3 R ∩ hit g U a L hL K b above i)
    (hm : ∀ x ∈ X, total P x (minimizingFrame P x L hL) ≤ 20) :
    let j := g.label bump i
    let B := minimizingFrame P j.c L hL
    let f := cubicArray P j.c j.B
    j.c ∈ X ∧ ‖B.val⁻¹ * j.B.val‖ ≤ 2 ∧ ‖j.B.val⁻¹ * B.val‖ ≤ 2 ∧
    Realizes (PaperI.phase P) (frameOf j.c j.B) f ∧ ‖f.1‖ ≤ K ∧ ‖f.2‖ ≤ jetCap ∧
    ((eta K < jetTensorHSNorm P j.c j.B.val 3 ∧ linearJetEuclideanNorm P j.c j.B.val ≤ K) ∨
     (jetTensorHSNorm P j.c j.B.val 3 ≤ eta K ∧ linearJetEuclideanNorm P j.c j.B.val ≤ small K)) := by
  intro j B f
  obtain ⟨hann,hh⟩ := hP
  have hi : i ∈ chosen g L hL K b P := by cases above <;> exact hh.1
  obtain ⟨hiJ,_,hf,hg⟩ := (hres.2.2.2.2 P hann.2).1 i hi
  have hx : j.c ∈ X := (hres.1 i hiJ).1
  have h₂ : ‖B.val⁻¹ * j.B.val‖ ≤ 2 := hf.trans (by norm_num)
  have hj := total_relative P j.c B j.B (by norm_num : (1:ℝ) ≤ 2)
    (relative_of_operator (by norm_num) B j.B (relative_two B j.B h₂)) (hm j.c hx)
  obtain ⟨hl,hq,ht⟩ := cubicArray_norms P j.c j.B
  refine ⟨hx,h₂,hg,cubicArray_realizes P j.c j.B,?_,?_,?_⟩
  · change ‖(cubicArray P j.c j.B).1‖ ≤ K
    rw [hl]
    cases above
    · have hs : small K ≤ K := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1:ℝ)/4 ≤ 1)
      exact le_trans hh.2.2 hs
    · exact hh.2.2
  · change max ‖(cubicArray P j.c j.B).2.1‖ ‖(cubicArray P j.c j.B).2.2‖ ≤ jetCap
    rw [hq,ht]
    rw [total_eq] at hj
    exact (max_le (le_add_of_nonneg_right (jetTensorHSNorm_nonneg ..))
      (le_add_of_nonneg_left (jetTensorHSNorm_nonneg ..))).trans hj
  · cases above
    · exact Or.inr hh.2
    · exact Or.inl hh.2

#print axioms hit_window
#print axioms jetCap_ge
end PaperII.CubicSum
