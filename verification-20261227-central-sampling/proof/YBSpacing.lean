import YSteps
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

namespace Swap

theorem b_spacing {σ B H N U V D Q ρ δ u d : ℝ}
    (hσ : |σ| = 1) (hH : 1 ≤ H) (hN : 1 ≤ N) (hB : 1 ≤ N*|B|)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hQ : 0 < Q)
    (hu : H*|u| ≤ U) (hv : H*|d| ≤ V) (hρ : U*V ≤ H*ρ)
    (hshort : 8*N*(1+D^2+N*ρ) ≤ δ*Q) :
    ∃ s, 0 < s ∧ s*4 ≤ H/2 ∧ 8*|σ*s| *D^2 ≤ δ*H ∧
      |σ*s| *|u| *|d| ≤ δ*|B| ∧ σ*s*B = σ*GridSign B*(H/Q) := by
  have hp : 0 < |B| := pos_of_mul_pos_right
    (zero_lt_one.trans_le hB) (zero_le_one.trans hN)
  have hH' : 0 < H := by linarith
  have hprod : H*|u| *|d| ≤ ρ := by
    apply le_of_mul_le_mul_left _ hH'
    have hU : 0 ≤ U := (by positivity : 0 ≤ H*|u|).trans hu
    nlinarith only [(mul_le_mul hu hv (by positivity) hU).trans hρ]
  have hr : 0 ≤ ρ := (by positivity : 0 ≤ H*|u| *|d|).trans hprod
  have hN' : 0 ≤ N := by linarith
  let s := H/Q/|B|
  have hs : 0 < s := by unfold s;positivity
  have hl : s*Q ≤ H*N := by
    rw [show s*Q = H/|B| by unfold s;field_simp;ring,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hB hH'.le]
  have hw : |σ*s| = s := by rw [abs_mul,hσ,one_mul,abs_of_pos hs]
  refine ⟨s,hs,?_,?_,?_,?_⟩
  · have ht : 8*N ≤ Q := by
      nlinarith only [hshort,mul_le_mul_of_nonneg_right h1 hQ.le,
        mul_nonneg hN' (sq_nonneg D),mul_nonneg (sq_nonneg N) hr]
    apply le_of_mul_le_mul_right _ (show 0 < N by linarith)
    linarith only [hl,mul_le_mul_of_nonneg_left ht hs.le]
  · rw [hw]
    have ht : 8*N*D^2 ≤ δ*Q := by
      nlinarith only [hshort,hN',mul_nonneg (sq_nonneg N) hr]
    apply le_of_mul_le_mul_right _ hQ
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg D),
      mul_le_mul_of_nonneg_left ht hH'.le]
  · rw [hw]
    have ht : N*ρ*N ≤ δ*Q := by
      nlinarith only [hshort,hN',mul_nonneg (sq_nonneg N) hr,
        mul_nonneg hN' (sq_nonneg D)]
    have hl' : s*Q*|u| *|d| ≤ N*ρ := by
      linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (abs_nonneg u) (abs_nonneg d)),
        mul_le_mul_of_nonneg_left hprod hN']
    apply le_of_mul_le_mul_right _ (show 0 < Q*N by positivity)
    linarith only [mul_le_mul_of_nonneg_right hl' hN',ht,
      mul_le_mul_of_nonneg_left hB (show 0 ≤ δ*Q by positivity)]
  · have he : GridSign B * |B| = B := by
      unfold GridSign
      split
      · next h => rw [one_mul,abs_of_nonneg h]
      next h => rw [abs_of_neg (lt_of_not_ge h)];ring
    calc
      _ = σ*s*(GridSign B * |B|) := by rw [he]
      _ = _ := by unfold s;field_simp;ring

#print axioms b_spacing
end Swap
end PaperII.YChart
