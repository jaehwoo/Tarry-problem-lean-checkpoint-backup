import HEMinor
import SXVStability

/-! I1688–1700 and II1459–1461. Use the scaled version of the same
complete matrix. Negative weights are retained as integer powers. -/
noncomputable section
namespace PaperII.Finite78
open PaperI
open PaperII.SVChart (diagonalState diagonalState_sourceShift diagonalState_sourceLinear
  finite_weight_product det_scale_of_entry_equality)

theorem diagonal_det (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (g : ℕ → Fin 6 → ℝ) (s : Fin 3 → ℝ) (hs : ∀ a, s a ≠ 0) :
    (sampleMatrix k i (fun t => diagonalState s (g t))).det =
    (∏ a : Fin 3, s a ^ ((chi k : ℤ) - (sums k i a : ℤ))) * (sampleMatrix k i g).det := by
  refine det_scale_of_entry_equality _ _
    (fun r => (SamplingScaling.rowWeight s (literalRows k i r).2)⁻¹)
    (fun j => SamplingScaling.rowWeight s (inputIndex k j)) _ ?_ ?_
  · funext r j
    change SamplingScaling.entry k _ _ _ _ = _
    rw [diagonalState_sourceShift,diagonalState_sourceLinear s hs,SamplingScaling.entry_conjugate s hs]
    change _ * _ * sampleMatrix k i g r j = _
    ring
  · rw [Finset.prod_inv_distrib,finite_weight_product,finite_weight_product]
    have hin (a : Fin 3) : (∑ j, ((inputIndex k j).val a).val) = chi k :=
      congrFun (inputExponentSums k hk) a
    have hout (a : Fin 3) : (∑ r, (((literalRows k i r).2).val a).val) = sums k i a :=
      congrFun (rowExponentSums k i hk hi) a
    simp only [hin,hout]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    simpa only [div_eq_mul_inv,mul_comm] using
      (zpow_natCast_sub_natCast₀ (hs a) (chi k) (sums k i a)).symm

def axes (v : ScaleRow) : Fin 3 → ℝ := ![v.ax,v.ay,v.az]
def scaled (v : ScaleRow) (H : ℝ) (g : ℕ → Fin 6 → ℝ) (t : ℕ) :=
  diagonalState (fun a => H ^ axes v a) (g t)

theorem axes_factor (k i : ℕ) (v : ScaleRow) {H : ℝ} (hH : 0 < H) :
    (∏ a : Fin 3, (H ^ axes v a) ^ ((chi k : ℤ) - (sums k i a : ℤ))) =
      H ^ (exponent k (samples i) (sums k i) v + ((samples i : ℝ)-1)*v.n) := by
  simp only [Fin.prod_univ_three,← Real.rpow_intCast,← Real.rpow_mul hH.le,
    ← Real.rpow_add hH,Int.cast_sub,Int.cast_natCast]
  congr 1
  simp [axes,exponent]
  ring

def freeNet (m : ℕ) (v : ScaleRow) (H : ℝ) := (H ^ v.n) ^ (m-1)

theorem net_identity (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (g : ℕ → Fin 6 → ℝ) (x y z : ℝ) {H : ℝ} (hH : 0 < H) :
    freeNet (samples i) (costs i x y z) H /
      |(sampleMatrix k i (scaled (costs i x y z) H g)).det| =
    H ^ (-actualExponent k i x y z) / |(sampleMatrix k i g).det| := by
  have sm : 1 ≤ samples i := by
    obtain ⟨h₁,h₂⟩ := hi
    interval_cases i <;> decide
  unfold scaled freeNet
  rw [diagonal_det k i hk hi g _ (fun _ => (Real.rpow_pos_of_pos hH _).ne'),
    axes_factor k i _ hH,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hH _),← div_div,
    ← Real.rpow_mul_natCast hH.le,Nat.cast_sub sm,Nat.cast_one,← Real.rpow_sub hH,
    actual_eq k i hk hi]
  unfold price
  congr 2
  ring

theorem net_bound (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    {d x y z H P C : ℝ} (hd : 0 ≤ d) (h : enlarged i d x y z)
    (hH : 1 ≤ H) (hP : 0 < P) (hC : d * Real.log H ≤ C * Real.log P)
    (g : ℕ → Fin 6 → ℝ) (hg : (sampleMatrix k i g).det ≠ 0) :
    (sampleMatrix k i (scaled (costs i x y z) H g)).det ≠ 0 ∧
    freeNet (samples i) (costs i x y z) H /
      |(sampleMatrix k i (scaled (costs i x y z) H g)).det| ≤
      P ^ (4096*C) * H ^ (-(sharpFloor k : ℝ)) / |(sampleMatrix k i g).det| := by
  have hh := zero_lt_one.trans_le hH
  constructor
  · unfold scaled
    rw [diagonal_det k i hk hi g _ (fun _ => (Real.rpow_pos_of_pos hh _).ne'),axes_factor k i _ hh]
    exact mul_ne_zero (Real.rpow_pos_of_pos hh _).ne' hg
  · rw [net_identity k i hk hi g x y z hh,actual_eq k i hk hi]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (price_with_slack hk hi.1 hi.2 hd h hH hP hC).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH
      (neg_le_neg (Nat.cast_le.mpr (minimum_case hk hi.1 hi.2).1))) (by positivity)

#print axioms diagonal_det
#print axioms axes_factor
#print axioms net_identity
#print axioms net_bound
end PaperII.Finite78
end

