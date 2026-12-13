import AlgebraicBranch
import Mathlib.Data.Nat.Log

open Set
open scoped BigOperators

namespace RegularIntervalPreparation

/-- Multiply the complex-root estimate for a factored coefficient.
The leading coefficient and every root are unrestricted. -/
theorem factored_coefficient_on_shell {d : ℕ} (c : ℂ) (z : Fin d → ℂ)
    (s t : ℝ) (h : ∀ i, |s-t| ≤ |t-(z i).re|) :
    ‖c * ∏ i, ((s : ℂ)-z i)‖ ≤ (2:ℝ)^d * ‖c * ∏ i, ((t : ℂ)-z i)‖ := by
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  have hprod : (∏ i, ‖(s : ℂ)-z i‖) ≤ ∏ i, (2*‖(t : ℂ)-z i‖) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => complex_factor_on_shell s t (z i) (h i))
  calc
    ‖c‖ * ∏ i, ‖(s : ℂ)-z i‖ ≤ ‖c‖ * ∏ i, (2*‖(t : ℂ)-z i‖) :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = 2^d*(‖c‖*∏ i, ‖(t : ℂ)-z i‖) := by
      rw [Finset.prod_mul_distrib]
      simp [mul_left_comm]

/-- A relation for the magnitude of one nonzero derivative on a prepared shell. -/
def PositiveRelation (n : ℕ) (K a b : ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousOn (fun s => |w s|) (Icc a b) ∧ (∀ s ∈ Icc a b, 0 < |w s|) ∧
  ∃ (p : Fin n → ℝ → ℝ) (A : Fin n → ℝ),
    (∀ s ∈ Icc a b, ∀ i, |p i s| ≤ K*A i ∧ A i ≤ K*|p i s|) ∧
    (∀ s ∈ Icc a b, ∃ i, p i s ≠ 0) ∧
    (∀ s ∈ Icc a b, ∑ i : Fin n, p i s * |w s|^i.val = 0)

/-- Distance from a real shell to the real part of any coefficient root
outside the current cut interval bounds the diameter of the shell. -/
theorem root_separation_on_shell {a b l h x y z : ℝ}
    (hx : x ∈ Icc l (l+h)) (hy : y ∈ Icc l (l+h))
    (hleft : h ≤ l-a) (hright : h ≤ b-(l+h)) (hz : z ≤ a ∨ b ≤ z) :
    |x-y| ≤ |y-z| := by
  have hxy : |x-y| ≤ h := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  rcases hz with hz | hz
  · exact hxy.trans ((show h ≤ y-z by linarith [hy.1]).trans (le_abs_self _))
  · exact hxy.trans ((show h ≤ -(y-z) by linarith [hy.2]).trans (neg_le_abs _))

/-- Construct the coefficient-comparison input in the intrinsic variable
from factorizations in the ordinary graph variable. The clock inverse may
be arbitrary, provided it takes values in the same root-separated shell. -/
theorem relation_of_factored_spatial_coefficients (n D : ℕ) {a b l h u v : ℝ}
    (w sOf : ℝ → ℝ) (p : Fin n → ℝ → ℝ) (count : Fin n → ℕ)
    (roots : (i : Fin n) → Fin (count i) → ℂ) (lead : Fin n → ℂ)
    (hab : a ≤ b) (hcount : ∀ i, count i ≤ D)
    (hshell : ∀ t ∈ Icc a b, sOf t ∈ Icc l (l+h))
    (hleft : h ≤ l-u) (hright : h ≤ v-(l+h))
    (hout : ∀ i j, (roots i j).re ≤ u ∨ v ≤ (roots i j).re)
    (heq : ∀ i t, t ∈ Icc a b → |p i (sOf t)| =
      ‖lead i * ∏ j, ((sOf t : ℂ)-roots i j)‖)
    (hc : ContinuousOn (fun t => |w t|) (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < |w t|)
    (hnz : ∀ t ∈ Icc a b, ∃ i, p i (sOf t) ≠ 0)
    (hroot : ∀ t ∈ Icc a b, ∑ i : Fin n, p i (sOf t) * |w t|^i.val = 0) :
    PositiveRelation n ((2:ℝ)^D) a b w := by
  have compare (i : Fin n) (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      |p i (sOf x)| ≤ 2^D * |p i (sOf y)| := by
    calc
      |p i (sOf x)| ≤ 2^(count i) * |p i (sOf y)| := by
        rw [heq i x hx, heq i y hy]
        exact factored_coefficient_on_shell _ _ _ _ (fun j => root_separation_on_shell
          (hshell x hx) (hshell y hy) hleft hright (hout i j))
      _ ≤ 2^D * |p i (sOf y)| := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (hcount i)) (abs_nonneg _)
  exact ⟨hc,hpos,(fun i t => p i (sOf t)),(fun i => |p i (sOf a)|),
    (fun t ht i => ⟨compare i t a ht (left_mem_Icc.mpr hab),
      compare i a t (left_mem_Icc.mpr hab) ht⟩),hnz,hroot⟩

/-- From polynomial relations for the actual derivatives to the relative
estimate on the entire interval, including its two endpoints. -/
theorem derivative_tower_on_polynomial_shell (v : ℕ → ℝ → ℝ) (R n : ℕ) {a b K B : ℝ}
    (hab : a < b) (hK : 1 ≤ K) (hB : ∀ x ∈ Icc a b, |v 0 x| ≤ B)
    (hc : ∀ r < R, ContinuousOn (v r) (Icc a b))
    (hd : ∀ r < R, ∀ x ∈ Ioo a b, HasDerivAt (v r) (v (r+1) x) x)
    (hrel : ∀ r < R, (∀ x ∈ Icc a b, v (r+1) x = 0) ∨ PositiveRelation n K a b (v (r+1))) :
    ∀ r ≤ R, ∀ x ∈ Icc a b, |v r x| ≤
      (2*(((K*(max (n:ℝ) 1*K))^2+1)^(n*n))/(b-a))^r * B := by
  apply derivative_tower v R hab (by positivity) hB hc hd
  intro r hr x hx y hy
  have hy' : y ∈ Icc a b := ⟨hy.1.le,hy.2.le⟩
  rcases hrel r hr with hz | ⟨hc',hp,p,A,hcoef,hnz,hroot⟩
  · rw [hz x hx,hz y hy',abs_zero,mul_zero]
  · simpa [mul_comm] using positive_polynomial_branch n p A (fun s => |v (r+1) s|)
      hK hc' hp hcoef hnz hroot hy' hx

/-- Stop on actual intrinsic remainder length. The first stopping index has
a logarithmic physical bound even without a lower bound on clock speed. -/
theorem first_unit_tail (T : ℝ) (tail : ℕ → ℝ)
    (h : ∀ n, tail n ≤ T/(2:ℝ)^n) :
    ∃ n ≤ (⌈T⌉₊).log2 + 1, tail n ≤ 1 ∧ ∀ m < n, 1 < tail m := by
  classical
  let N := (⌈T⌉₊).log2 + 1
  have hpow : (⌈T⌉₊ : ℝ) < (2:ℝ)^N := by
    exact_mod_cast (Nat.lt_log2_self (n := ⌈T⌉₊))
  have hN : tail N ≤ 1 := (h N).trans ((div_le_one (by positivity)).mpr
    ((Nat.le_ceil T).trans hpow.le))
  have hex : ∃ n, tail n ≤ 1 := ⟨N,hN⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hN, Nat.find_spec hex,
    fun m hm => lt_of_not_ge (Nat.find_min hex hm)⟩

end RegularIntervalPreparation
