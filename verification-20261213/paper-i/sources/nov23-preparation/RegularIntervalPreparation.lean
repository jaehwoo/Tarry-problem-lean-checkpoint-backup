import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! The quantitative interval arguments for Paper I, I1428–1442 and I1486. -/

open Set

namespace RegularIntervalPreparation

/-- An interval covered by finitely many sets of bounded multiplicative width
has bounded multiplicative width, independently of the sets' centers. -/
theorem interval_of_finite_bands {ι : Type*} [Fintype ι]
    (band : ι → Set ℝ) {x y K : ℝ} (hx : 0 < x) (hK : 1 ≤ K)
    (cover : ∀ z ∈ Icc x y, ∃ i, z ∈ band i)
    (width : ∀ i p q, p ∈ band i → q ∈ band i → p ≤ K*q) :
    y ≤ x * (K+1)^(Fintype.card ι) := by
  classical
  by_contra! h
  let n := Fintype.card ι
  let level (i : Fin (n+1)) : ℝ := x * (K+1)^i.val
  have hbase : 1 ≤ K+1 := by linarith
  have hmem (i : Fin (n+1)) : level i ∈ Icc x y := by
    constructor
    · dsimp [level]
      exact le_mul_of_one_le_right hx.le (one_le_pow₀ hbase)
    · exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hbase (Nat.le_of_lt_succ i.isLt)) hx.le).trans h.le
  choose tag htag using fun i : Fin (n+1) => cover (level i) (hmem i)
  have hsep (i j : Fin (n+1)) (hij : i < j) : K * level i < level j := by
    have hpow : 0 < (K+1)^i.val := pow_pos (by linarith) _
    calc
      K * level i < x*(K+1)^(i.val+1) := by
        dsimp [level]
        rw [pow_succ]
        nlinarith [mul_pos hx hpow]
      _ ≤ level j := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hbase (show i.val+1 ≤ j.val from hij)) hx.le
  have hinj : Function.Injective tag := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((not_le.mpr (hsep i j hij))
        (width (tag j) (level j) (level i) (htag j) (heq ▸ htag i)))
    · exact hij
    · exact False.elim ((not_le.mpr (hsep j i hij))
        (width (tag i) (level i) (level j) (htag i) (heq.symm ▸ htag j)))
  have bad := Fintype.card_le_of_injective tag hinj
  simp [n] at bad

/-- A continuous positive scalar in fixed multiplicative bands obeys the
bound at every pair of points of a real interval, in either direction. -/
theorem comparable_on_interval {ι : Type*} [Fintype ι]
    (band : ι → Set ℝ) (f : ℝ → ℝ) (a b K : ℝ) (hK : 1 ≤ K)
    (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ z ∈ Icc a b, 0 < f z)
    (cover : ∀ z ∈ Icc a b, ∃ i, f z ∈ band i)
    (width : ∀ i p q, p ∈ band i → q ∈ band i → p ≤ K*q)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f t ≤ f s * (K+1)^(Fintype.card ι) := by
  apply interval_of_finite_bands band (hpos s hs) hK _ width
  intro z hz
  obtain ⟨w, hw, hwz⟩ := isPreconnected_Icc.intermediate_value hs ht hf hz
  exact hwz ▸ cover w hw

/-- Relative derivative comparability and one mean-value point give
an estimate over the whole closed interval. -/
theorem derivative_bound (f v : ℝ → ℝ) {a b C B : ℝ}
    (hab : a < b) (hC : 0 ≤ C) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (v x) x)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ B)
    (hv : ∀ x ∈ Icc a b, ∀ y ∈ Ioo a b, |v x| ≤ C * |v y|)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |v x| ≤ (2*C/(b-a))*B := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope f v hab hc hd
  have hdiff : |f b - f a| ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (hf _ (right_mem_Icc.mpr hab.le))
      (hf _ (left_mem_Icc.mpr hab.le)))
  have hlen : 0 < b-a := sub_pos.mpr hab
  calc
    |v x| ≤ C * |v y| := hv x hx y hy
    _ = C * (|f b - f a| / (b-a)) := by rw [he, abs_div, abs_of_pos hlen]
    _ ≤ C * ((B+B)/(b-a)) := by gcongr
    _ = (2*C/(b-a))*B := by ring

/-- Iterate the actual mean-value estimate for the fixed list of derivatives. -/
theorem derivative_tower (v : ℕ → ℝ → ℝ) (R : ℕ) {a b C B : ℝ}
    (hab : a < b) (hC : 0 ≤ C) (hv₀ : ∀ x ∈ Icc a b, |v 0 x| ≤ B)
    (hc : ∀ r < R, ContinuousOn (v r) (Icc a b))
    (hd : ∀ r < R, ∀ x ∈ Ioo a b, HasDerivAt (v r) (v (r+1) x) x)
    (hv : ∀ r < R, ∀ x ∈ Icc a b, ∀ y ∈ Ioo a b,
      |v (r+1) x| ≤ C * |v (r+1) y|) :
    ∀ r ≤ R, ∀ x ∈ Icc a b, |v r x| ≤ (2*C/(b-a))^r * B := by
  intro r
  induction r with
  | zero => simpa using fun (_ : 0 ≤ R) => hv₀
  | succ r ih =>
    intro hr x hx
    have hr' : r < R := hr
    have h := derivative_bound (v r) (v (r+1)) hab hC (hc r hr') (hd r hr')
      (ih hr'.le) (hv r hr') hx
    simpa [pow_succ, mul_left_comm, mul_comm, mul_assoc] using h

/-- If a fixed level is within v*epsilon of a planned value and the planned
point has epsilon of room on both sides, the level has a preimage within
epsilon. Orient a decreasing coordinate by negation before applying this. -/
theorem round_original_level (q : ℝ → ℝ) {t ε v L : ℝ} (hε : 0 ≤ ε)
    (hc : ContinuousOn q (Icc (t-ε) (t+ε)))
    (growth : ∀ x ∈ Icc (t-ε) (t+ε), ∀ y ∈ Icc (t-ε) (t+ε),
      x ≤ y → v*(y-x) ≤ q y-q x)
    (hL : |L-q t| ≤ v*ε) :
    ∃ x ∈ Icc (t-ε) (t+ε), q x = L := by
  have hab : t-ε ≤ t+ε := by linarith
  have ht : t ∈ Icc (t-ε) (t+ε) := ⟨by linarith, by linarith⟩
  have h1 := growth (t-ε) (left_mem_Icc.mpr hab) t ht ht.1
  have h2 := growth t ht (t+ε) (right_mem_Icc.mpr hab) ht.2
  obtain ⟨lower,upper⟩ := abs_le.mp hL
  exact intermediate_value_Icc hab hc ⟨by linarith, by linarith⟩

end RegularIntervalPreparation
