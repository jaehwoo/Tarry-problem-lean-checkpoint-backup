import WeightedEstimate

/-! II562–565 and II599. Anchor the dyadic mesh at the upper radius.
This keeps the rounded radius at most one even at the top endpoint. -/
noncomputable section
namespace PaperII.Adaptive
open Real Finset

def bins (l u : ℝ) := range (⌊log (u/l) / log 2⌋₊ + 1)
def scale (u : ℝ) (n : ℕ) := u / (2:ℝ)^n

theorem scale_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < scale u n := by
  unfold scale
  positivity

theorem scale_bounds {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    {n : ℕ} (hn : n ∈ bins l u) : l ≤ scale u n ∧ scale u n ≤ u := by
  have hu := hl.trans_le hlu
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hnn := div_nonneg (log_nonneg ((one_le_div hl).mpr hlu)) ht.le
  have he : (n:ℝ) ≤ log (u/l) / log 2 :=
    le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hn))) (Nat.floor_le hnn)
  have hx : (2:ℝ)^n ≤ u/l := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
    exact (le_div_iff₀ ht).mp he
  unfold scale
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,div_le_self hu.le (one_le_pow₀ (by norm_num))⟩
  rw [mul_comm]
  exact (le_div_iff₀ hl).mp hx

theorem bin_cover {l u x : ℝ} (hl : 0 < l) (hx : l ≤ x) (hx' : x ≤ u) :
    ∃ n ∈ bins l u, x ≤ scale u n ∧ scale u n ≤ 2*x := by
  have hp := hl.trans_le hx
  have hu := hp.trans_le hx'
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hnn := div_nonneg (log_nonneg ((one_le_div hp).mpr hx')) ht.le
  let n := ⌊log (u/x) / log 2⌋₊
  have hn : n ∈ bins l u := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (log_le_log (by positivity)
        (div_le_div_of_nonneg_left hu.le hl hx)) ht.le))
  refine ⟨n,hn,(scale_bounds hp hx' (n := n) (mem_range.mpr (Nat.lt_succ_self n))).1,?_⟩
  have hv : u/x < (2:ℝ)^(n+1) := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  rw [pow_succ] at hv
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
  exact ((div_lt_iff₀ hp).mp hv).le.trans_eq (by ring)

theorem bins_card {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    ((bins l u).card : ℝ) ≤ log (u/l) / log 2 + 1 := by
  rw [bins, card_range, Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le
    (div_nonneg (log_nonneg ((one_le_div hl).mpr hlu)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))) le_rfl

/-- With η = K^(-1/3) the count is independent of λ, b and the shape. -/
theorem bins_log_bound {w M K : ℝ} (hw : 0 < w) (hm : 0 ≤ M) (hk : 1 ≤ K) :
    ((bins (w/(1+M)) (w/(K^(-(1:ℝ)/3)))).card : ℝ) ≤
    (log (1+M) + log K / 3) / log 2 + 1 := by
  have hp := zero_lt_one.trans_le hk
  have hη : K ^ (-(1:ℝ)/3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have hl : 0 < w/(1+M) := by positivity
  have hu := div_le_div_of_nonneg_left hw.le (by positivity : 0 < K ^ (-(1:ℝ)/3))
    (hη.trans (le_add_of_nonneg_right hm))
  refine (bins_card hl hu).trans_eq ?_
  rw [log_div (by positivity) (by positivity),log_div hw.ne' (by positivity),
    log_div hw.ne' (by positivity),log_rpow hp]
  ring

#print axioms scale_bounds
#print axioms bin_cover
#print axioms bins_log_bound
