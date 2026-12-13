import PaperILean.RankEntryPerturbedRoot
import PaperILean.OriginalProfileNormalAxis
import PaperILean.OriginalModelBoxComplexPolynomial
import PaperILean.GaussNullChartSplit

/-! Quantitative root movement for the actual normal polynomial on the
original x-axis. Every estimate uses the complete original coefficient norm. -/

namespace PaperI.RankEntryActualAxis

open Set

def axis (x : ℝ) : PhysicalSpace := ![x,0,0]

private theorem value_bound {k : ℕ} (F : CoefficientSpace k) (n : ℕ) {R x : ℝ}
    (hR : 1 ≤ R) (hx : |x| ≤ R) :
    |originalNormalPhase F n (axis x)| ≤
      (Fintype.card (MonomialIndex k) : ℝ) * ((k : ℝ)+1)^n * R^k * coefficientEuclideanNorm F := by
  have hcast (i : Fin 3) : ‖((axis x i : ℝ) : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    fin_cases i <;> simp [axis, hx, (by linarith : 0 ≤ R)]
  have h := originalComplexNormal_norm_bound F n R hR (fun i => ((axis x i : ℝ) : ℂ)) hcast
  rw [originalComplexNormal_real, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

noncomputable def axisBudget (k n : ℕ) (u : ℝ) : ℝ :=
  max 1 ((Fintype.card (MonomialIndex k) : ℝ) * ((k : ℝ)+1)^(n+2) * (|u|+1)^k)

private theorem budget_pos (k n : ℕ) (u : ℝ) : 0 < axisBudget k n u :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem value_le_budget {k n j : ℕ} (hj : j ≤ n+2) (F : CoefficientSpace k)
    {u x : ℝ} (hx : |x-u| ≤ 1) :
    |originalNormalPhase F j (axis x)| ≤ axisBudget k n u * coefficientEuclideanNorm F := by
  have hu : |x| ≤ |u|+1 := by
    calc
      |x| = |(x-u)+u| := by congr 1 <;> ring
      _ ≤ |x-u|+|u| := abs_add_le _ _
      _ ≤ |u|+1 := by linarith
  refine (value_bound F j (by linarith [abs_nonneg u] : 1 ≤ |u|+1) hu).trans ?_
  apply mul_le_mul_of_nonneg_right ?_ (coefficientEuclideanNorm_nonneg F)
  unfold axisBudget
  have hk : (1 : ℝ) ≤ (k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow := pow_le_pow_right₀ hk hj
  have hraw : (Fintype.card (MonomialIndex k) : ℝ) * ((k : ℝ)+1)^j * (|u|+1)^k ≤
      (Fintype.card (MonomialIndex k) : ℝ) * ((k : ℝ)+1)^(n+2) * (|u|+1)^k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
  exact hraw.trans (le_max_right _ _)

theorem actual_moved_axis_root {k : ℕ} (F G : CoefficientSpace k) (n : ℕ)
    {u r κ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 < κ)
    (hz : originalNormalPhase G n (axis u) = 0)
    (hpivot : κ ≤ |originalNormalPhase G (n+1) (axis u)|)
    (hmove : axisBudget k n u * coefficientEuclideanNorm G * r ≤ κ/4)
    (hδ : axisBudget k n u * coefficientEuclideanNorm (F-G) < κ*r/4) :
    ∃ v ∈ Ioo (u-r) (u+r), originalNormalPhase F n (axis v)=0 ∧
      |v-u| ≤ (2*axisBudget k n u*coefficientEuclideanNorm (F-G))/κ ∧
      κ/2 ≤ |originalNormalPhase F (n+1) (axis v)| ∧
      ∀ w ∈ Icc (u-r) (u+r), originalNormalPhase F n (axis w)=0 → w = v := by
  let p := originalNormalPhase G (n+1) (axis u)
  let sign : ℝ := if 0 ≤ p then 1 else -1
  have hsigned : sign*p = |p| := by
    dsimp [sign]
    split
    · simp_all [abs_of_nonneg]
    · have hneg : p < 0 := lt_of_not_ge (by assumption)
      simp [abs_of_neg hneg]
  have hsign : sign=1 ∨ sign= -1 := by dsimp [sign]; split <;> simp
  have hsignabs : |sign|=1 := by rcases hsign with hs|hs <;> rw [hs] <;> norm_num
  have hu (x : ℝ) (hx : x ∈ Icc (u-r) (u+r)) : |x-u| ≤ r := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have hGvariation (x : ℝ) (hx : x ∈ Icc (u-r) (u+r)) :
      |originalNormalPhase G (n+1) (axis x)-p| ≤ κ/4 := by
    have hg := (convex_Icc (u-r) (u+r)).norm_image_sub_le_of_norm_deriv_le
      (f := fun x => originalNormalPhase G (n+1) (axis x))
      (C := axisBudget k n u * coefficientEuclideanNorm G)
      (fun y _ => (originalNormalPhase_axis_hasDerivAt G (n+1) y 0 0).differentiableAt)
      (by
        intro y hy
        have he : HasDerivAt (fun z => originalNormalPhase G (n+1) (axis z))
            (originalNormalPhase G (n+1+1) (axis y)) y :=
          originalNormalPhase_axis_hasDerivAt G (n+1) y 0 0
        rw [he.deriv, Real.norm_eq_abs]
        exact value_le_budget (show n+1+1 ≤ n+2 by omega) G ((hu y hy).trans hr1))
      (show u ∈ Icc (u-r) (u+r) from ⟨by linarith,by linarith⟩) hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hg
    exact hg.trans ((mul_le_mul_of_nonneg_left (hu x hx) (by
      have : 0 ≤ axisBudget k n u := (budget_pos k n u).le
      exact mul_nonneg this (coefficientEuclideanNorm_nonneg _))).trans hmove)
  have hFvariation (x : ℝ) (hx : x ∈ Icc (u-r) (u+r)) :
      |originalNormalPhase F (n+1) (axis x)-p| ≤ κ/2 := by
    have hb := value_le_budget (show n+1 ≤ n+2 by omega) (F-G) ((hu x hx).trans hr1)
    rw [GaussNull.normalPhase_sub, Pi.sub_apply] at hb
    calc
      _ ≤ |originalNormalPhase F (n+1) (axis x)-originalNormalPhase G (n+1) (axis x)| +
          |originalNormalPhase G (n+1) (axis x)-p| := abs_sub_le _ _ _
      _ ≤ κ/2 := by nlinarith [hGvariation x hx]
  have hFres : |originalNormalPhase F n (axis u)| ≤ axisBudget k n u * coefficientEuclideanNorm (F-G) := by
    have hb := value_le_budget (show n ≤ n+2 by omega) (F-G) (u := u) (x := u) (by simp)
    simpa [GaussNull.normalPhase_sub, hz] using hb
  have haxis (j : ℕ) (x : ℝ) : HasDerivAt (fun t => originalNormalPhase F j (axis t))
      (originalNormalPhase F (j+1) (axis x)) x := originalNormalPhase_axis_hasDerivAt F j x 0 0
  obtain ⟨v,hv,hroot,hshift,huniq⟩ := RankEntryPerturbedRoot.original_signed_root_motion_of_deriv
    (q := fun t => originalNormalPhase F n (axis t)) (sign := sign) hsign hr (by positivity : 0 < κ/2)
    hFres (by linarith [mul_pos hκ hr])
    (fun t _ => (haxis n t).continuousAt.continuousWithinAt)
    (fun t _ => (haxis n t).differentiableAt.differentiableWithinAt) (by
      intro t ht
      rw [(haxis n t).deriv]
      have hvar := hFvariation t ⟨ht.1.le,ht.2.le⟩
      let z := sign * (originalNormalPhase F (n+1) (axis t)-p)
      have hle : -|z| ≤ z := (abs_le.mp (le_rfl : |z| ≤ |z|)).1
      dsimp only [z] at hle
      rw [abs_mul, hsignabs, one_mul, mul_sub, hsigned] at hle
      change κ ≤ |p| at hpivot
      linarith)
  refine ⟨v,hv,hroot,?_,?_,huniq⟩
  · convert hshift using 1
    ring
  · have hvar := hFvariation v ⟨hv.1.le,hv.2.le⟩
    have hab := abs_sub_abs_le_abs_sub p (originalNormalPhase F (n+1) (axis v))
    rw [abs_sub_comm p] at hab
    change κ ≤ |p| at hpivot
    linarith

end PaperI.RankEntryActualAxis
