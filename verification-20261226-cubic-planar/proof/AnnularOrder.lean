import ResolvedTail
import PaperILean.CoefficientAnnulusVolume

/-! II703–714. Choose β after the two losses are fixed, then N,
then the large-radius threshold. No uniformity in p is used. -/
open PaperI Filter MeasureTheory
noncomputable section
namespace PaperII.AdaptiveTail

def alpha (p : ℝ) := (p-18)/(3*p)

theorem absorb_log {X s : ℝ} (hx : 2 ≤ X) (hs : 0 < s) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, (Real.log (X*R))^B ≤ R^s := by
  have hX : 0 < X := by linarith
  have hlim : Tendsto (fun R : ℝ => X*R) atTop atTop :=
    tendsto_atTop.2 fun y => by
      filter_upwards [eventually_ge_atTop (y/X)] with R h
      exact (div_le_iff₀' hX).mp h
  have hbig := hlim.eventually
    ((isLittleO_log_rpow_rpow_atTop B hs).bound (inv_pos.mpr (Real.rpow_pos_of_pos hX s)))
  filter_upwards [eventually_ge_atTop 2,hbig] with R hR h
  have hr : 0 < R := by linarith
  have hl : 0 < Real.log (X*R) := zero_lt_one.trans_le (log_lower hx hR)
  change ‖Real.log (X*R) ^ B‖ ≤ (X^s)⁻¹ * ‖(X*R)^s‖ at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hX hr).le _),
    Real.mul_rpow hX.le hr.le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hX _).ne'] at h
  exact h

theorem choose_orders (p A : ℝ) (hp : 18 < p) :
    ∃ (β : ℝ) (N : ℕ), 0 < β ∧ β < 2/3 ∧ β*A < alpha p/4 ∧
      19/p + alpha p/2 < β*N/12 := by
  have ha : 0 < alpha p := div_pos (by linarith) (by linarith)
  let β := min (1/3:ℝ) ((alpha p/8)/(|A|+1))
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((19/p+alpha p/2)*12/β)
  refine ⟨β,N,hb,(min_le_left _ _).trans_lt (by norm_num),?_,?_⟩
  · have h : β*(|A|+1) ≤ alpha p/8 := (le_div_iff₀ (by positivity : 0 < |A|+1)).mp
      (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left ((le_abs_self A).trans (le_add_of_nonneg_right
      (by norm_num : (0:ℝ) ≤ 1))) hb.le).trans_lt (h.trans_lt (by linarith))
  · have h := (div_lt_iff₀' hb).mp hN
    linarith

theorem absorb_both (X p A B : ℝ) (hx : 2 ≤ X) (hp : 18 < p) :
    ∃ (β : ℝ) (N : ℕ), 0 < β ∧ β < 2/3 ∧ β*A < alpha p/4 ∧
    19/p + alpha p/2 < β*N/12 ∧
    ∀ᶠ R : ℝ in atTop,
      (R^β)^A * Real.log (X*R)^B * R^(-alpha p) ≤ R^(-(alpha p/2)) ∧
      R^(19/p) * ((R^β)^((1:ℝ)/12)/Real.log (X*R))^(-(N : ℤ)) ≤ R^(-(alpha p/2)) := by
  obtain ⟨β,N,hb,hb',hA,hN⟩ := choose_orders p A hp
  have ha : 0 < alpha p := div_pos (by linarith) (by linarith)
  let s := β*N/12 - (19/p+alpha p/2)
  have hs : 0 < s := sub_pos.mpr hN
  refine ⟨β,N,hb,hb',hA,hN,?_⟩
  filter_upwards [eventually_ge_atTop 2, absorb_log hx (show 0 < alpha p/4 by positivity) B,
    absorb_log hx hs (N : ℝ)] with R hR h₁ h₂
  have hr : 0 < R := by linarith
  constructor
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg (Real.rpow_nonneg hr.le β) A))
      (Real.rpow_nonneg hr.le _)).trans ?_
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) (by linarith)
  · rw [zpow_neg, zpow_natCast, div_pow, inv_div, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂
      (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hr.le _)).trans ?_
    rw [← Real.rpow_sub hr, ← Real.rpow_add hr]
    exact le_of_eq (congrArg (fun t : ℝ => R^t) (by unfold s; ring))

#print axioms absorb_both
end PaperII.AdaptiveTail

namespace PaperII.AdaptiveTail
theorem annular_remainder (p R K X D : ℝ) (N : ℕ)
    (hp : 0 < p) (hR : 2 ≤ R) (hK : 0 < K) (hx : 2 ≤ X) (hD : 0 < D)
    (E : CoefficientSpace 3 → ℂ)
    (he : ∀ P : CoefficientSpace 3, coefficientEuclideanNorm P ≤ 2*R →
      ‖E P‖ ≤ D * (K ^ ((1:ℝ)/12) / Real.log (X * R)) ^ (-(N : ℤ))) :
    eLpNorm E (ENNReal.ofReal p) ((coefficientMeasure 3).restrict (coefficientAnnulus 3 R)) ≤
      ENNReal.ofReal ((4 ^ (19:ℕ) : ℝ)^(1/p) * D *
        (R^(19/p) * (K ^ ((1:ℝ)/12) / Real.log (X * R)) ^ (-(N : ℤ)))) := by
  have hl := zero_lt_one.trans_le (log_lower hx hR)
  have h := coefficientAnnulus_eLpNorm_le 3 R p
    (D * (K ^ ((1:ℝ)/12) / Real.log (X * R)) ^ (-(N : ℤ)))
    (by linarith) hp (by positivity) E
    ((ae_restrict_mem (μ := coefficientMeasure 3) (measurableSet_coefficientAnnulus 3 R)).mono
      (fun P hP => he P hP.2))
  rw [show dimension 3 = 19 by decide] at h
  push_cast at h
  refine h.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  ring

#print axioms annular_remainder
end PaperII.AdaptiveTail
