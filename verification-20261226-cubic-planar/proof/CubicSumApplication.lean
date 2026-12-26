import CubicSumWindow

/-! Paper II II668–698. Deduction of the norm sum, uniform in β, from
the per-shape moment bound and the actual low-linear frame data. -/
noncomputable section
open PaperI MeasureTheory
namespace PaperII.CubicSum

def moment (p R : ℝ) (G : CoefficientSpace 3 → ℂ) :=
  ∫ P in coefficientAnnulus 3 R, ‖G P‖^p ∂coefficientMeasure 3

/-- The shape moment prefactor H can be any nonnegative quantity, e.g.
A K^u L_R^v. Its contribution to the norm sum is precisely H^(1/p).
The constant is chosen before the coarse mesh, K, R or H. -/
theorem small_linear_of_moments (p : ℝ) (hp : 18 < p)
    (X : Set PhysicalSpace) (hX : Bornology.IsBounded X) (M : ℝ) (hM : 1 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L R β H : ℝ) (hL : 0 < L), 1 ≤ R → β ≤ (2:ℝ)/3 → 0 ≤ H →
      ∀ (G : (Fin 3 → ℝ) → CoefficientSpace 3 → ℂ),
        (∀ d ∈ coarseDyadicShapes L hL, ∀ P ∈ coefficientAnnulus 3 R, G d P ≠ 0 →
          ∃ c B, Active X M (R^β) (d 0) P c B) →
        (∀ d ∈ coarseDyadicShapes L hL,
          IntegrableOn (fun P => ‖G d P‖^p) (coefficientAnnulus 3 R) (coefficientMeasure 3) ∧
          moment p R (G d) ≤ H * W p d) →
        ∑ d ∈ coarseDyadicShapes L hL, moment p R (G d) ^ (1/p) ≤
          B * H^(1/p) * R^(-(p-18)/(3*p)) := by
  have hp' : 0 < p := by linarith
  have hpinv : 0 < 1/p := by positivity
  obtain ⟨C,hC,hrec⟩ := inverse_bound X hX M hM
  have hC' : 0 < 3*C := by linarith
  refine ⟨totalFactor p * (3*C)^((p-18)/p),
    mul_pos (totalFactor_pos p hp) (Real.rpow_pos_of_pos hC' _),?_⟩
  intro L R β H hL hR hβ hH G hact hm
  have hr := zero_lt_one.trans_le hR
  let S := coarseDyadicShapes L hL
  let D := 3*C * R^(-(1:ℝ)/3)
  let s := S.filter (fun d => d 0 ≤ D)
  have hs : s ⊆ S := Finset.filter_subset _ _
  have hd (d) (h : d ∈ S) : 0 < d 0 :=
    (coarseDyadicShapes_admissible L hL d h).2.2 0 |>.1
  have inactive (d) (h : d ∈ S) (hne : d ∉ s) : moment p R (G d) ^ (1/p) = 0 := by
    have ht : moment p R (G d) = 0 := by
      unfold moment
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro P hP
      by_cases hg : G d P = 0
      · rw [hg, norm_zero, Real.zero_rpow hp'.ne']
      obtain ⟨c,B,hb⟩ := hact d h P hP hg
      have hcoef := hrec (R^β) (d 0) R (Real.rpow_nonneg hr.le _) (hd d h) P hP c B hb
      exact (hne (Finset.mem_filter.mpr ⟨h,shortest hR hC (hd d h)
        (Real.rpow_le_rpow_of_exponent_le hR hβ) hcoef⟩)).elim
    rw [ht,Real.zero_rpow hpinv.ne']
  have hsum := shape_sum p hp s hs (show 0 ≤ D by unfold D; positivity)
    (fun _ h => (Finset.mem_filter.mp h).2)
  calc
    _ = ∑ d ∈ s, moment p R (G d) ^ (1/p) := (Finset.sum_subset hs inactive).symm
    _ ≤ ∑ d ∈ s, H^(1/p) * W p d ^ (1/p) := by
      refine Finset.sum_le_sum fun d h => ?_
      have hnn : 0 ≤ moment p R (G d) :=
        integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      have w : 0 ≤ W p d := by
        have hpos (i : Fin 3) := ((coarseDyadicShapes_admissible L hL d (hs h)).2.2 i).1
        unfold W
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hpos 0).le _)
          (Real.rpow_nonneg (hpos 1).le _)) (Real.rpow_nonneg (hpos 2).le _)
      rw [← Real.mul_rpow hH w]
      exact Real.rpow_le_rpow hnn (hm d (hs h)).2 hpinv.le
    _ ≤ H^(1/p) * (totalFactor p * D^((p-18)/p)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hH _)
    _ = _ := by
      unfold D
      rw [decay p (3*C) R hr hC'.le]
      ring

#print axioms small_linear_of_moments
end PaperII.CubicSum
