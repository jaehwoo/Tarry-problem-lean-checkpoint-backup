import IncMoment
import PaperILean.WeightedIncidence

/-! II5150–5170. Grouping on the original finite labels. No measurable
piece selection is required: the coefficient events will be majorized
by measurable hulls of the same outer volume. -/
noncomputable section
open PaperI PaperI.Incidence MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Anchors

variable {κ τ : Type} {p η D Q : ℝ}

def Grouped (J : Finset κ) (s : τ → ℝ) (E : κ → τ → Prop) (D Q η : ℝ) : Prop :=
  ∃ (piece : κ → ℕ) (tag : ℕ → τ),
    (∀ j ∈ J, E j (tag (piece j))) ∧
    (∀ i ∈ J.image piece, ((J.filter (fun j => piece j = i)).card : ℝ) ≤ D * s (tag i)) ∧
    ∑ i ∈ J.image piece, s (tag i) ^ (-η) ≤ Q

theorem assign_weights {J : Finset κ} {s : τ → ℝ} {E : κ → τ → Prop}
    (hD : 0 ≤ D) (hs : ∀ t, 0 < s t) (grp : Grouped J s E D Q η) :
    ∃ c : κ → τ, (∀ j ∈ J, E j (c j)) ∧
      ∑ j ∈ J, s (c j) ^ (-1-η) ≤ D * Q := by
  obtain ⟨f,t,he,hc,hq⟩ := grp
  refine ⟨fun j => t (f j), he, ?_⟩
  rw [← sum_fiberwise_of_maps_to (t := J.image f) (g := f) (fun _ hj => mem_image_of_mem f hj)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hD)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have heq : (∑ j ∈ J.filter (fun j => f j = i), s (t (f j)) ^ (-1-η)) =
      ((J.filter (fun j => f j = i)).card : ℝ) * s (t i) ^ (-1-η) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  rw [heq]
  refine (mul_le_mul_of_nonneg_right (hc i hi) (Real.rpow_nonneg (hs _).le _)).trans_eq ?_
  rw [mul_assoc]
  conv_lhs => rhs; lhs; rw [← Real.rpow_one (s (t i))]
  rw [← Real.rpow_add (hs _),show (1:ℝ)+(-1-η) = -η by ring]

theorem grouped_bound {J : Finset κ} {s : τ → ℝ} {E : κ → τ → Prop}
    (hp : 1 < p) (hD : 0 ≤ D) (hs : ∀ t, 0 < s t)
    (grp : Grouped J s E D Q η) (a : κ → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ c : κ → τ, (∀ j ∈ J, E j (c j)) ∧
      (∑ j ∈ J, a j)^p ≤ (D*Q)^(p-1) *
        ∑ j ∈ J, s (c j)^((1+η)*(p-1)) * a j ^ p := by
  obtain ⟨c,hc,ht⟩ := assign_weights hD hs grp
  refine ⟨c,hc,?_⟩
  have h := weightedSumRpow J a (fun j => s (c j)^(-1-η)) hp (fun j _ => ha j)
    (fun j _ => Real.rpow_pos_of_pos (hs _) _)
  have swap (j : κ) : (s (c j)^(-1-η))^(1-p) = s (c j)^((1+η)*(p-1)) := by
    rw [← Real.rpow_mul (hs _).le,show (-1-η)*(1-p)=(1+η)*(p-1) by ring]
  simp_rw [swap] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (hs _).le _) ht (by linarith))
    (sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hs _).le _) (Real.rpow_nonneg (ha j) _)))

#print axioms assign_weights
#print axioms grouped_bound
end PaperII.Anchors
