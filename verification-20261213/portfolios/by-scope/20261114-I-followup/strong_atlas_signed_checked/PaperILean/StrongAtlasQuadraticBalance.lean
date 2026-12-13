import PaperILean.StrongAtlasQuadraticEntries
import PaperILean.StrongAtlasLiteralCounts
import PaperILean.CharacterCombinatorics

noncomputable section

namespace PaperI.StrongAtlas

open Matrix
open StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces
open IteratedNormalFiltrationBasis (FullIndex)
open FiniteSlopes.Quadratic (entry entryFactor connectedPowers mem_connectedPowers)

def tD (D : ℕ) : ℕ :=
  chi D - (3*(D-2)^2+2+∑ r ∈ Finset.Icc 3 (D/2), r*(D-2*r+1)^2)

theorem full_coordinate_exponent_sum (D : ℕ) (i : Fin 3) :
    (∑ c : FullIndex D, c.val i) = chi D := by
  rw [← (fullIndexNaturalEquiv D).symm.sum_comp (fun c : FullIndex D => c.val i)]
  simpa only [chi] using sum_coordinateExponent 2 D i

private theorem ordinary_base_entry {row col : ℕ × ℕ × ℕ}
    (h : row.2.1+row.1 ≠ col.2.1+col.1) : entry row col 0 1 0 = 0 := by
  unfold entry
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hn,hy,hz⟩ := mem_connectedPowers.mp hp
  by_cases hA : p.1=0
  · by_cases hC : p.2.2=0
    · exact (h (by omega)).elim
    · simp [zero_pow hC]
  · simp [zero_pow hA]

private theorem weighted_base_entry {row col : ℕ × ℕ × ℕ}
    (h : row.2.2 ≠ col.2.2) : entry row col 1 0 0 = 0 := by
  unfold entry
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hn,hy,hz⟩ := mem_connectedPowers.mp hp
  by_cases hB : p.2.1=0
  · by_cases hC : p.2.2=0
    · exact (h (by omega)).elim
    · simp [zero_pow hC]
  · simp [zero_pow hB]

private theorem atlasDet_base_term (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (e : SelectedRow w D ≃ FullIndex D) :
    ∃ σ : Equiv.Perm (SelectedRow w D), ∀ r, (σ r).val.1 ≤ (e r).val 0 := by
  classical
  let A := substitutedRestrictionMatrix D w
    (quadraticCoordinates (if w then 1 else 0) (if w then 0 else 1) 0)
  have hA : atlasDet e A ≠ 0 := quadraticRestriction_base_det_ne_zero D hD w e
  by_contra! h
  apply hA
  rw [atlasDet,Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ hσ
  obtain ⟨r,hr⟩ := h σ
  have hz : A (σ r) (e r) = 0 := by
    dsimp only [A]
    rw [substitutedRestrictionMatrix_entry,Nat.descFactorial_eq_zero_iff_lt.mpr hr,
      Nat.cast_zero,zero_mul]
  change (_ : ℝ) * (∏ j, A (σ j) (e j)) = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ r) hz,mul_zero]

theorem normal_exponent_balance (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (e : SelectedRow w D ≃ FullIndex D) :
    (∑ c : FullIndex D, c.val 0) = (∑ r : SelectedRow w D, r.val.1) + tD D := by
  obtain ⟨σ,h⟩ := atlasDet_base_term D hD w e
  have hle : (∑ r : SelectedRow w D, r.val.1) ≤ (∑ c : FullIndex D, c.val 0) := by
    rw [← Equiv.sum_comp σ (fun r : SelectedRow w D => r.val.1),
      ← e.sum_comp (fun c : FullIndex D => c.val 0)]
    exact Finset.sum_le_sum (fun r _ => h r)
  rw [full_coordinate_exponent_sum,strong_atlas_selected_normal_sum w D hD] at hle ⊢
  unfold tD
  omega

theorem ordinary_tangential_balance (D : ℕ) (hD : 6 ≤ D)
    (e : SelectedRow false D ≃ FullIndex D) :
    (∑ r : SelectedRow false D, r.val.2.1) = (∑ c : FullIndex D, c.val 1)+tD D := by
  let rowGrade := fun r : SelectedRow false D => r.val.2.1+r.val.1
  let colGrade := fun c : FullIndex D => c.val 1+c.val 0
  have h := total_grade_eq_of_nonsingular_model e
    (substitutedRestrictionMatrix D false (quadraticCoordinates 0 1 0))
    rowGrade colGrade (quadraticRestriction_base_det_ne_zero D hD false e) (by
      intro r c hc
      rw [quadraticRestriction_literal_entry]
      exact ordinary_base_entry hc)
  change (∑ r : SelectedRow false D, (r.val.2.1+r.val.1)) =
    (∑ c : FullIndex D, (c.val 1+c.val 0)) at h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,normal_exponent_balance D hD false e] at h
  omega

theorem weighted_tangential_balance (D : ℕ) (hD : 6 ≤ D)
    (e : SelectedRow true D ≃ FullIndex D) :
    (∑ r : SelectedRow true D, r.val.2.2) = (∑ c : FullIndex D, c.val 2) := by
  exact total_grade_eq_of_nonsingular_model e
    (substitutedRestrictionMatrix D true (quadraticCoordinates 1 0 0))
    (fun r => r.val.2.2) (fun c => c.val 2) (quadraticRestriction_base_det_ne_zero D hD true e) (by
      intro r c hc
      rw [quadraticRestriction_literal_entry]
      exact weighted_base_entry hc)

end PaperI.StrongAtlas
