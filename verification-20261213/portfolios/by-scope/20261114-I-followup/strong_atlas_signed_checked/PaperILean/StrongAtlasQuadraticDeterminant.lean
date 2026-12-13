import PaperILean.StrongAtlasQuadraticBalance
import PaperILean.StrongAtlasQuadraticFactors

noncomputable section

namespace PaperI.StrongAtlas

open Matrix
open StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces
open IteratedNormalFiltrationBasis (FullIndex)
open FiniteSlopes.Quadratic (entry)

private theorem quadraticAtlasDet_eq_literal (D : ℕ) (w : Bool)
    (e : SelectedRow w D ≃ FullIndex D) (A B C' : ℝ) :
    atlasDet e (substitutedRestrictionMatrix D w (quadraticCoordinates A B C')) =
      (Matrix.of fun (i j : SelectedRow w D) => entry i.val (normalColumnIndex (e j)) A B C').det := by
  apply congrArg Matrix.det
  ext i j
  exact quadraticRestriction_literal_entry D w A B C' i (e j)

/-- The homogeneous two-sign ordinary quadratic factor, with its polynomial
extension at the zero mixed coefficient. -/
theorem ordinary_quadraticAtlasDet_factor (D : ℕ) (hD : 6 ≤ D)
    (e : SelectedRow false D ≃ FullIndex D) :
    ∃ g : Polynomial ℝ, g.eval 0 ≠ 0 ∧ g.natDegree ≤ tD D / 2 ∧
      (∀ A b C' : ℝ, atlasDet e (substitutedRestrictionMatrix D false (quadraticCoordinates A b C')) =
         ∑ j ∈ Finset.range (tD D/2+1), g.coeff j * (A*C')^j * b^(tD D-2*j)) ∧
      (∀ A b C' : ℝ, b ≠ 0 →
         atlasDet e (substitutedRestrictionMatrix D false (quadraticCoordinates A b C')) =
           b^(tD D) * g.eval (A*C'/b^2)) := by
  let cols := fun r : SelectedRow false D => normalColumnIndex (e r)
  have hn : (∑ l, (cols l).1) = (∑ r : SelectedRow false D, r.val.1)+tD D := by
    change (∑ r : SelectedRow false D, (e r).val 0) = _
    rw [e.sum_comp (fun c : FullIndex D => c.val 0)]
    exact normal_exponent_balance D hD false e
  have hy : (∑ r : SelectedRow false D, r.val.2.1) = (∑ l, (cols l).2.1)+tD D := by
    change _ = (∑ r : SelectedRow false D, (e r).val 1)+_
    rw [e.sum_comp (fun c : FullIndex D => c.val 1)]
    exact ordinary_tangential_balance D hD e
  have h0 := quadraticRestriction_base_det_ne_zero D hD false e
  rw [quadraticAtlasDet_eq_literal] at h0
  obtain ⟨g,hg,hdeg,hall,hb⟩ :=
    quadratic_readout_ordinary_factor (fun r : SelectedRow false D => r.val) cols (tD D) hn hy h0
  refine ⟨g,hg,hdeg,?_,?_⟩
  · intro A b C'
    rw [quadraticAtlasDet_eq_literal]
    exact hall A b C'
  · intro A b C' h
    rw [quadraticAtlasDet_eq_literal]
    exact hb A b C' h

theorem weighted_quadraticAtlasDet_factor (D : ℕ) (hD : 6 ≤ D)
    (e : SelectedRow true D ≃ FullIndex D) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ A b C' : ℝ,
      atlasDet e (substitutedRestrictionMatrix D true (quadraticCoordinates A b C')) =
        k * A^(tD D) := by
  let cols := fun r : SelectedRow true D => normalColumnIndex (e r)
  have hn : (∑ l, (cols l).1) = (∑ r : SelectedRow true D, r.val.1)+tD D := by
    change (∑ r : SelectedRow true D, (e r).val 0) = _
    rw [e.sum_comp (fun c : FullIndex D => c.val 0)]
    exact normal_exponent_balance D hD true e
  have hz : (∑ r : SelectedRow true D, r.val.2.2) = (∑ l, (cols l).2.2) := by
    change _ = ∑ r : SelectedRow true D, (e r).val 2
    rw [e.sum_comp (fun c : FullIndex D => c.val 2)]
    exact weighted_tangential_balance D hD e
  have h0 := quadraticRestriction_base_det_ne_zero D hD true e
  rw [quadraticAtlasDet_eq_literal] at h0
  obtain ⟨k,hk,h⟩ :=
    quadratic_readout_weighted_factor (fun r : SelectedRow true D => r.val) cols (tD D) hn hz h0
  refine ⟨k,hk,?_⟩
  intro A b C'
  rw [quadraticAtlasDet_eq_literal]
  exact h A b C'

end PaperI.StrongAtlas
