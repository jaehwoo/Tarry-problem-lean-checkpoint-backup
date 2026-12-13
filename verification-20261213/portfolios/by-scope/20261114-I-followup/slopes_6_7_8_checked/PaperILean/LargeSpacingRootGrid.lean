import PaperILean.LargeSpacingRootGridGeometry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Push

/-! The complete large-spacing geometric exclusion stage at manuscript I2413.
The polynomial and its real roots are the actual objects. No lower bound on
the polynomial value, multiplicity estimate, or full sampling lemma is claimed. -/

noncomputable section
namespace PaperI.LargeSpacingRootGrid

/-- The literal degree-dependent grid has an actual sample outside every open
root neighborhood of the displayed positive radius. This is precisely the
large-spacing geometric stage, before the polynomial lower-bound application. -/
theorem large_spacing_root_grid_exclusion_stage
    (p : Polynomial ℝ) (hp : p ≠ 0) (_hp0 : p.eval 0 ≠ 0)
    (a rho eta x delta : ℝ) (ha : 0 < a) (hrho : 0 < rho)
    (heta : 0 < eta) (hlarge : rho ≤ a * |delta|) :
    (∀ t ∈ grid p.natDegree a, t ∈ Set.Icc 0 a) ∧
    0 ∈ grid p.natDegree a ∧
    (grid p.natDegree a).card = p.natDegree + 2 ∧
    (∀ j : Fin (p.natDegree + 1),
      node p.natDegree a j.succ - node p.natDegree a j.castSucc =
        a / ((p.natDegree : ℝ) + 1)) ∧
    0 < radius p.natDegree rho eta ∧
    radius p.natDegree rho eta ≤ eta / 2 ∧
    (∃ t ∈ grid p.natDegree a,
      ∀ r : ℝ, p.eval r = 0 →
        radius p.natDegree rho eta ≤ |x + t * delta - r|) := by
  classical
  have hpositive := radius_pos p.natDegree rho eta hrho heta
  have hexclusion : ∃ j : Fin (p.natDegree + 2),
      ∀ r : ℝ, p.eval r = 0 →
        radius p.natDegree rho eta ≤ |x + node p.natDegree a j * delta - r| := by
    by_contra hno
    push_neg at hno
    let chosenRoot : Fin (p.natDegree + 2) → ℝ :=
      fun j => Classical.choose (hno j)
    have hchosen (j : Fin (p.natDegree + 2)) :
        p.eval (chosenRoot j) = 0 ∧
          |x + node p.natDegree a j * delta - chosenRoot j| <
            radius p.natDegree rho eta :=
      Classical.choose_spec (hno j)
    have hinj : Function.Injective chosenRoot := by
      intro j k heq
      by_contra hne
      have hnearj := (hchosen j).2
      have hneark := (hchosen k).2
      rw [← heq] at hneark
      have hlower : 4 * radius p.natDegree rho eta ≤
          |(x + node p.natDegree a j * delta) -
            (x + node p.natDegree a k * delta)| :=
        (four_mul_radius_le_spacing p.natDegree rho eta).trans
          (sample_separation p.natDegree a rho x delta ha hrho hlarge j k hne)
      have hjabs := abs_lt.mp hnearj
      have hkabs := abs_lt.mp hneark
      have hupper :
          |(x + node p.natDegree a j * delta) -
            (x + node p.natDegree a k * delta)| <
              2 * radius p.natDegree rho eta := by
        apply abs_lt.mpr
        constructor <;> linarith [hjabs.1, hjabs.2, hkabs.1, hkabs.2]
      linarith
    have hcard : p.natDegree < Fintype.card (Fin (p.natDegree + 2)) := by
      simpa only [Fintype.card_fin] using
        Nat.lt_succ_of_lt (Nat.lt_succ_self p.natDegree)
    have hz : p = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj
        (fun j => (hchosen j).1) hcard
    exact hp hz
  have hgrid : ∀ t ∈ grid p.natDegree a, t ∈ Set.Icc 0 a := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
    exact node_mem_Icc p.natDegree a ha j
  rcases hexclusion with ⟨j, hj⟩
  refine ⟨hgrid, zero_mem_grid p.natDegree a,
    grid_card p.natDegree a ha, node_adjacent p.natDegree a,
    hpositive, radius_le_eta_half p.natDegree rho eta, ?_⟩
  refine ⟨node p.natDegree a j, ?_, hj⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

end PaperI.LargeSpacingRootGrid
