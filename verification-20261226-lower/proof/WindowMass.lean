import PhysicalFrame
noncomputable section
namespace PaperII.Regular
open MeasureTheory Set Finset

theorem window_disjoint (E : Sides) (p q : Pose) {a s : ℝ}
    (hs : 0 < s) (hs' : s < 1/10) (ha : 10*s < a)
    (h : a ≤ ‖rel (frame E p) (frame E q)‖) : Disjoint (window E p s) (window E q s) := by
  have hd := separated_disjoint (by linarith : s ≤ 1/6) ha h
  exact Set.disjoint_left.mpr fun r hp hq => (Set.disjoint_left.mp hd)
    (show frame E r ∈ neighborhood (frame E p) s from in_window_relative _ _ _ hs hp)
    (in_window_relative E q r hs hq)

/-- The lower volume bound in II518, valid for any finite subfamily. -/
theorem window_mass {ι : Type} :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : Sides) (p : ι → Pose) (S : Finset ι) (a s : ℝ),
      0 < s → s < 1/10 → 10*s < a →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → a ≤ ‖rel (frame E (p i)) (frame E (p j))‖) →
      (S.card : ℝ) * (c*s^6) ≤ (mu E).real (⋃ i ∈ S, window E (p i) s) := by
  obtain ⟨c,_,hc,_,hv⟩ := uniform_volume
  refine ⟨c,hc,fun E p S a s hs hs' ha sep => ?_⟩
  let W := fun i => window E (p i) s
  have hm : ∀ i ∈ S, MeasurableSet (W i) := fun i _ => measurable_window E (p i) hs
  have hd : Set.PairwiseDisjoint (↑S : Set ι) W :=
    fun i hi j hj h => window_disjoint E (p i) (p j) hs hs' ha (sep i hi j hj h)
  have hf : ∀ i ∈ S, mu E (W i) ≠ ⊤ := by
    intro i _ he
    have hp := lt_of_lt_of_le (mul_pos hc (pow_pos hs 6)) (hv E (p i) s hs hs').1
    change 0 < (mu E (W i)).toReal at hp
    simp [he] at hp
  change _ ≤ (mu E).real (⋃ i ∈ S, W i)
  rw [measureReal_biUnion_finset hd hm hf]
  have h := Finset.sum_le_sum (s := S) (f := fun _ => c*s^6)
    (g := fun i => (mu E).real (W i)) (fun i _ => (hv E (p i) s hs hs').1)
  simpa [nsmul_eq_mul] using h

#print axioms window_mass
