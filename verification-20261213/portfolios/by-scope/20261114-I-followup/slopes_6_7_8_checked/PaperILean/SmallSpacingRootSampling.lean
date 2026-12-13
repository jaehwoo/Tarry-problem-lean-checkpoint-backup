import PaperILean.LocalRootMultiplicity
import PaperILean.RootNeighborhood
import PaperILean.LargeSpacingRootGridGeometry

namespace PaperI.FiniteRootSampling

theorem grid_right_endpoint (d : ℕ) (a : ℝ) :
    a ∈ PaperI.LargeSpacingRootGrid.grid d a := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨Fin.last (d + 1), Finset.mem_univ _, ?_⟩
  have hD : (d : ℝ) + 1 ≠ 0 := by positivity
  simp [PaperI.LargeSpacingRootGrid.node, hD]

theorem interval_sample_displacement (a x δ t : ℝ) (ht : t ∈ Set.Icc 0 a) :
    |(x + t * δ) - x| ≤ a * |δ| := by
  simpa only [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] using
    mul_le_mul_of_nonneg_right ht.2 (abs_nonneg δ)

/-- The small progression cannot reach a second actual real-root neighborhood. -/
theorem small_spacing_root_isolation (p : Polynomial ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ r s : ℝ, p.eval r = 0 → p.eval s = 0 → r ≠ s →
      4 * ρ ≤ |r - s|)
    (a x δ r : ℝ) (hr : p.eval r = 0) (hx : |x - r| < ρ)
    (hsmall : a * |δ| ≤ ρ) (t : ℝ) (ht : t ∈ Set.Icc 0 a)
    (s : ℝ) (hs : p.eval s = 0) (hnear : |x + t * δ - s| < ρ) : s = r := by
  by_contra hne
  have hroots := hsep r s hr hs (Ne.symm hne)
  have hdisp := interval_sample_displacement a x δ t ht
  have hfirst := abs_sub_le r x (x + t * δ)
  have hsecond := abs_sub_le r (x + t * δ) s
  rw [abs_sub_comm r x, abs_sub_comm x (x + t * δ)] at hfirst
  linarith

theorem endpoint_root_distance (a x δ r : ℝ) (ha : 0 ≤ a) :
    ∃ t : ℝ, (t = 0 ∨ t = a) ∧ a * |δ| / 2 ≤ |x + t * δ - r| := by
  by_cases hzero : a * |δ| / 2 ≤ |x - r|
  · refine ⟨0, Or.inl rfl, ?_⟩
    simpa only [zero_mul, add_zero] using hzero
  · refine ⟨a, Or.inr rfl, ?_⟩
    have htriangle := abs_sub_le (x + a * δ - r) 0 (x - r)
    have hdiff : (x + a * δ - r) - (x - r) = a * δ := by ring
    rw [hdiff, abs_mul, abs_of_nonneg ha] at htriangle
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    linarith

/-- The complete small-spacing value estimate used in I2413 and in part (i). -/
theorem small_spacing_root_sampling_stage (p : Polynomial ℝ) (hp : p ≠ 0)
    (hp0 : p.eval 0 ≠ 0) (μ : ℕ) (hμ : 1 ≤ μ)
    (hmult : ∀ r : ℝ, p.eval r = 0 → p.rootMultiplicity r ≤ μ)
    (η : ℝ) (hη : 0 < η) :
    ∃ ρ cs : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ρ ≤ 1 ∧ 0 < cs ∧
      (∀ r : ℝ, p.eval r = 0 → 4 * ρ ≤ |r|) ∧
      (∀ r s : ℝ, p.eval r = 0 → p.eval s = 0 → r ≠ s →
        4 * ρ ≤ |r - s|) ∧
      (∀ a x δ r : ℝ, 0 < a → p.eval r = 0 → |x - r| < ρ →
        a * |δ| ≤ ρ →
        ∃ t : ℝ, t ∈ PaperI.LargeSpacingRootGrid.grid p.natDegree a ∧
          (t = 0 ∨ t = a) ∧
          cs * min 1 ((a * |δ|) ^ μ) ≤ |p.eval (x + t * δ)|) := by
  obtain ⟨L, b, hL, _hLone, hb, hlocal⟩ :=
    uniform_root_factor_lower_bound p hp μ hμ hmult
  have hcap : 0 < min η (min 1 (L / 4)) := by positivity
  obtain ⟨ρ, hρ, hρcap, hrzero, hrsep⟩ :=
    PaperI.RootNeighborhood.geometric_radius p hp hp0 (min η (min 1 (L / 4))) hcap
  have hρη : ρ ≤ η := hρcap.trans (min_le_left _ _)
  have hρone : ρ ≤ 1 := hρcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρL : ρ ≤ L / 4 := hρcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  let cs : ℝ := b / (2 : ℝ) ^ μ
  have hcs : 0 < cs := div_pos hb (by positivity)
  refine ⟨ρ, cs, hρ, hρη, hρone, hcs, hrzero, hrsep, ?_⟩
  intro a x δ r ha hr hx hsmall
  have hsnonneg : 0 ≤ a * |δ| := mul_nonneg ha.le (abs_nonneg δ)
  have hsample_local : ∀ t : ℝ, t ∈ Set.Icc 0 a → |x + t * δ - r| ≤ L := by
    intro t ht
    have hdisp := interval_sample_displacement a x δ t ht
    have htriangle := abs_sub_le (x + t * δ) x r
    linarith
  obtain ⟨t, htend, htdist⟩ := endpoint_root_distance a x δ r ha.le
  have htgrid : t ∈ PaperI.LargeSpacingRootGrid.grid p.natDegree a := by
    rcases htend with rfl | rfl
    · exact PaperI.LargeSpacingRootGrid.zero_mem_grid _ _
    · exact grid_right_endpoint _ _
  have htinterval : t ∈ Set.Icc 0 a := by
    rcases htend with rfl | rfl
    · exact ⟨le_rfl, ha.le⟩
    · exact ⟨ha.le, le_rfl⟩
  have hfactor := hlocal r (x + t * δ) hr (hsample_local t htinterval)
  have hpow : (a * |δ| / 2) ^ μ ≤ |x + t * δ - r| ^ μ :=
    pow_le_pow_left₀ (div_nonneg hsnonneg (by norm_num)) htdist μ
  refine ⟨t, htgrid, htend, ?_⟩
  calc
    cs * min 1 ((a * |δ|) ^ μ) ≤ cs * (a * |δ|) ^ μ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hcs.le
    _ = b * (a * |δ| / 2) ^ μ := by
      change b / (2 : ℝ) ^ μ * (a * |δ|) ^ μ = b * (a * |δ| / 2) ^ μ
      rw [div_pow]
      ring
    _ ≤ b * |x + t * δ - r| ^ μ := mul_le_mul_of_nonneg_left hpow hb.le
    _ ≤ |p.eval (x + t * δ)| := hfactor

end PaperI.FiniteRootSampling
