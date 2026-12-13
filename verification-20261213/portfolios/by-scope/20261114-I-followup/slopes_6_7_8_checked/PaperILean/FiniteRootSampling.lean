import PaperILean.SmallSpacingRootSampling
import PaperILean.LargeSpacingPolynomialLowerBound

namespace PaperI.FiniteRootSampling

private theorem inverse_nat_power_le_one (H : ℝ) (μ : ℕ) (hH : 1 ≤ H) :
    H ^ (-(μ : ℤ)) ≤ 1 := by
  have hpow : 1 ≤ H ^ μ := one_le_pow₀ hH
  have hinv : (H ^ μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  simpa only [zpow_neg, zpow_natCast] using hinv

private theorem scaled_min_lower_bound (H β S : ℝ) (μ : ℕ)
    (hH : 1 ≤ H) (hβ : 0 ≤ β) (hscale : β / H ≤ S) :
    min 1 (β ^ μ) * H ^ (-(μ : ℤ)) ≤ min 1 (S ^ μ) := by
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hu : 0 ≤ H ^ (-(μ : ℤ)) := zpow_nonneg hHpos.le _
  have hpow : β ^ μ * H ^ (-(μ : ℤ)) ≤ S ^ μ := by
    simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow, zpow_neg, zpow_natCast] using
      pow_le_pow_left₀ (div_nonneg hβ hHpos.le) hscale μ
  calc
    min 1 (β ^ μ) * H ^ (-(μ : ℤ)) =
        min (H ^ (-(μ : ℤ))) (β ^ μ * H ^ (-(μ : ℤ))) := by
      rw [min_mul_of_nonneg _ _ hu, one_mul]
    _ ≤ min 1 (S ^ μ) := min_le_min (inverse_nat_power_le_one H μ hH) hpow

/-- Complete fixed-manuscript lemma part (i), I2403 and I2405-I2408.
The radius and value constants are chosen before the source variables H,x,delta.
Part (ii)'s quantitative parameter dependence is not asserted here. -/
private theorem finite_root_sampling_part_i_nat (p : Polynomial ℝ) (hp : p ≠ 0)
    (hp0 : p.eval 0 ≠ 0) (μ : ℕ) (hμ : 1 ≤ μ)
    (hmult : ∀ r : ℝ, p.eval r = 0 → p.rootMultiplicity r ≤ μ)
    (a C₀ : ℝ) (ha : 0 < a) (hC₀ : 0 < C₀) :
    ∃ (T : Finset ℝ) (hT : T.Nonempty) (c : ℝ),
      T = LargeSpacingRootGrid.grid p.natDegree a ∧
      (∀ t ∈ T, t ∈ Set.Icc 0 a) ∧
      0 ∈ T ∧ a ∈ T ∧ T.card = p.natDegree + 2 ∧
      (∀ j : Fin (p.natDegree + 1),
        LargeSpacingRootGrid.node p.natDegree a j.succ -
          LargeSpacingRootGrid.node p.natDegree a j.castSucc =
            a / ((p.natDegree : ℝ) + 1)) ∧
      0 < c ∧ ∀ H x δ : ℝ, 1 ≤ H → |x| ≤ C₀ * H * |δ| →
        c * H ^ (-(μ : ℤ)) ≤ T.sup' hT (fun t => |p.eval (x + t * δ)|) := by
  classical
  obtain ⟨ρ, cs, hρ, _hρη, _hρ1, hcs, hr0, _hsep, hsmall⟩ :=
    small_spacing_root_sampling_stage p hp hp0 μ hμ hmult 1 zero_lt_one
  obtain ⟨coff, hcoff, hoff⟩ :=
    PolynomialRootSeparation.uniform_away_from_roots p hp ρ hρ
  obtain ⟨clarge, hclarge, hlarge⟩ :=
    large_spacing_polynomial_lower_bound_stage p hp hp0 a ρ 1 ha hρ zero_lt_one
  let β : ℝ := a * ρ / C₀
  have hβ : 0 < β := by dsimp [β]; positivity
  let c : ℝ := min coff (min clarge (cs * min 1 (β ^ μ)))
  have hc : 0 < c := lt_min hcoff <| lt_min hclarge <|
    mul_pos hcs (lt_min zero_lt_one (pow_pos hβ μ))
  have hco : c ≤ coff := min_le_left _ _
  have hcl : c ≤ clarge := (min_le_right _ _).trans (min_le_left _ _)
  have hcs' : c ≤ cs * min 1 (β ^ μ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hwitness : ∀ H x δ : ℝ, 1 ≤ H → |x| ≤ C₀ * H * |δ| →
      ∃ t ∈ LargeSpacingRootGrid.grid p.natDegree a,
        c * H ^ (-(μ : ℤ)) ≤ |p.eval (x + t * δ)| := by
    intro H x δ hH hx
    have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
    have hu : 0 ≤ H ^ (-(μ : ℤ)) := zpow_nonneg hHpos.le _
    have hcu : c * H ^ (-(μ : ℤ)) ≤ c :=
      mul_le_of_le_one_right hc.le (inverse_nat_power_le_one H μ hH)
    by_cases hxoff : ∀ r : ℝ, p.eval r = 0 → ρ ≤ |x - r|
    · refine ⟨0, LargeSpacingRootGrid.zero_mem_grid p.natDegree a, ?_⟩
      simpa only [zero_mul, add_zero] using hcu.trans (hco.trans (hoff x hxoff))
    · obtain ⟨r, hr⟩ := not_forall.mp hxoff
      obtain ⟨hrp, hrdist⟩ := _root_.not_imp.mp hr
      have hnear : |x - r| < ρ := lt_of_not_ge hrdist
      have htriangle := abs_sub_le r x 0
      rw [sub_zero, sub_zero, abs_sub_comm r x] at htriangle
      have hrzero := hr0 r hrp
      have hxaway : ρ ≤ |x| := by linarith
      have hden : 0 < C₀ * H := mul_pos hC₀ hHpos
      have hδ : ρ / (C₀ * H) ≤ |δ| := by
        apply (div_le_iff₀ hden).2
        simpa only [mul_comm] using hxaway.trans hx
      by_cases hS : a * |δ| ≤ ρ
      · obtain ⟨t, ht, _htend, hvalue⟩ := hsmall a x δ r ha hrp hnear hS
        have hβH : β / H ≤ a * |δ| := by
          calc
            β / H = a * (ρ / (C₀ * H)) := by
              dsimp [β]
              rw [div_div, mul_div_assoc]
            _ ≤ a * |δ| := mul_le_mul_of_nonneg_left hδ ha.le
        have hmin := scaled_min_lower_bound H β (a * |δ|) μ hH hβ.le hβH
        refine ⟨t, ht, ?_⟩
        calc
          c * H ^ (-(μ : ℤ)) ≤ (cs * min 1 (β ^ μ)) * H ^ (-(μ : ℤ)) :=
            mul_le_mul_of_nonneg_right hcs' hu
          _ = cs * (min 1 (β ^ μ) * H ^ (-(μ : ℤ))) := mul_assoc _ _ _
          _ ≤ cs * min 1 ((a * |δ|) ^ μ) := mul_le_mul_of_nonneg_left hmin hcs.le
          _ ≤ |p.eval (x + t * δ)| := hvalue
      · obtain ⟨t, ht, hvalue⟩ := (hlarge x δ (le_of_lt (lt_of_not_ge hS))).1
        exact ⟨t, ht, hcu.trans (hcl.trans hvalue)⟩
  refine ⟨LargeSpacingRootGrid.grid p.natDegree a,
    ⟨0, LargeSpacingRootGrid.zero_mem_grid p.natDegree a⟩, c, rfl, ?_,
    LargeSpacingRootGrid.zero_mem_grid p.natDegree a,
    grid_right_endpoint p.natDegree a, LargeSpacingRootGrid.grid_card p.natDegree a ha,
    LargeSpacingRootGrid.node_adjacent p.natDegree a, hc, ?_⟩
  · intro t ht
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp ht
    exact LargeSpacingRootGrid.node_mem_Icc p.natDegree a ha j
  · intro H x δ hH hx
    obtain ⟨t, ht, hvalue⟩ := hwitness H x δ hH hx
    exact Finset.le_sup'_of_le (fun s => |p.eval (x + s * δ)|) ht hvalue

/-- The source positive integer multiplicity cap is retained literally. -/
theorem finite_root_sampling_part_i (p : Polynomial ℝ) (hp : p ≠ 0)
    (hp0 : p.eval 0 ≠ 0) (μ : ℤ) (hμ : 1 ≤ μ)
    (hmult : ∀ r : ℝ, p.eval r = 0 → (p.rootMultiplicity r : ℤ) ≤ μ)
    (a C₀ : ℝ) (ha : 0 < a) (hC₀ : 0 < C₀) :
    ∃ (T : Finset ℝ) (hT : T.Nonempty) (c : ℝ),
      T = LargeSpacingRootGrid.grid p.natDegree a ∧
      (∀ t ∈ T, t ∈ Set.Icc 0 a) ∧
      0 ∈ T ∧ a ∈ T ∧ T.card = p.natDegree + 2 ∧
      (∀ j : Fin (p.natDegree + 1),
        LargeSpacingRootGrid.node p.natDegree a j.succ -
          LargeSpacingRootGrid.node p.natDegree a j.castSucc =
            a / ((p.natDegree : ℝ) + 1)) ∧
      0 < c ∧ ∀ H x δ : ℝ, 1 ≤ H → |x| ≤ C₀ * H * |δ| →
        c * H ^ (-μ) ≤ T.sup' hT (fun t => |p.eval (x + t * δ)|) := by
  have hμ0 : 0 ≤ μ := (show (0 : ℤ) ≤ 1 by norm_num).trans hμ
  have hcast : (μ.toNat : ℤ) = μ := Int.toNat_of_nonneg hμ0
  have hμnat : 1 ≤ μ.toNat := by
    have hi : (1 : ℤ) ≤ (μ.toNat : ℤ) := by simpa only [hcast] using hμ
    exact_mod_cast hi
  have hmultnat : ∀ r : ℝ, p.eval r = 0 → p.rootMultiplicity r ≤ μ.toNat := by
    intro r hr
    have hi : (p.rootMultiplicity r : ℤ) ≤ (μ.toNat : ℤ) := by
      simpa only [hcast] using hmult r hr
    exact_mod_cast hi
  simpa only [hcast] using
    finite_root_sampling_part_i_nat p hp hp0 μ.toNat hμnat hmultnat a C₀ ha hC₀

end PaperI.FiniteRootSampling
