import PaperILean.FiniteRootSampling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PaperI.FiniteRootSampling

private theorem quantitative_fixed_constant_le_power (K : ℝ) :
    ∃ N : ℕ, ∀ P : ℝ, 2 ≤ P → K ≤ P ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_ge K
  have htwo : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  refine ⟨N, fun P hP => hN.trans (htwo.trans ?_)⟩
  exact pow_le_pow_left₀ (by norm_num) hP N

private theorem unit_grid_max_le_scaled_grid_max (p : Polynomial ℝ) (a x δ : ℝ) :
    (LargeSpacingRootGrid.grid p.natDegree 1).sup'
        ⟨0, LargeSpacingRootGrid.zero_mem_grid p.natDegree 1⟩
        (fun t => |p.eval (x + t * (a * δ))|) ≤
      (LargeSpacingRootGrid.grid p.natDegree a).sup'
        ⟨0, LargeSpacingRootGrid.zero_mem_grid p.natDegree a⟩
        (fun t => |p.eval (x + t * δ)|) := by
  classical
  apply Finset.sup'_le
  intro t ht
  obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp ht
  have harg :
      x + LargeSpacingRootGrid.node p.natDegree 1 j * (a * δ) =
        x + LargeSpacingRootGrid.node p.natDegree a j * δ := by
    simp only [LargeSpacingRootGrid.node, one_mul]
    ring
  rw [harg]
  exact Finset.le_sup' (fun t : ℝ => |p.eval (x + t * δ)|)
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

/-- Fixed Introduction I2410: the whole quantitative part(ii).
The fixed exponent precedes a,C0, and the actual grid and c precede P,H,x,delta.
The conditioning powers have arbitrary nonnegative real exponents. -/
theorem finite_root_sampling_part_ii (p : Polynomial ℝ) (hp : p ≠ 0)
    (hp0 : p.eval 0 ≠ 0) (μ : ℤ) (hμ : 1 ≤ μ)
    (hmult : ∀ r : ℝ, p.eval r = 0 → (p.rootMultiplicity r : ℤ) ≤ μ) :
    ∃ N : ℕ, ∀ a C₀ : ℝ, 0 < a → 0 < C₀ →
      ∃ (T : Finset ℝ) (hT : T.Nonempty) (c : ℝ),
        T = LargeSpacingRootGrid.grid p.natDegree a ∧
        (∀ t ∈ T, t ∈ Set.Icc 0 a) ∧
        0 ∈ T ∧ a ∈ T ∧ T.card = p.natDegree + 2 ∧
        (∀ j : Fin (p.natDegree + 1),
          LargeSpacingRootGrid.node p.natDegree a j.succ -
            LargeSpacingRootGrid.node p.natDegree a j.castSucc =
              a / ((p.natDegree : ℝ) + 1)) ∧
        0 < c ∧
        (∀ H x δ : ℝ, 1 ≤ H → |x| ≤ C₀ * H * |δ| →
          c * H ^ (-μ) ≤ T.sup' hT (fun t => |p.eval (x + t * δ)|)) ∧
        ∀ P A B : ℝ, 2 ≤ P → 0 ≤ A → 0 ≤ B →
          a ≤ P ^ A → a⁻¹ ≤ P ^ A → C₀ ≤ P ^ B →
          c⁻¹ ≤ P ^ ((N : ℝ) + (A + B) * (μ : ℝ)) := by
  classical
  obtain ⟨T₁, hT₁, c₁, hgrid₁, _hinterval₁, _hzero₁, _hone₁,
      _hcard₁, _hstep₁, hc₁, hunit⟩ :=
    finite_root_sampling_part_i p hp hp0 μ hμ hmult 1 1 zero_lt_one zero_lt_one
  subst T₁
  obtain ⟨N, hN⟩ := quantitative_fixed_constant_le_power c₁⁻¹
  refine ⟨N, ?_⟩
  intro a C₀ ha hC₀
  let M : ℝ := max 1 (C₀ / a)
  have hMone : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hMone
  have hC₀M : C₀ ≤ M * a :=
    (div_le_iff₀ ha).1 (le_max_right _ _)
  let c : ℝ := c₁ * M ^ (-μ)
  have hc : 0 < c := mul_pos hc₁ (zpow_pos hM _)
  refine ⟨LargeSpacingRootGrid.grid p.natDegree a,
    ⟨0, LargeSpacingRootGrid.zero_mem_grid p.natDegree a⟩, c, rfl, ?_,
    LargeSpacingRootGrid.zero_mem_grid p.natDegree a,
    grid_right_endpoint p.natDegree a,
    LargeSpacingRootGrid.grid_card p.natDegree a ha,
    LargeSpacingRootGrid.node_adjacent p.natDegree a, hc, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp ht
    exact LargeSpacingRootGrid.node_mem_Icc p.natDegree a ha j
  · intro H x δ hH hx
    have hHpos : 0 < H := zero_lt_one.trans_le hH
    have hMH : 1 ≤ M * H := one_le_mul_of_one_le_of_one_le hMone hH
    have hcontrol : |x| ≤ 1 * (M * H) * |a * δ| := by
      rw [one_mul, abs_mul, abs_of_pos ha]
      calc
        |x| ≤ C₀ * H * |δ| := hx
        _ ≤ (M * a) * H * |δ| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₀M hHpos.le) (abs_nonneg δ)
        _ = M * H * (a * |δ|) := by ring
    calc
      c * H ^ (-μ) = c₁ * (M * H) ^ (-μ) := by
        dsimp [c]
        rw [mul_zpow]
        ring
      _ ≤ (LargeSpacingRootGrid.grid p.natDegree 1).sup' hT₁
          (fun t => |p.eval (x + t * (a * δ))|) := hunit (M * H) x (a * δ) hMH hcontrol
      _ ≤ (LargeSpacingRootGrid.grid p.natDegree a).sup'
          ⟨0, LargeSpacingRootGrid.zero_mem_grid p.natDegree a⟩
          (fun t => |p.eval (x + t * δ)|) := unit_grid_max_le_scaled_grid_max p a x δ
  · intro P A B hP hA hB _haUpper haInv hC₀Upper
    have hPpos : 0 < P := lt_of_lt_of_le (by norm_num) hP
    have hPone : 1 ≤ P := le_trans (by norm_num) hP
    have hratio : C₀ / a ≤ P ^ (A + B) := by
      calc
        C₀ / a = a⁻¹ * C₀ := by ring
        _ ≤ P ^ A * P ^ B :=
          mul_le_mul haInv hC₀Upper hC₀.le (Real.rpow_nonneg hPpos.le A)
        _ = P ^ (A + B) := (Real.rpow_add hPpos A B).symm
    have hMUpper : M ≤ P ^ (A + B) :=
      max_le (Real.one_le_rpow hPone (add_nonneg hA hB)) hratio
    have hμreal : 0 ≤ (μ : ℝ) := by
      exact_mod_cast (show (0 : ℤ) ≤ μ by omega)
    have hMpow : M ^ μ ≤ (P ^ (A + B)) ^ (μ : ℝ) := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow hM.le hMUpper hμreal
    calc
      c⁻¹ = c₁⁻¹ * M ^ μ := by
        dsimp [c]
        rw [mul_inv_rev, zpow_neg, inv_inv, mul_comm]
      _ ≤ P ^ N * (P ^ (A + B)) ^ (μ : ℝ) :=
        mul_le_mul (hN P hP) hMpow (zpow_nonneg hM.le μ) (pow_nonneg hPpos.le N)
      _ = P ^ ((N : ℝ) + (A + B) * (μ : ℝ)) := by
        rw [Real.rpow_add hPpos (N : ℝ) ((A + B) * (μ : ℝ)),
          Real.rpow_natCast, Real.rpow_mul hPpos.le (A + B) (μ : ℝ)]

end PaperI.FiniteRootSampling
