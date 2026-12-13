import PaperILean.QuantitativeRootSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace PaperI.FiniteSlopes

open Polynomial

noncomputable section

/-- Part (ii)'s quantitative step, with the fixed polynomial and the exact determinant identity
shown as premises. Source hypotheses on the conditioned slopes are kept in their original order. -/
theorem finiteSlopes_sampling_reduction (G : ℝ → ℝ → ℝ → ℝ) (p : ℝ[X]) (order μ : ℕ)
    (hzero : p.eval 0 ≠ 0) (hμ : 1 ≤ μ)
    (hmult : ∀ s : ℝ, p.eval s = 0 → p.rootMultiplicity s ≤ μ)
    (hG : ∀ r B E : ℝ, B ≠ 0 →
      G (r / 2) (B + r * E) (B * E + (r / 2) * E ^ 2) =
        B ^ order * p.eval (r * E / B)) :
    ∃ N : ℕ, ∀ P C A a : ℝ, 2 ≤ P → 0 ≤ C → 0 ≤ A →
      0 < a → a ≤ 1 → P ^ (-A) ≤ a →
      ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc 0 a) ∧ T.card = p.natDegree + 2 ∧
        ∀ w H r B e : ℝ, H ≤ w → 1 ≤ H → |r| + |B| ≤ P ^ C →
          P ^ (-C) ≤ |B| → |e| ≤ P ^ C * w →
          ∃ t ∈ T, |t * w / H| * H / w ≤ a ∧
            P ^ (-((N : ℝ) + (A + C) * μ + C * order)) * H ^ (-(μ : ℤ)) ≤
              |G (r / 2) (B + r * (e + t * w / H))
                (B * (e + t * w / H) + (r / 2) * (e + t * w / H) ^ 2)| := by
  have hp : p ≠ 0 := fun h => hzero (by simp [h])
  have hμZ : (1 : ℤ) ≤ (μ : ℤ) := by exact_mod_cast hμ
  have hmultZ : ∀ s : ℝ, p.eval s = 0 → (p.rootMultiplicity s : ℤ) ≤ (μ : ℤ) :=
    fun s hs => by exact_mod_cast hmult s hs
  obtain ⟨N, hexists⟩ := FiniteRootSampling.finite_root_sampling_part_ii
    p hp hzero (μ : ℤ) hμZ hmultZ
  refine ⟨N, ?_⟩
  intro P C A a hP hC hA ha ha1 hmin
  have hP1 : 1 ≤ P := (by norm_num : (1 : ℝ) ≤ 2).trans hP
  have hposP : 0 < P := zero_lt_one.trans_le hP1
  have hC₀ : 0 < P ^ C := Real.rpow_pos_of_pos hposP _
  obtain ⟨T, hT, c, _hgrid, hinterval, _hleft, _hright, hcard, _hstep, hc, hv, hquant⟩ :=
    hexists a (P ^ C) ha hC₀
  have haa : a ≤ P ^ A := ha1.trans (Real.one_le_rpow hP1 hA)
  have hamin : a⁻¹ ≤ P ^ A := by
    rw [Real.rpow_neg hposP.le] at hmin
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hposP _) ha).mp hmin
  have hcquant := hquant P A C hP hA hC haa hamin le_rfl
  have hclower : P ^ (-((N : ℝ) + (A + C) * μ)) ≤ c := by
    rw [Real.rpow_neg hposP.le]
    exact (inv_le_comm₀ hc (Real.rpow_pos_of_pos hposP _)).mp (by
      simpa only [Int.cast_natCast] using hcquant)
  refine ⟨T, hinterval, hcard, ?_⟩
  intro w H r B e hw hH _hcondition hB he
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hwpos : 0 < w := hHpos.trans_le hw
  have hBpos : 0 < |B| := (Real.rpow_pos_of_pos hposP _).trans_le hB
  have hBn : B ≠ 0 := abs_pos.mp hBpos
  let x : ℝ := r * e / B
  let δ : ℝ := r * w / (B * H)
  have hx : |x| ≤ P ^ C * H * |δ| := by
    dsimp [x, δ]
    rw [abs_div, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hwpos, abs_of_pos hHpos]
    calc
      |r| * |e| / |B| ≤ |r| * (P ^ C * w) / |B| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hBpos.le
      _ = P ^ C * H * (|r| * w / (|B| * H)) := by field_simp; ring
  obtain ⟨t, ht, hsup⟩ := Finset.exists_mem_eq_sup' hT (fun t => |p.eval (x + t * δ)|)
  have hpval := hv H x δ hH hx
  rw [hsup] at hpval
  have htnonneg : 0 ≤ t := (hinterval t ht).1
  have hperturb : |t * w / H| * H / w ≤ a := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg htnonneg hwpos.le) hHpos.le)]
    convert (hinterval t ht).2 using 1
    field_simp
  refine ⟨t, ht, hperturb, ?_⟩
  have hs : r * (e + t * w / H) / B = x + t * δ := by dsimp [x, δ]; field_simp; ring
  have hBpower : P ^ (-(C * order)) ≤ |B| ^ order := by
    convert pow_le_pow_left₀ (Real.rpow_nonneg hposP.le (-C)) hB order using 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hposP.le, neg_mul]
  have hHpower : 0 ≤ H ^ (-(μ : ℤ)) := zpow_nonneg hHpos.le _
  rw [hG _ _ _ hBn, hs, abs_mul, abs_pow]
  calc
    P ^ (-((N : ℝ) + (A + C) * μ + C * order)) * H ^ (-(μ : ℤ)) =
        P ^ (-(C * order)) * (P ^ (-((N : ℝ) + (A + C) * μ)) * H ^ (-(μ : ℤ))) := by
      rw [← mul_assoc, ← Real.rpow_add hposP]
      congr 2
      ring
    _ ≤ |B| ^ order * (c * H ^ (-(μ : ℤ))) :=
      mul_le_mul hBpower (mul_le_mul_of_nonneg_right hclower hHpower)
        (mul_nonneg (Real.rpow_nonneg hposP.le _) hHpower) (pow_nonneg hBpos.le _)
    _ ≤ |B| ^ order * |p.eval (x + t * δ)| :=
      mul_le_mul_of_nonneg_left hpval (pow_nonneg hBpos.le _)

#print axioms finiteSlopes_sampling_reduction

end
end PaperI.FiniteSlopes
