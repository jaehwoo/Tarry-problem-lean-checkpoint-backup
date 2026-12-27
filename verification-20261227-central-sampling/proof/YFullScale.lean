import YFullMinor

/-! Full affine conjugation preserves the row and column weights used
for the two explicit mixed and cubic model gains. -/
noncomputable section
open PaperI PaperII.AChart
open PaperII.DChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.YChart.Swap

attribute [local irreducible] PaperII.DChart.inputIndex inputEquiv literalRows modelStatesQ
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData

variable (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ)

theorem full_entries (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)) =
      fun i j => (rowWeight s (literalRows m i).2)⁻¹ *
        (rowWeight s (inputEquiv j) * fullMinor m L b i j) := by
  funext i j
  simp only [fullMinor,entry_conjugate s hs]
  ring

attribute [local irreducible] fullMinor
theorem full_diagonal (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    (fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t))).det =
      (∏ a : Fin 3, s a ^ ((35:ℤ) - (exponents m a : ℤ))) * (fullMinor m L b).det := by
  exact PaperII.DChart.det_scale_of_entry_equality (fullMinor m L b)
    (fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)))
    (fun i => (rowWeight s (literalRows m i).2)⁻¹)
    (fun j => rowWeight s (inputEquiv j))
    (∏ a : Fin 3, s a ^ ((35:ℤ) - (exponents m a : ℤ)))
    (full_entries m L b s hs) (minorMatrix_weight_factor m s hs)

theorem weight_character {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (∏ a : Fin 3, (![x,y,z] : Fin 3 → ℝ) a ^ ((35:ℤ) - (exponents m a : ℤ))) =
      m.factor x y z := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  have hq (i : Fin 3) :
      (![x,y,z] : Fin 3 → ℝ) i ^ ((35:ℤ) - (exponents m i : ℤ)) =
        (![x,y,z] : Fin 3 → ℝ) i ^ (35:ℕ) / (![x,y,z] : Fin 3 → ℝ) i ^ exponents m i :=
    zpow_natCast_sub_natCast₀ (hs i) 35 (exponents m i)
  simp only [hq,Fin.prod_univ_three,div_mul_div_comm]
  rfl

#print axioms full_entries
#print axioms full_diagonal
#print axioms weight_character
end PaperII.YChart.Swap
