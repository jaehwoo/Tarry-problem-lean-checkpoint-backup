import FData
import DLeftSheet
import DStability

/-! II895–902. Characters of the four selected minors in the original coefficient space. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart
open PaperII.DChart (inputIndex inputEquiv inputEquiv_apply inputExponentSums diagonalState
  diagonalState_sourceShift diagonalState_sourceLinear finite_weight_product det_scale_of_entry_equality)

abbrev Model.m (c : Model) := sampleCount c

attribute [local irreducible] inputIndex inputEquiv literalRows modelStatesQ
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
theorem minorMatrix_diagonal_entries (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    minorMatrix m (fun t => diagonalState s (h t)) =
      fun i j => (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹ *
        (SamplingScaling.rowWeight s (inputEquiv j) * minorMatrix m h i j) := by
  funext i j
  change SamplingScaling.entry 4 _ _ _ _ = _
  rw [diagonalState_sourceShift, diagonalState_sourceLinear s hs,
    SamplingScaling.entry_conjugate s hs]
  change _ * _ * minorMatrix m h i j = _
  ring

theorem minorMatrix_weight_factor (m : Model) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    (∏ i : Fin 34, (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹) *
        (∏ j : Fin 34, SamplingScaling.rowWeight s (inputEquiv j)) =
      ∏ a : Fin 3, s a ^ ((35 : ℤ) - (exponents m a : ℤ)) := by
  classical
  rw [Finset.prod_inv_distrib, finite_weight_product, finite_weight_product]
  have hin (a : Fin 3) : (∑ j : Fin 34, ((inputEquiv j).val a).val) = 35 := by
    simpa only [inputEquiv_apply] using congrFun inputExponentSums a
  simp only [hin, fun a => congrFun (rowExponentSums m) a]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  simpa only [div_eq_mul_inv, mul_comm] using
    (zpow_natCast_sub_natCast₀ (hs a) 35 (exponents m a)).symm

theorem minorMatrix_diagonal_det (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ)
    (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    (minorMatrix m (fun t => diagonalState s (h t))).det =
      (∏ a : Fin 3, s a ^ ((35 : ℤ) - (exponents m a : ℤ))) * (minorMatrix m h).det := by
  exact det_scale_of_entry_equality (minorMatrix m h)
    (minorMatrix m (fun t => diagonalState s (h t)))
    (fun i => (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹)
    (fun j => SamplingScaling.rowWeight s (inputEquiv j))
    (∏ a : Fin 3, s a ^ ((35 : ℤ) - (exponents m a : ℤ)))
    (minorMatrix_diagonal_entries m h s hs) (minorMatrix_weight_factor m s hs)

def Model.factor (c : Model) (x y z : ℝ) :=
  x^35*y^35*z^35 / (x^(exponents c 0)*y^(exponents c 1)*z^(exponents c 2))

theorem character (c : Model) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : Fin c.m → Gp) :
    (minorMatrix c (fun t => diagonalState ![x,y,z] (h t))).det =
        c.factor x y z * (minorMatrix c h).det := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  rw [minorMatrix_diagonal_det c h _ hs]
  have hq (i : Fin 3) :
      (![x,y,z] : Fin 3 → ℝ) i ^ ((35:ℤ) - (exponents c i : ℤ)) =
        (![x,y,z] : Fin 3 → ℝ) i ^ (35:ℕ) / (![x,y,z] : Fin 3 → ℝ) i ^ exponents c i :=
    zpow_natCast_sub_natCast₀ (hs i) 35 (exponents c i)
  simp only [hq,Fin.prod_univ_three,div_mul_div_comm]
  rfl


#print axioms minorMatrix_diagonal_entries
#print axioms minorMatrix_weight_factor
#print axioms minorMatrix_diagonal_det
#print axioms character
end PaperII.FChart
