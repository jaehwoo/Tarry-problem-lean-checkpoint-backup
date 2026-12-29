import HEModel
import HLFast
import HLPackDigits
import HLRowBasis

namespace PaperII.Finite11
open PaperI
open PaperII.Finite78 (rationalEntry modelQ model modelR allLt_iff coords coord_bound5 samples_le model_eq)

noncomputable def rationalMinor (i : ℕ) : Matrix (Fin 363) (Fin 363) ℚ :=
  fun r j => rationalEntry (modelQ (model i) (fullRows i r).1)
    (fullRows i r).2 (fullInput j)

noncomputable def sampleMatrix (i : ℕ) (g : ℕ → Fin 6 → ℝ) : Matrix (Fin 363) (Fin 363) ℝ :=
  fun r j => SamplingScaling.entry 11 (SamplingScaling.sourceShift (g (fullRows i r).1))
    (SamplingScaling.sourceLinear (g (fullRows i r).1)) (fullRows i r).2 (fullInput j)

theorem det_cast (i : ℕ) :
    ((rationalMinor i).det : ℝ) = (sampleMatrix i (modelR i)).det := by
  change (Rat.castHom ℝ) (rationalMinor i).det = _
  rw [RingHom.map_det]
  congr 1
  ext r j
  exact Finite78.rationalEntry_cast_entry _ _ _

theorem checked_entries {i : ℕ} {A : List ℕ}
    (hi : 1 ≤ i ∧ i ≤ 22) (hc : checkMatrix i A = true)
    (r j : (Fin 363)) :
    rationalMinor i r j * 6^(totalDegree (inputIndex j).val) =
      ((Finite78.LU.mat A : Matrix ((Fin 363)) ((Fin 363)) ℕ) r j : ℚ) := by
  have hc' := (allLt_iff _ _).mp hc j.val j.isLt
  have hr := (allLt_iff _ _).mp hc' r.val r.isLt
  dsimp only at hr
  rw [beq_iff_eq,rawInput_eq j] at hr
  have he := rawRow_eq i r
  have ht := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  dsimp only at ht hv
  rw [ht,hv] at hr
  have hs := Pack.scaled_entry (coords (model i) (literalRows i r).1)
    (literalRows i r).2 (inputIndex j) (by decide : 11 ≤ 11)
    (coord_bound5 _ (lt_of_lt_of_le (sample_lt i hi r) (samples_le hi)))
  rw [model_eq] at hs
  exact hs.trans (congrArg Nat.cast hr.symm)

theorem degree_sum : (∑ j : (Fin 363), totalDegree (inputIndex j).val) = 3003 := by decide +kernel

#print axioms det_cast
#print axioms checked_entries
#print axioms degree_sum
end PaperII.Finite11
