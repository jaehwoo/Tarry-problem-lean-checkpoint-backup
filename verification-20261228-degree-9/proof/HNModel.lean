import HEModel
import HNFast
import HNPackDigits
import HNRowBasis

namespace PaperII.Finite9
open PaperI
open PaperII.Finite78 (rationalEntry modelQ model modelR allLt_iff coords coord_bound5 samples_le model_eq)

noncomputable def topQ (i : ℕ) : Matrix (Fin 55) (Fin 55) ℚ :=
  fun r j => rationalEntry (modelQ (model i) (literalRows i r).1)
    (literalRows i r).2 (inputIndex j)

noncomputable def rationalMinor (i : ℕ) : Matrix Full Full ℚ :=
  fun r j => rationalEntry (modelQ (model i) (fullRows i r).1)
    (fullRows i r).2 (fullInput j)

noncomputable def sampleMatrix (i : ℕ) (g : ℕ → Fin 6 → ℝ) : Matrix Full Full ℝ :=
  fun r j => SamplingScaling.entry 9 (SamplingScaling.sourceShift (g (fullRows i r).1))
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
    (r j : Fin 55) :
    topQ i r j * 6^(9) =
      ((Finite78.LU.mat A : Matrix (Fin 55) (Fin 55) ℕ) r j : ℚ) := by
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
    (literalRows i r).2 (inputIndex j) (by decide : 9 ≤ 9)
    (coord_bound5 _ (lt_of_lt_of_le (sample_lt i hi r) (samples_le hi)))
  rw [model_eq,input_degree] at hs
  exact hs.trans (congrArg Nat.cast hr.symm)

theorem degree_sum : (∑ _ : Fin 55, (9:ℕ)) = 495 := by simp

theorem checked_det {i : ℕ} {A : List ℕ} {r : ℕ}
    (hi : 1 ≤ i ∧ i ≤ 22) (hc : checkMatrix i A = true)
    (hd : Finite78.LU.Verified 55 A 495 r) :
    Finite78.LU.modResidue (topQ i).det r :=
  Finite78.LU.link hd degree_sum (checked_entries hi hc)

#print axioms det_cast
#print axioms checked_entries
#print axioms degree_sum
#print axioms checked_det
end PaperII.Finite9
