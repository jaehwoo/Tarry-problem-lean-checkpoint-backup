import HEPackDigits
import HESplit
import HEBlockDefs
import HENumerator

namespace PaperII.Finite78
open PaperI

/-- I1675–1679, ordered as xy,xz,x0,yz,y0,z0. -/
def modelQ (m : Model78) (t : ℚ) : Fin 6 → ℚ :=
  match m with
  | .L => ![t,t^2/2,0,t,0,0]
  | .Q => ![t,t^2/2,t^3/6,t,t^2/2,t]
  | .P => ![0,0,0,t,t^2/2,t]
  | .M => ![0,0,t,t,0,0]
  | .R => ![0,0,t,t,t^2/2,t]
  | .Mf => ![t,0,0,0,0,t]
  | .Pf => ![0,t,t^2/2,0,0,t]
  | .Pa => ![2*t,0,t^2,0,t,0]
  | .Me => ![0,t,0,0,t,0]
  | .Le => ![t,t^2/2,t^2/2,t,t,0]

theorem model_eq (m : Model78) (t : ℕ) :
    SVChart.unscale (coords m t) = modelQ m t := by
  funext a
  cases m <;> fin_cases a <;> norm_num [SVChart.unscale,coords,modelQ] <;> ring

theorem coord_bound5 (m : Model78) {t : ℕ} (ht : t < 5) :
    ∀ a, coords m t a ≤ 100 := by
  have h : ∀ j : Fin 5, ∀ a, coords m j.val a ≤ 100 := by cases m <;> decide +kernel
  exact h ⟨t,ht⟩

theorem samples_le {i : ℕ} (hi : 1 ≤ i ∧ i ≤ 22) : samples i ≤ 5 := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;> decide

def degree (k : ℕ) (j : Fin (size78 k)) := totalDegree (inputIndex k j).val

theorem degree_sum (k : ℕ) (hk : k = 7 ∨ k = 8) : ∑ j, degree k j = 3 * chi k := by
  simp only [degree,totalDegree,Fin.sum_univ_three,Finset.sum_add_distrib]
  have h := inputExponentSums k hk
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [h0,h1,h2]
  omega

noncomputable def rationalMinor (k i : ℕ) : Matrix (Fin (size78 k)) (Fin (size78 k)) ℚ :=
  fun r j => rationalEntry (modelQ (model i) (literalRows k i r).1)
    (literalRows k i r).2 (inputIndex k j)

noncomputable def modelR (i t : ℕ) (a : Fin 6) : ℝ := (modelQ (model i) t a : ℝ)

theorem det_cast (k i : ℕ) :
    ((rationalMinor k i).det : ℝ) = (sampleMatrix k i (modelR i)).det := by
  change (Rat.castHom ℝ) (rationalMinor k i).det = _
  rw [RingHom.map_det]
  congr 1
  ext r j
  exact rationalEntry_cast_entry _ _ _

theorem checked_entries {k i : ℕ} {A : List ℕ}
    (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) (hc : checkMatrix k i A = true)
    (r j : Fin (size78 k)) :
    rationalMinor k i r j * 6^(degree k j) =
      ((LU.mat A : Matrix (Fin (size78 k)) (Fin (size78 k)) ℕ) r j : ℚ) := by
  have hc' := (allLt_iff _ _).mp hc j.val j.isLt
  have hr := (allLt_iff _ _).mp hc' r.val r.isLt
  dsimp only at hr
  rw [beq_iff_eq,rawInput_eq k j] at hr
  have he := rawRow_eq k i r
  have ht := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  dsimp only at ht hv
  rw [ht,hv] at hr
  have hs := Pack.scaled_entry (coords (model i) (literalRows k i r).1)
    (literalRows k i r).2 (inputIndex k j) (by omega : k ≤ 8)
    (coord_bound5 _ (lt_of_lt_of_le (sample_lt k i hk hi r) (samples_le hi)))
  rw [model_eq] at hs
  exact hs.trans (congrArg Nat.cast hr.symm)

theorem checked_det {k i : ℕ} {A : List ℕ}
    (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) (hc : checkMatrix k i A = true)
    (hd : LU.Verified (size78 k) A (3*chi k) (residue k i)) :
    LU.modResidue (rationalMinor k i).det (residue k i) :=
  LU.link hd (degree_sum k hk) (checked_entries hk hi hc)

#print axioms model_eq
#print axioms coord_bound5
#print axioms samples_le
#print axioms degree_sum
#print axioms det_cast
#print axioms checked_entries
#print axioms checked_det
end PaperII.Finite78

