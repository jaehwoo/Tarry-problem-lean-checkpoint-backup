import HNHeight
import HLBlocks
import HLScale
import HENumerator

namespace PaperII.Finite11
open PaperI
open PaperII.Finite78 (samples region costs exponent modelR BlockAgreement)

def outputSums (i : ℕ) (a : Fin 3) : ℕ :=
  ∑ j, (((fullRows i j).2).val a).val

/-- II1592–1632. Record the saved order and the residue up to sign. -/
structure CompleteMinor (i : ℕ) : Prop where
  size : Fintype.card Full = 363
  basis : Function.Bijective fullInput
  distinct : Function.Injective (fullRows i)
  available : ∀ j, (fullRows i j).1 < samples i
  used : ∀ t : Fin (samples i), ∃ j, (fullRows i j).1 = t.val
  output : outputSums i = sums i
  grades : ∀ d, multiplicity i (fun j => (fullRows i j).2) d =
    multiplicity i fullInput d
  exact : Finite78.LU.modResidue (rationalMinor i).det (residue i)
  nonsingular : (sampleMatrix i (modelR i)).det ≠ 0

theorem minor_of_residue (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22)
    (hd : Finite78.LU.modResidue (rationalMinor i).det (residue i)) : CompleteMinor i := by
  obtain ⟨hb,hdist,ha,hu,ho,hg⟩ := row_certificate i hi
  refine ⟨full_size,hb,hdist,ha,hu,ho,hg,hd,?_⟩
  rw [← det_cast]
  exact_mod_cast hd.1

theorem canonical_residue {i : ℕ} (h : CompleteMinor i) :
    let q := (rationalMinor i).det
    let r := (residue i : ZMod 1000033)
    IsUnit (q.den : ZMod 1000033) ∧ (q.num : ZMod 1000033) ≠ 0 ∧
      ((q.num : ZMod 1000033) = r * q.den ∨ (q.num : ZMod 1000033) = -(r * q.den)) :=
  ⟨h.exact.canonical.1,h.exact.num_ne_zero,h.exact.canonical.2⟩

/-- II1592–1632 on the five indicated model slices, before perturbation. -/
theorem same_blocks {i : ℕ} (hi : 1 ≤ i ∧ i ≤ 22)
    (h : CompleteMinor i) (g : ℕ → Fin 6 → ℝ)
    (ha : ∀ t < samples i, BlockAgreement i (g t) (modelR i t)) :
    (sampleMatrix i g).det = ((rationalMinor i).det : ℝ) ∧
    (sampleMatrix i g).det ≠ 0 := by
  rw [block_det i hi g (modelR i) ha,det_cast]
  exact ⟨rfl,h.nonsingular⟩

noncomputable def actualExponent (i : ℕ) (x y z : ℝ) : ℝ :=
  exponent 11 (samples i) (outputSums i) (costs i x y z)

theorem actual_eq (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    actualExponent i = price i := by
  have hr : outputSums i = sums i := rowExponentSums i hi
  unfold actualExponent price
  rw [hr]

theorem all_minima :
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧ actualExponent i x y z = p}
      1139 := by
  refine ⟨⟨19,by decide,by decide,0,1,0,case19.2.2.2.1,?_⟩,?_⟩
  · rw [actual_eq 19 (by decide)]
    exact case19.2.2.2.2.1
  · rintro p ⟨i,hi,hi',x,y,z,hd,hp⟩
    rw [actual_eq i ⟨hi,hi'⟩] at hp
    exact sharp_floor.2 ⟨i,hi,hi',x,y,z,hd,hp⟩

#print axioms minor_of_residue
#print axioms canonical_residue
#print axioms same_blocks
#print axioms actual_eq
#print axioms all_minima

theorem int_character_of_entries (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22)
    (A : List ℕ) (hM : checkMatrix i A = true)
    (hd : Finite78.LU.modResidue (rationalMinor i).det (residue i)) :
    ∃ z : ℤ, z ≠ 0 ∧ ((rationalMinor i).det : ℝ) * 6^3003 = z := by
  obtain ⟨z,hb⟩ := Finite9.clear_columns (n := 363) (s := 3003) (A := A)
    (M := rationalMinor i) (deg := fun j => totalDegree (inputIndex j).val)
    degree_sum (checked_entries hi hM)
  refine ⟨z,?_,?_⟩
  · have hn := mul_ne_zero hd.1
      (pow_ne_zero 3003 (by norm_num : (6:ℚ) ≠ 0))
    rw [hb] at hn
    exact_mod_cast hn
  · have hc := congrArg (Rat.cast : ℚ → ℝ) hb
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast] using hc

theorem half_loss_of_entries (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22)
    (A : List ℕ) (hM : checkMatrix i A = true)
    (hd : Finite78.LU.modResidue (rationalMinor i).det (residue i)) :
    1 ≤ (2:ℝ)^7800 * (|((rationalMinor i).det : ℝ)| / 2) := by
  obtain ⟨z,hn,hz⟩ := int_character_of_entries i hi A hM hd
  have hz' : (1:ℝ) ≤ |(z:ℝ)| := by
    have hh : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hn; omega
    exact_mod_cast hh
  have hnat : 2 * 6^3003 ≤ (2:ℕ)^7800 := by
    decide +kernel
  have hreal : 2 * (6:ℝ)^3003 ≤ (2:ℝ)^7800 := by exact_mod_cast hnat
  rw [← hz,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 6^3003)] at hz'
  refine hz'.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  convert mul_le_mul_of_nonneg_right hreal (abs_nonneg ((rationalMinor i).det : ℝ)) using 1
  ring

#print axioms int_character_of_entries
#print axioms half_loss_of_entries
end PaperII.Finite11
