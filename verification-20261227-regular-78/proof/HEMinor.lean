import HEModel
import HEBlocks
import HEScale

namespace PaperII.Finite78
open PaperI

/-! The complete row list is taken from the fixed supplementary certificates.
Both assertions below use its actual sums and the same sample count. -/

def outputSums (k i : ℕ) (a : Fin 3) : ℕ :=
  ∑ j, (((literalRows k i j).2).val a).val

/-- II1468–1473(i). Covers the saved order, including the printed sign convention. -/
structure CompleteMinor (k i : ℕ) : Prop where
  size : size78 k = dimension k
  basis : Function.Bijective (inputIndex k)
  distinct : Function.Injective (literalRows k i)
  available : ∀ j, (literalRows k i j).1 < samples i
  used : ∀ t : Fin (samples i), ∃ j, (literalRows k i j).1 = t.val
  output : outputSums k i = sums k i
  grades : ∀ d, multiplicity i (fun j => (literalRows k i j).2) d =
    multiplicity i (inputIndex k) d
  exact : LU.modResidue (rationalMinor k i).det (residue k i)
  nonsingular : (sampleMatrix k i (modelR i)).det ≠ 0

theorem minor_of_residue (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (hd : LU.modResidue (rationalMinor k i).det (residue k i)) : CompleteMinor k i := by
  obtain ⟨hb,hdist,ha,hu,ho,hg⟩ := row_certificate k i hk hi
  refine ⟨size78_dimension k hk,hb,hdist,ha,hu,ho,hg,hd,?_⟩
  rw [← det_cast]
  exact_mod_cast hd.1

theorem canonical_residue {k i : ℕ} (h : CompleteMinor k i) :
    let q := (rationalMinor k i).det
    let r := (residue k i : ZMod 1000033)
    IsUnit (q.den : ZMod 1000033) ∧ (q.num : ZMod 1000033) ≠ 0 ∧
      ((q.num : ZMod 1000033) = r * q.den ∨ (q.num : ZMod 1000033) = -(r * q.den)) :=
  ⟨h.exact.canonical.1,h.exact.num_ne_zero,h.exact.canonical.2⟩

/-- II1477 on the five indicated model slices, before perturbation. -/
theorem same_blocks {k i : ℕ} (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (h : CompleteMinor k i) (g : ℕ → Fin 6 → ℝ)
    (ha : ∀ t < samples i, BlockAgreement i (g t) (modelR i t)) :
    (sampleMatrix k i g).det = ((rationalMinor k i).det : ℝ) ∧
    (sampleMatrix k i g).det ≠ 0 := by
  rw [block_det k i hk hi g (modelR i) ha,det_cast]
  exact ⟨rfl,h.nonsingular⟩

noncomputable def actualExponent (k i : ℕ) (x y z : ℝ) : ℝ :=
  exponent k (samples i) (outputSums k i) (costs i x y z)

theorem actual_eq (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    actualExponent k i = price k i := by
  have hr : outputSums k i = sums k i := rowExponentSums k i hk hi
  unfold actualExponent price
  rw [hr]

theorem all_minima (k : ℕ) (hk : k = 7 ∨ k = 8) :
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧ actualExponent k i x y z = p}
      (sharpFloor k : ℝ) := by
  convert sharp_floor hk using 1
  ext p
  constructor <;> rintro ⟨i,hi,hi',h⟩ <;> refine ⟨i,hi,hi',?_⟩
  · rwa [actual_eq _ _ hk ⟨hi,hi'⟩] at h
  · rwa [actual_eq _ _ hk ⟨hi,hi'⟩]

#print axioms minor_of_residue
#print axioms canonical_residue
#print axioms same_blocks
#print axioms actual_eq
#print axioms all_minima
end PaperII.Finite78

