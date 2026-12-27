import HNAll
import HNBlocks
import HNScale
import HENumerator

namespace PaperII.Finite9
open PaperI
open PaperII.Finite78 (samples region costs exponent modelR BlockAgreement)

def outputSums (i : ℕ) (a : Fin 3) : ℕ :=
  ∑ j, (((fullRows i j).2).val a).val

/-- II1578–1590. Covers the saved order, including the printed sign convention. -/
structure CompleteMinor (i : ℕ) : Prop where
  size : Fintype.card Full = 219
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

/-- II1578–1590 on the five indicated model slices, before perturbation. -/
theorem same_blocks {i : ℕ} (hi : 1 ≤ i ∧ i ≤ 22)
    (h : CompleteMinor i) (g : ℕ → Fin 6 → ℝ)
    (ha : ∀ t < samples i, BlockAgreement i (g t) (modelR i t)) :
    (sampleMatrix i g).det = ((rationalMinor i).det : ℝ) ∧
    (sampleMatrix i g).det ≠ 0 := by
  rw [block_det i hi g (modelR i) ha,det_cast]
  exact ⟨rfl,h.nonsingular⟩

noncomputable def actualExponent (i : ℕ) (x y z : ℝ) : ℝ :=
  exponent 9 (samples i) (outputSums i) (costs i x y z)

theorem actual_eq (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    actualExponent i = price i := by
  have hr : outputSums i = sums i := rowExponentSums i hi
  unfold actualExponent price
  rw [hr]

theorem all_minima :
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧ actualExponent i x y z = p}
      518 := by
  refine ⟨⟨20,by decide,by decide,1,0,1,case20.2.2.2.1,?_⟩,?_⟩
  · rw [actual_eq 20 (by decide)]
    exact case20.2.2.2.2.1
  · rintro p ⟨i,hi,hi',x,y,z,hd,hp⟩
    rw [actual_eq i ⟨hi,hi'⟩] at hp
    exact sharp_floor.2 ⟨i,hi,hi',x,y,z,hd,hp⟩

theorem complete_minor (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) : CompleteMinor i :=
  minor_of_residue i hi (all_det i hi)

theorem exact_complete_regular_minors :
    (∀ i, 1 ≤ i → i ≤ 22 → CompleteMinor i ∧
      IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ actualExponent i x y z = p}
        (minimumTail i : ℝ) ∧ (minimumTail i = 518 ↔ i = 20)) ∧
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧
      actualExponent i x y z = p} 518 ∧
    region 20 1 0 1 ∧ actualExponent 20 1 0 1 = 518 := by
  refine ⟨?_,all_minima,case20.2.2.2.1,?_⟩
  · intro i hi hi'
    have hm := complete_minor i ⟨hi,hi'⟩
    exact ⟨hm,minima_of_data hi hi' rfl hm.output,(minimum_case hi hi').2⟩
  · rw [actual_eq 20 (by decide)]
    exact case20.2.2.2.2.1

#print axioms minor_of_residue
#print axioms canonical_residue
#print axioms same_blocks
#print axioms actual_eq
#print axioms all_minima
#print axioms complete_minor
#print axioms exact_complete_regular_minors
end PaperII.Finite9
