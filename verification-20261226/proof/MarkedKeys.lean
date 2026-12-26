import FullDomains
import SeedSelect
import ThinSourceNormalizer

/-! I917, I924. The active set is defined before choosing the representative.
The original index, including repeated frames, and its whole-box color
determine one measurable choice of the relative frame and model gamma. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set BoundedCharacteristic ThinSource CommonNullAssignment FixedDRelativeStage
open scoped Matrix Matrix.L2OpNorm

variable {k n : ℕ} (S : Palette k n)

def keyActive (c : Fin S.u → Option (Fin S.v)) (p : Params k) (f : Frame) : Prop :=
  ∃ (r : Frame) (γ : ℝ), ‖r‖ ≤ seedHeight (seedAt p) ∧
    marked S c p (originalUpperAffineComp f r) γ

variable {ι : Type} (fixed : ι → Frame)

structure KeySelection where
  r : (Fin S.u → Option (Fin S.v)) → Params k → ι → Frame
  gamma : (Fin S.u → Option (Fin S.v)) → Params k → ι → ℝ
  rep : (Fin S.u → Option (Fin S.v)) → Params k → ι → Plane
  active_borel : ∀ c i, MeasurableSet {p | keyActive S c p (fixed i)}
  r_measurable : ∀ c i, Measurable (fun p => r c p i)
  gamma_measurable : ∀ c i, Measurable (fun p => gamma c p i)
  rep_measurable : ∀ c i, Measurable (fun p => rep c p i)
  rep_eq : ∀ c p i, rep c p i = tangentPoint (originalUpperAffineComp (fixed i) (r c p i))
  selected : ∀ c p i, keyActive S c p (fixed i) →
    ‖r c p i‖ ≤ seedHeight (seedAt p) ∧
    marked S c p (originalUpperAffineComp (fixed i) (r c p i)) (gamma c p i)

theorem marked_keys (hQE : PublishedRealSemialgebraicity)
    (hPlain : PublishedSemialgebraicHardtTriviality) :
    Nonempty (KeySelection S fixed) := by
  let j : NullScalarParameters k Aux := .inr (.inl (.inl (.inr (.inl 0))))
  have chooseAt (c : Fin S.u → Option (Fin S.v)) (i : ι) :=
    seed_select hQE hPlain (records S c) (records_definable S c) j (fixed i)
  choose r γ hr hγ hm using fun c i => (chooseAt c i).2
  exact ⟨⟨fun c p i => r c i p,fun c p i => γ c i p,
    fun c p i => tangentPoint (originalUpperAffineComp (fixed i) (r c i p)),
    fun c i => (chooseAt c i).1,hr,hγ,fun c i => seed_rep (fixed i) (hr c i),
    fun _ _ _ => rfl,fun c p i => hm c i p⟩⟩

namespace KeySelection
variable {S fixed} (X : KeySelection S fixed) (c : Fin S.u → Option (Fin S.v)) (p : Params k)
    (i : ι) (ha : keyActive S c p (fixed i))

include ha in
theorem center : X.rep c p i ∈ centers S c p := by
  rw [X.rep_eq]
  exact ⟨_,_,(X.selected c p i ha).2,rfl,rfl⟩

include ha in
theorem tag :
    tagFrame (S.data (p ∘ Sum.inl)) c (X.rep c p i) =
      originalUpperAffineComp (fixed i) (X.r c p i) :=
  tagFrame_eq (X.selected c p i ha).2.2.2.1 (X.rep_eq c p i).symm

include ha in
theorem normalize {P : ℝ} {L : ℕ} (hP : 2 ≤ P) (hH : seedHeight (seedAt p) = P^L) :
    let g := tagFrame (S.data (p ∘ Sum.inl)) c (X.rep c p i)
    let R := originalAffineHomogeneousMatrix (X.r c p i)
    (∀ j, |originalUpperRelativeFrame (fixed i) g j| ≤ P^L) ∧
    (IsUnit (originalAffineHomogeneousMatrix (fixed i)).det ∧ IsUnit R.det) ∧
    (‖R‖ ≤ P^(7+L*3) ∧ ‖R⁻¹‖ ≤ P^(7+L*3)) ∧
    originalAffineHomogeneousMatrix g = originalAffineHomogeneousMatrix (fixed i) * R := by
  intro g R
  have he : originalUpperRelativeFrame (fixed i) g = X.r c p i := by
    unfold g originalUpperRelativeFrame
    rw [X.tag c p i ha,← originalUpperAffineComp_assoc,(originalUpperAffineComp_inv (fixed i)).1]
    ext j
    fin_cases j <;> simp [originalUpperAffineComp]
  have hr := (X.selected c p i ha).1
  rw [hH] at hr
  have hu : ‖originalUpperRelativeFrame (fixed i) g‖ ≤ P^L := by
    rw [he]
    exact hr
  have h := null_normalizer (fixed i) g hP hu
  rw [he] at h
  rw [he]
  exact h

end KeySelection

#print axioms marked_keys
#print axioms KeySelection.normalize
end PaperI.FullParentCore.Planar
