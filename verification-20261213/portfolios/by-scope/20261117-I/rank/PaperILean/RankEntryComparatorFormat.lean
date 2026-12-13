import PaperILean.RankEntryAxisFormat
import PaperILean.OriginalStoppedProfileDefinability

/-! Exact complete-state relations for the stopped parent and its internal
enlarged-window comparator. All physical coordinates participate in the
distance and remain parameters during coefficient-wise selection. -/

noncomputable section
namespace PaperI.RankEntrySelection

open Set FirstOrder FullParentCore
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α : Type} [Finite α]

theorem actualAugmentedStop_definable {k : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (S : AugmentedCoordinateIndex k → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring
      {v : α → ℝ | AugmentedTranslationStopped P
        ((augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (S i)))} := by
  let K : StoppedStateVariable k → MvPolynomial α ℝ :=
    Sum.elim (fun _ => MvPolynomial.C P) S
  have hk := polynomialMap_preimage_definable K (stoppedStateFamily_definable k)
  convert hk using 1
  ext v
  have hParam : MvPolynomial.eval v (K (Sum.inl ())) = P := MvPolynomial.eval_C _
  have hCoords : (fun i => MvPolynomial.eval v (K (Sum.inr i))) =
      fun i => MvPolynomial.eval v (S i) := rfl
  change _ ↔ (fun i => MvPolynomial.eval v (K i)) ∈ stoppedStateFamily k
  simp only [stoppedStateFamily, mem_setOf_eq, hParam, hCoords, hP, true_and]

theorem actualAugmentedRankFour_definable {k : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (T : AugmentedCoordinateIndex k → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring
      {v : α → ℝ |
        let V := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (T i))
        AugmentedTranslationStopped P V ∧ (augmentedOrbitMatrix k V).rank = 4} := by
  let K : StoppedStateVariable k → MvPolynomial α ℝ :=
    Sum.elim (fun _ => MvPolynomial.C P) T
  have hk := polynomialMap_preimage_definable K (originalStoppedRankFourFamily_definable k)
  convert hk using 1
  ext v
  have hParam : MvPolynomial.eval v (K (Sum.inl ())) = P := MvPolynomial.eval_C _
  have hCoords : (fun i => MvPolynomial.eval v (K (Sum.inr i))) =
      fun i => MvPolynomial.eval v (T i) := rfl
  change _ ↔ (fun i => MvPolynomial.eval v (K i)) ∈ originalStoppedRankFourFamily k
  simp only [originalStoppedRankFourFamily, mem_setOf_eq, hParam, hCoords, hP, true_and]

theorem actualAugmentedProximity_definable {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (S T : AugmentedCoordinateIndex k → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring
      {v : α → ℝ |
        let X := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (S i))
        let Y := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (T i))
        augmentedStateNorm (X-Y) < ε} := by
  let p : MvPolynomial α ℝ := ∑ i, (S i - T i)^2
  convert realPolynomial_lt_definable p (MvPolynomial.C (ε^2)) using 1
  ext v
  let X := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (S i))
  let Y := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (T i))
  have hsq :
      augmentedStateNorm (X-Y)^2 = MvPolynomial.eval v p := by
    simp only [augmentedStateNorm, coordinateL2Norm_sq, map_sub, X, Y,
      LinearEquiv.apply_symm_apply, Pi.sub_apply, p, MvPolynomial.eval_sum, map_pow]
  change augmentedStateNorm (X-Y) < ε ↔ MvPolynomial.eval v p < MvPolynomial.eval v (MvPolynomial.C (ε^2))
  rw [MvPolynomial.eval_C, ← hsq]
  exact (sq_lt_sq₀ (augmentedStateNorm_nonneg _) hε.le).symm

theorem actualAugmentedComparison_definable {k : ℕ} {P ε : ℝ} (hP : 2 ≤ P) (hε : 0 < ε)
    (S T : AugmentedCoordinateIndex k → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring
      {v : α → ℝ |
        let X := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (S i))
        let Y := (augmentedStateCoordinates k).symm (fun i => MvPolynomial.eval v (T i))
        AugmentedTranslationStopped P X ∧ AugmentedTranslationStopped (2*P) Y ∧
          (augmentedOrbitMatrix k Y).rank = 4 ∧ augmentedStateNorm (X-Y) < ε} := by
  have hs := actualAugmentedStop_definable hP S
  have ht := actualAugmentedRankFour_definable (show 2 ≤ 2*P by linarith) T
  have hd := actualAugmentedProximity_definable hε S T
  convert hs.inter (ht.inter hd) using 1
  ext v
  simp only [mem_inter_iff, mem_setOf_eq]
  tauto

end PaperI.RankEntrySelection
