import PaperILean.OriginalGaussRQCommonAtlas

/-! A single joint semialgebraic comparator family. All numerical stops
are parameters in its fibers and do not change the catalogue format. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussRQModelFamily (k : ℕ) := Set ((GaussCutPhaseParam k ⊕ MonomialIndex k) → ℝ)

abbrev gaussModelsAt {k : ℕ} (family : GaussRQModelFamily k) (p : GaussCutPhaseParam k → ℝ) :
    Set (CoefficientSpace k) := projectionFiber family p

private def familyCutLift (k : ℕ) : OriginalGaussLiftCoordinates k → GaussCutWitnessCoords k :=
  Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl) (.inr ∘ .inr ∘ .inl)) (.inr ∘ .inr ∘ .inr)

private def familyCutRQ (k : ℕ) : GaussRQLiftInput k → GaussCutWitnessCoords k :=
  Sum.elim (familyCutLift k) (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inr)

private def familyCutWidths (k : ℕ) : GaussWindowSize → GaussCutWitnessCoords k := .inl ∘ .inl ∘ .inl ∘ .inr

private def familyCutFrame (k : ℕ) : (OriginalGaussLiftCoordinates k ⊕ Fin 6) → GaussCutWitnessCoords k :=
  Sum.elim (familyCutLift k) (.inr ∘ .inl ∘ .inr)

private def familyCutCoefficient (k : ℕ) : ((MonomialIndex k ⊕ Fin 6) ⊕ MonomialIndex k) → GaussCutWitnessCoords k :=
  Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl) (.inr ∘ .inl ∘ .inr)) (.inr ∘ .inl ∘ .inl)

def gaussFamilyCutWitness (k n : ℕ) (family : GaussRQModelFamily k) : Set (GaussCutWitnessCoords k → ℝ) :=
  {x | x ∈ gaussActualCutWitness k n (gaussModelsAt family (x ∘ Sum.inl))}

theorem gauss_family_cutWitness_definable (k n : ℕ) (family : GaussRQModelFamily k)
    (hf : (univ : Set ℝ).Definable Language.ring family) :
    (univ : Set ℝ).Definable Language.ring (gaussFamilyCutWitness k n family) := by
  let j : GaussCutPhaseParam k ⊕ MonomialIndex k → GaussCutWitnessCoords k ⊕ MonomialIndex k :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let C := {x : (GaussCutWitnessCoords k ⊕ MonomialIndex k) → ℝ | x ∘ j ∈ family}
  have hC : (univ : Set ℝ).Definable Language.ring C := hf.preimage_comp j
  have hInner := gauss_joint_admissible_projection_definable (n := n) false
    (familyCutWidths k) (familyCutRQ k) C hC
  have h := ((originalGauss_joint_lift_frame_definable k n).preimage_comp (familyCutFrame k)).inter
    (((originalGauss_joint_coefficient_pullback_definable k).preimage_comp (familyCutCoefficient k)).inter hInner)
  convert h using 1
  ext x
  have he (M : CoefficientSpace k) : Sum.elim x M ∘ j = Sum.elim (x ∘ Sum.inl) M := by
    ext i
    cases i <;> rfl
  change (_ ∧ _ ∧ ∃ M ∈ projectionFiber family (x ∘ Sum.inl), _) ↔ (_ ∧ _ ∧ ∃ M, Sum.elim x M ∈ C ∧ _)
  simp only [C,mem_setOf_eq,he]
  rfl

theorem gauss_family_cutWitness_exact {k n : ℕ} (F J : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ)
    (r R ρ T δ : ℝ) (family : GaussRQModelFamily k) (a w : OriginalGaussPlane) (g : Fin 6 → ℝ)
    (hd : ∀ i, 0 < d i) (hδ : 0 < δ) (hgaps : OriginalGaussWindowMargins s δ) :
    let p := gaussCutPhaseParams F q B s d r R ρ T
    Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ gaussFamilyCutWitness k n family ↔
    g = originalGaussLiftFrame (n := n) F a w ∧ J = originalUpperCoefficientPullback F g ∧
      gaussOriginalInner F n q B d s (gaussModelsAt family p) a w :=
  gauss_actual_cutWitness_exact F J q B s d r R ρ T δ (gaussModelsAt family (gaussCutPhaseParams F q B s d r R ρ T))
    a w g hd hδ hgaps

private def familyOuterRQ (k : ℕ) : GaussRQLiftInput k → OriginalGaussCutVariables (GaussCutPhaseParam k) :=
  Sum.elim
    (Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl) (.inl ∘ .inr)) .inr)
    (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl ∘ .inr)

private def familyOuterWidths (k : ℕ) : GaussWindowSize → OriginalGaussCutVariables (GaussCutPhaseParam k) :=
  .inl ∘ .inl ∘ .inl ∘ .inr

def gaussFamilyJointOuter (k n : ℕ) (family : GaussRQModelFamily k) :
    Set (OriginalGaussCutVariables (GaussCutPhaseParam k) → ℝ) :=
  {x | x ∈ gaussJointOriginalOuter k n (gaussModelsAt family (x ∘ Sum.inl ∘ Sum.inl))}

theorem gauss_family_jointOuter_definable {k n : ℕ} (family : GaussRQModelFamily k)
    (hf : (univ : Set ℝ).Definable Language.ring family) :
    (univ : Set ℝ).Definable Language.ring (gaussFamilyJointOuter k n family) := by
  let j : GaussCutPhaseParam k ⊕ MonomialIndex k → OriginalGaussCutVariables (GaussCutPhaseParam k) ⊕ MonomialIndex k :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  let C := {x | x ∘ j ∈ family}
  have hC : (univ : Set ℝ).Definable Language.ring C := hf.preimage_comp j
  have h := gauss_joint_admissible_projection_definable (n := n) true (familyOuterWidths k) (familyOuterRQ k) C hC
  convert h using 1
  ext x
  have he (M : CoefficientSpace k) : Sum.elim x M ∘ j = Sum.elim (x ∘ Sum.inl ∘ Sum.inl) M := by
    ext i
    cases i <;> rfl
  change (∃ M ∈ projectionFiber family (x ∘ Sum.inl ∘ Sum.inl), _) ↔ (∃ M, Sum.elim x M ∈ C ∧ _)
  simp only [C,mem_setOf_eq,he]
  rfl

def gaussFamilyRelevantCut (k n : ℕ) (cut : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ))
    (family : GaussRQModelFamily k) : Set (OriginalGaussCutVariables (GaussCutPhaseParam k) → ℝ) :=
  originalGaussJointRelevantCutRelation (k := k) n (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2)
    cut (gaussFamilyCutWitness k n family) ∩ gaussActualTargetRegular k n

theorem gauss_family_relevantCut_definable (k n : ℕ)
    (cut : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ)) (family : GaussRQModelFamily k)
    (hc : (univ : Set ℝ).Definable Language.ring cut)
    (hM : (univ : Set ℝ).Definable Language.ring family) :
    (univ : Set ℝ).Definable Language.ring (gaussFamilyRelevantCut k n cut family) :=
  (originalGaussJointRelevantCutRelation_definable _ _ _ _ _ hc (gauss_family_cutWitness_definable k n family hM)).inter
    (gauss_actualTargetRegular_definable k n)

end PaperI
