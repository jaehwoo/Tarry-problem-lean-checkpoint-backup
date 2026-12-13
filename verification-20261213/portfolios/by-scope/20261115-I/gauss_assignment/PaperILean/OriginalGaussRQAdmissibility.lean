import PaperILean.OriginalGaussRQWindow

/-! Joint membership in the actual Gauss window and its fixed compact
comparator family. Projection is taken only after the same lifted root
has been used for the normalized coefficient and physical readouts. -/

noncomputable section
namespace PaperI
open FirstOrder Set Filter
open scoped Matrix Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussWindowLiftInput (k : ℕ) := GaussRQLiftInput k ⊕ (MonomialIndex k ⊕ GaussWindowSize)

def gaussRQPivotsAt {k : ℕ} (n : ℕ) (x : GaussRQLiftInput k → ℝ) : Fin 3 → ℝ :=
  let F := gaussRQLiftPhase x
  let a := gaussRQLiftPoint x
  let w := gaussRQLiftRoot x
  let y : PhysicalSpace := ![w 0,w 1,a 1]
  let G := originalNormalPhase F n
  ![originalNormalPhase F (n+1) y, originalGaussNormalHessian G y ![1,0] ![1,0],
      originalGaussReadoutHessianDet G y]

def gaussWindowReadout {k : ℕ} (n : ℕ) (x : GaussWindowLiftInput k → ℝ) :
    GaussWindowActualVariables k → ℝ :=
  Sum.elim (Sum.elim
    (Sum.elim (augmentedStateCoordinates k (gaussRQStateAt n (x ∘ Sum.inl)))
      (gaussRQPivotsAt n (x ∘ Sum.inl)))
    (x ∘ Sum.inr ∘ Sum.inl)) (x ∘ Sum.inr ∘ Sum.inr)

theorem gauss_windowReadout_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring
      (selectedFunctionGraph univ (gaussWindowReadout (k := k) n)) := by
  have hS := gauss_selectedGraph_precompose_coordinates
    (Sum.inl : GaussRQLiftInput k → GaussWindowLiftInput k) _ (gauss_rq_augmented_state_definable k n)
  have hp := gauss_selectedGraph_precompose_coordinates
    (Sum.inl ∘ Sum.inl : OriginalGaussLiftCoordinates k → GaussWindowLiftInput k)
    _ (originalGauss_joint_lift_pivots_definable k n)
  have hM := gauss_selectedGraph_coordinates
    (Sum.inr ∘ Sum.inl : MonomialIndex k → GaussWindowLiftInput k)
  have hW := gauss_selectedGraph_coordinates
    (Sum.inr ∘ Sum.inr : GaussWindowSize → GaussWindowLiftInput k)
  exact cad_selectedGraph_pair (cad_selectedGraph_pair (cad_selectedGraph_pair hS hp) hM) hW

def gaussRQAdmissibilityWithModel (k n : ℕ) (strict : Bool) :
    Set (GaussWindowLiftInput k → ℝ) :=
  {x | (x ∘ Sum.inl ∘ Sum.inl) ∈ originalGaussJointRegularRelation k n ∧
    gauss_windowTests strict (gaussWindowReadout n x)}

theorem gauss_rq_admissibility_withModel_definable (k n : ℕ) (strict : Bool) :
    (univ : Set ℝ).Definable Language.ring (gaussRQAdmissibilityWithModel k n strict) := by
  have hW := cad_selectedGraph_preimage (gauss_windowReadout_definable k n)
    (gauss_windowTests_definable k strict)
  simpa only [gaussRQAdmissibilityWithModel,mem_univ,true_and] using
    ((originalGaussJointRegularRelation_definable k n).preimage_comp
      (Sum.inl ∘ Sum.inl : OriginalGaussLiftCoordinates k → GaussWindowLiftInput k)).inter hW

def gaussRQWindowCoordinates (strict : Bool) (s : OriginalGaussWindowBounds)
    (d : Fin 3 → ℝ) (det : ℝ) : GaussWindowSize → ℝ :=
  if strict then Sum.elim
    ![s.outerNorm,s.defectOut,s.positionOut,s.matrixOut,s.shapeOutMin,s.shapeOutMax,s.stopOut,det]
    (Sum.elim d (Sum.elim ![s.normalOut,s.curvatureOut,s.detOut]
      ![s.normalOutMax,s.curvatureOutMax,s.detOutMax]))
  else Sum.elim
    ![s.launchNorm,s.defectIn,s.positionIn,s.matrixIn,s.shapeInMin,s.shapeInMax,s.stopIn,det]
    (Sum.elim d (Sum.elim ![s.normalIn,s.curvatureIn,s.detIn]
      ![s.normalInMax,s.curvatureInMax,s.detInMax]))

def gaussWindowActualCoordinates {k : ℕ} (S : AugmentedState k) (q : Fin 3 → ℝ)
    (M : CoefficientSpace k) (w : GaussWindowSize → ℝ) : GaussWindowActualVariables k → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (augmentedStateCoordinates k S) q) M) w

theorem gauss_rq_windowTests_inner_iff {k : ℕ} (s : OriginalGaussWindowBounds)
    (S : AugmentedState k) (B : PositiveFrame) (e d : Fin 3 → ℝ) (M : CoefficientSpace k)
    (a b c det : ℝ) (hB : B.val = S.2.2) (he : HasFrameSingularValues B e)
    (h₀ : e 0 ≤ e 1) (h₁ : e 1 ≤ e 2) (hd : ∀ i, 0 < d i) :
    gauss_windowTests false (gaussWindowActualCoordinates S ![a,b,c] M
      (gaussRQWindowCoordinates false s d det)) ↔
    OriginalGaussInnerTests s S.1 M S.2.1 B e d a b c ∧ S.2.2.det = det := by
  have hShape := originalGauss_frame_shape_exact B e he h₀ h₁
  have he' (i : Fin 3) : descendingSingularValues S.2.2 (Fin.rev i) = e i := by
    rw [← hB]
    exact hShape i
  have hd' (i : Fin 3) : s.shapeInMin*d i ≤ e i ∧ e i ≤ s.shapeInMax*d i ↔
      s.shapeInMin ≤ e i/d i ∧ e i/d i ≤ s.shapeInMax :=
    and_congr (le_div_iff₀ (hd i)).symm (div_le_iff₀ (hd i)).symm
  have hshape : ((∀ i : Fin 3, 0 < d i) ∧ ∀ i : Fin 3,
      s.shapeInMin*d i ≤ descendingSingularValues S.2.2 (Fin.rev i) ∧
      descendingSingularValues S.2.2 (Fin.rev i) ≤ s.shapeInMax*d i) ↔
      ∀ i : Fin 3, s.shapeInMin ≤ e i/d i ∧ e i/d i ≤ s.shapeInMax := by
    simp only [hd,implies_true,true_and,he',hd']
  have hpiv : (∀ i : Fin 3, (![s.normalIn,s.curvatureIn,s.detIn] : Fin 3 → ℝ) i ≤
      |(![a,b,c] : Fin 3 → ℝ) i| ∧ |(![a,b,c] : Fin 3 → ℝ) i| ≤
        (![s.normalInMax,s.curvatureInMax,s.detInMax] : Fin 3 → ℝ) i) ↔
      (s.normalIn ≤ |a| ∧ |a| ≤ s.normalInMax) ∧
      (s.curvatureIn ≤ |b| ∧ |b| ≤ s.curvatureInMax) ∧
      (s.detIn ≤ |c| ∧ |c| ≤ s.detInMax) := by
    constructor
    · intro h
      exact ⟨h 0,h 1,h 2⟩
    · intro h i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  change (((augmentedStateNorm S ≤ s.launchNorm ∧ coefficientEuclideanNorm (S.1-M) ≤ s.defectIn ∧
      physicalEuclideanNorm S.2.1 ≤ s.positionIn ∧ matrixFullHSNorm S.2.2 ≤ s.matrixIn) ∧
    ((∀ i, 0 < d i) ∧ ∀ i : Fin 3, s.shapeInMin*d i ≤ descendingSingularValues S.2.2 (Fin.rev i) ∧
      descendingSingularValues S.2.2 (Fin.rev i) ≤ s.shapeInMax*d i) ∧
    originalGaussStopWindow (Sum.elim (fun _ => s.stopIn) (augmentedStateCoordinates k S)) ∧
    S.2.2.det = det ∧
    (∀ i : Fin 3, (![s.normalIn,s.curvatureIn,s.detIn] : Fin 3 → ℝ) i ≤ |(![a,b,c] : Fin 3 → ℝ) i| ∧
      |(![a,b,c] : Fin 3 → ℝ) i| ≤ (![s.normalInMax,s.curvatureInMax,s.detInMax] : Fin 3 → ℝ) i)) ↔ _)
  rw [hshape,originalGaussStopWindow_exact,hpiv]
  constructor
  · rintro ⟨hV,hS,hT,hD,hP⟩
    have hV' : augmentedStateNorm (S.1,(S.2.1,B.val)) ≤ s.launchNorm := by
      simpa only [hB,Prod.mk.eta] using hV.1
    have hM : matrixFullHSNorm B.val ≤ s.matrixIn := hB.symm ▸ hV.2.2.2
    exact ⟨⟨hV',hV.2.1,hV.2.2.1,hM,hS,
      (fun u => by simpa only [hB] using hT u),hP.1.1,hP.1.2,hP.2.1.1,hP.2.1.2,
      hP.2.2.1,hP.2.2.2⟩,hD⟩
  · rintro ⟨h,hD⟩
    have hV : augmentedStateNorm S ≤ s.launchNorm := by
      simpa only [hB,Prod.mk.eta] using h.state
    have hM : matrixFullHSNorm S.2.2 ≤ s.matrixIn := hB ▸ h.matrix
    exact ⟨⟨hV,h.defect,h.position,hM⟩,h.shape,
      (fun u => by simpa only [hB] using h.stop u),hD,
      ⟨h.normal,h.normalMax⟩,⟨h.curvature,h.curvatureMax⟩,⟨h.determinant,h.determinantMax⟩⟩

theorem gauss_rq_windowTests_outer_iff {k : ℕ} (s : OriginalGaussWindowBounds)
    (S : AugmentedState k) (B : PositiveFrame) (e d : Fin 3 → ℝ) (M : CoefficientSpace k)
    (a b c det : ℝ) (hB : B.val = S.2.2) (he : HasFrameSingularValues B e)
    (h₀ : e 0 ≤ e 1) (h₁ : e 1 ≤ e 2) (hd : ∀ i, 0 < d i) :
    gauss_windowTests true (gaussWindowActualCoordinates S ![a,b,c] M
      (gaussRQWindowCoordinates true s d det)) ↔
    OriginalGaussOuterTests s S M d det a b c := by
  have hShape := originalGauss_frame_shape_exact B e he h₀ h₁
  have he' (i : Fin 3) : descendingSingularValues S.2.2 (Fin.rev i) = e i := by
    rw [← hB]
    exact hShape i
  have hd' (i : Fin 3) : s.shapeOutMin*d i < e i ∧ e i < s.shapeOutMax*d i ↔
      s.shapeOutMin < e i/d i ∧ e i/d i < s.shapeOutMax :=
    and_congr (lt_div_iff₀ (hd i)).symm (div_lt_iff₀ (hd i)).symm
  have hshape : ((∀ i : Fin 3, 0 < d i) ∧ ∀ i : Fin 3,
      s.shapeOutMin*d i < descendingSingularValues S.2.2 (Fin.rev i) ∧
      descendingSingularValues S.2.2 (Fin.rev i) < s.shapeOutMax*d i) ↔
      (∃ B' : PositiveFrame, B'.val = S.2.2 ∧ ∃ e' : Fin 3 → ℝ,
        HasFrameSingularValues B' e' ∧ e' 0 ≤ e' 1 ∧ e' 1 ≤ e' 2 ∧
          ∀ i, s.shapeOutMin < e' i/d i ∧ e' i/d i < s.shapeOutMax) := by
    constructor
    · rintro ⟨_,hz⟩
      exact ⟨B,hB,e,he,h₀,h₁,fun i => (hd' i).mp (he' i ▸ hz i)⟩
    · rintro ⟨B',hB',e',hE',h₀',h₁',hz⟩
      refine ⟨hd,fun i => ?_⟩
      rw [← hB',originalGauss_frame_shape_exact B' e' hE' h₀' h₁' i]
      exact ⟨(lt_div_iff₀ (hd i)).mp (hz i).1,(div_lt_iff₀ (hd i)).mp (hz i).2⟩
  have hi (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h => ⟨h 0,h 1,h 2⟩,fun h i => by fin_cases i <;> tauto⟩
  change (((augmentedStateNorm S < s.outerNorm ∧ coefficientEuclideanNorm (S.1-M) < s.defectOut ∧
      physicalEuclideanNorm S.2.1 < s.positionOut ∧ matrixFullHSNorm S.2.2 < s.matrixOut) ∧
    ((∀ i, 0 < d i) ∧ ∀ i : Fin 3, s.shapeOutMin*d i < descendingSingularValues S.2.2 (Fin.rev i) ∧
      descendingSingularValues S.2.2 (Fin.rev i) < s.shapeOutMax*d i) ∧
    (∃ l : ℝ, s.stopOut < l ∧
      originalGaussStopWindow (Sum.elim (fun _ => l) (augmentedStateCoordinates k S))) ∧
    S.2.2.det = det ∧
    (∀ i : Fin 3, (![s.normalOut,s.curvatureOut,s.detOut] : Fin 3 → ℝ) i < |(![a,b,c] : Fin 3 → ℝ) i| ∧
      |(![a,b,c] : Fin 3 → ℝ) i| < (![s.normalOutMax,s.curvatureOutMax,s.detOutMax] : Fin 3 → ℝ) i)) ↔ _)
  simp only [hshape,originalGaussStopWindow_exact]
  rw [hi]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  constructor
  · rintro ⟨hV,hS,hT,hD,hP⟩
    obtain ⟨l,hl,hT⟩ := hT
    exact ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2,hD,hS,
      ⟨l,hl,(originalGaussStopWindow_exact l S.1 S.2.1 S.2.2).mp hT⟩,hP.1,hP.2.1,hP.2.2⟩
  · intro h
    obtain ⟨l,hl,hT⟩ := h.stop
    exact ⟨⟨h.augmented,h.defect,h.position,h.matrix⟩,h.shape,
      ⟨l,hl,(originalGaussStopWindow_exact l S.1 S.2.1 S.2.2).mpr hT⟩,h.determinantPhysical,
      h.normal,h.curvature,h.determinant⟩

/-- The compact model is kept as a separate shared witness. Its defining
format is the original fixed conditioned family in I845, with real
parameters for the bin and model family, rather than a pointwise norm test. -/
theorem gauss_joint_admissible_projection_definable {α : Type} [Finite α] {k n : ℕ}
    (strict : Bool) (j : GaussWindowSize → α) (r : GaussRQLiftInput k → α)
    (C : Set ((α ⊕ MonomialIndex k) → ℝ))
    (hC : (univ : Set ℝ).Definable Language.ring C) :
    (univ : Set ℝ).Definable Language.ring {p : α → ℝ | ∃ M : CoefficientSpace k,
      Sum.elim p M ∈ C ∧ Sum.elim (p ∘ r) (Sum.elim M (p ∘ j)) ∈
        gaussRQAdmissibilityWithModel k n strict} := by
  let e : GaussWindowLiftInput k → α ⊕ MonomialIndex k :=
    Sum.elim (Sum.inl ∘ r) (Sum.elim Sum.inr (Sum.inl ∘ j))
  convert realDefinable_exists
    (hC.inter ((gauss_rq_admissibility_withModel_definable k n strict).preimage_comp e)) using 1

end PaperI
