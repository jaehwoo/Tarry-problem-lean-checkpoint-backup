import PaperILean.OriginalFullParentCoreSplitFormat
import PaperILean.OriginalFullParentCoreSplitGeometry
import PaperILean.OriginalFullParentCoreSplitWindows

/-! The quantified core tests the full set of safe inequalities throughout
one conditioned root box. On the same RQ orbit the closure and first-exit
bound apply to the preannounced outer inequalities, preserving all anchors. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric FirstOrder PaperI.BoundedCharacteristic
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def CoreOriginalInnerAt {k : ℕ} (D : CoreModelDatum k) (F : CoefficientSpace k)
    (n : ℕ) (H δ : ℝ) (g : Fin 6 → ℝ) : Prop :=
  let J := originalUpperCoefficientPullback F g
  originalNullFrameRows F n g ∧ D.conditioned n H ∧ coefficientEuclideanNorm (J-D.phase)≤δ ∧
    originalNormalPhase J (n+1) 0≠0 ∧ normalSecondForm J n 0 ![0,0,1] ![0,1,0]≠0

theorem coreInner_split_iff {k : ℕ} {D : CoreModelDatum k} {F : CoefficientSpace k}
    {n : ℕ} {H T δ : ℝ} {g : Fin 6 → ℝ} :
    CoreInnerModelWithAbsoluteBound D F n H T δ g ↔
      ‖g‖≤T ∧ CoreOriginalInnerAt D F n H δ g := Iff.rfl

def CoreSplitBoxAt {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (q : PhysicalSpace)
    (C : PositiveFrame) (Ws : CoreOuterThresholds) (H M δ Ca Cp τ a : ℝ)
    (g : Fin 6 → ℝ) (D : CoreModelDatum k) : Prop :=
  anchoredOuterBoxCertificate D F n q C Ws H M g ∧
  ∃ e : Fin 3 → ℝ, ∃ b d : OriginalComplexNullParameters → ℂ,
    OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2 D.r D.B D.gamma
      H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter q C g)
      (originalModelBoxPhysicalFrame C g) e a b d ∧
    ∀ p : Plane, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
      CoreOuterFrame F n q C Ws H (originalFrameModelChart g D.r D.B D.gamma b d p) ∧
      |originalFrameModelChart g D.r D.B D.gamma b d p 3-g 3|≤
        originalModelBoxOuterSlope H (1+M) ∧
      originalFrameRateControl g D.gamma d p (10*(modelBoxRateFactor k n Ca H (1+M)*δ)) (H+2)

theorem original_null_core_split_assemble {k : ℕ}
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∀ (q : PhysicalSpace) (C : PositiveFrame) (Ws Wo : CoreOuterThresholds)
      (H T m₀ M δ τ a ε : ℝ) (scale : Fin 3 → ℝ) (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ)),
      1≤H → 0≤T → 1≤m₀ → m₀≤M → 0<τ → 0<a → 2≤Ws.stop → 0≤Ws.pivot →
      0<ε → CoreWindowSlack Ws Wo ε scale → 0≤Wo.additionalStop →
      δ≤originalModelBoxThreshold k (m-1) Ca Cp Cc H (1+M) (τ/2) →
      modelBoxRateFactor k (m-1) Ca H (1+M)*δ≤1 →
      (univ : Set ℝ).Definable Language.ring S →
      (∀ (F : CoefficientSpace k) g, Sum.elim F g ∈ S →
        ‖g‖≤T ∧ ChosenCoreWindows F q C g H (1+M) τ a Cp Ws) →
      let n := m-1
      let R := quantifiedSplitCoreRelation n q C Ws H T M δ S
      let A := projectionDomain R
      let Af := fun F : CoefficientSpace k => projectionFiber A F
      (univ : Set ℝ).Definable Language.ring A ∧
      (∃ select : A → (ModelDatumIndex k → ℝ), Measurable select ∧ ∀ p : A, Sum.elim p.val (select p) ∈ R) ∧
      ∀ F : CoefficientSpace k,
        let E := {g | CoreOuterFrame F n q C Wo H g}
        Af F = {g | Sum.elim F g ∈ S ∧ ∃ D, CoreOriginalInnerAt D F n H δ g} ∧
        (∀ p ∈ closure (Af F), p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M) ∧
        (∀ g ∈ Af F, ∀ D : CoreModelDatum k, CoreOriginalInnerAt D F n H δ g →
          CoreSplitBoxAt F n q C Ws H M δ Ca Cp τ a g D) ∧
        ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ)
          (U Λ : ℝ) (Ppack : ℕ), 0≤U →
          (∀ j ∈ I, ‖originalUpperAffineInv (r j)‖≤U) →
          (∀ j ∈ I, let z := originalUpperAffineComp (g j) (r j)
            Sum.elim F z ∈ S ∧ ∃ D, CoreOriginalInnerAt D F n H δ z) →
          (∀ b L, 2≤L → ((I.filter fun j => relativeRegion b (g j) L).card : ℝ) ≤ Λ*L^Ppack) →
          OriginalIndexedCorePacking (Af F) I g r w U Λ Ppack := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hbuild⟩ := actual_core_split_boxes_and_closure (k:=k) hIFT hCauchy m hm hmK
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro q C Ws Wo H T m₀ M δ τ a ε scale S hH hT hm₀ hM hτ ha hStop hPivot hε hMargin hOuterStop
    hδ hSmall hS hW
  let n := m-1
  let R := quantifiedSplitCoreRelation n q C Ws H T M δ S
  let A := projectionDomain R
  obtain ⟨hDef,hChoice⟩ := quantifiedSplitCore_selection hQE hHardt n q C Ws H T M δ hH hT hStop hPivot S hS
  refine ⟨hDef,hChoice,?_⟩
  intro F
  let Sf := {g | Sum.elim F g ∈ S}
  let Af := {g | g ∈ Sf ∧ ∃ D, CoreInnerModelWithAbsoluteBound D F n H T δ g}
  let Eff := {g | CoreOuterFrame F n q C Ws H g}
  let E := {g | CoreOuterFrame F n q C Wo H g}
  have hM' : 0≤M := by linarith
  have hBuilt := hbuild F Sf q C Ws H T M δ τ a hH hT hM' hτ ha hδ hSmall
    (fun g hg => (hW F g hg).2)
  have hcert (g : Fin 6 → ℝ) (hg : Sum.elim F g ∈ S) (D : CoreModelDatum k)
      (hD : CoreInnerModelWithAbsoluteBound D F n H T δ g) :
      CoreSplitBoxAt F n q C Ws H M δ Ca Cp τ a g D := by
    have hgA : g ∈ Af := ⟨hg,D,hD⟩
    obtain ⟨e,b,d,hBox,hRates⟩ := hBuilt.2 g hgA D hD
    have he := anchoredOuterBoxCertificate_of_modelBox hBox hH hM' hD.2.2.1.1 (fun p hp => (hRates p hp).1)
    exact ⟨he,e,b,d,hBox,hRates⟩
  have hEq : projectionFiber A F = Af := quantifiedSplitCore_fiber_eq n q C Ws H T M δ S F
    (fun g hg D hD => (hcert g hg D hD).1)
  have hAf : Af = {g | Sum.elim F g ∈ S ∧ ∃ D, CoreOriginalInnerAt D F n H δ g} := by
    ext g
    constructor
    · rintro ⟨hg,D,hD⟩
      exact ⟨hg,D,(coreInner_split_iff.mp hD).2⟩
    · rintro ⟨hg,D,hD⟩
      exact ⟨hg,D,coreInner_split_iff.mpr ⟨(hW F g hg).1,hD⟩⟩
  have hEE : Eff ⊆ E := fun _ hg => coreOuterFrame_preannounced_margin hε hMargin
    (by linarith) hOuterStop hg
  refine ⟨hEq.trans hAf,?_,?_,?_⟩
  · intro g hg
    change g ∈ closure (projectionFiber A F) at hg
    rw [hEq] at hg
    obtain ⟨he,hbuf⟩ := hBuilt.1 g hg
    exact ⟨hEE he,hbuf.enlarge hEE⟩
  · intro g hg D hD
    change g ∈ projectionFiber A F at hg
    rw [hEq] at hg
    exact hcert g hg.1 D (coreInner_split_iff.mpr ⟨(hW F g hg.1).1,hD⟩)
  · intro ι _ I g r w U Λ Ppack hU hr hElig hpack
    refine ⟨?_,?_⟩
    · intro j hj
      refine ⟨?_,Finset.mem_image_of_mem _ hj⟩
      change originalUpperAffineComp (g j) (r j) ∈ projectionFiber A F
      rw [hEq,hAf]
      exact hElig j hj
    · intro b R hR
      exact (normalizedLabel_subset_original_pack I g r b w hR hU hr hpack).1

end PaperI.FullParentCore
