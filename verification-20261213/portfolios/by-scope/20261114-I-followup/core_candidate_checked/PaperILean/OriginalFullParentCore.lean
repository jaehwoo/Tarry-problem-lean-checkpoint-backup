import PaperILean.OriginalFullParentCoreInnerFormula

/-! Paper I I906–918. All constructions take place on one original normalized
real-null root lift. Phase, physical map, label weights, and coefficient
integration coordinates are kept together across the common assignment. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric FirstOrder PaperI.BoundedCharacteristic
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def CoreRateAndOuterBox {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M L : ℝ) (g : Fin 6 → ℝ) (D : CoreModelDatum k) : Prop :=
  anchoredOuterBoxCertificate D F n q C W H M g ∧
  ∃ b d : OriginalComplexNullParameters → ℂ, ∀ p : Plane,
    originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
      originalFrameModelChart g D.r D.B D.gamma b d p ∈ {g | CoreOuterFrame F n q C W H g} ∧
      originalFrameRateControl g D.gamma d p L (H+2)

def OriginalIndexedCorePacking {ι : Type} [DecidableEq ι] (A : Set (Fin 6 → ℝ))
    (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ) (T Λ : ℝ) (Ppack : ℕ) : Prop :=
  (∀ j ∈ I, originalUpperAffineComp (g j) (r j)∈A ∧ (j,w j)∈I.image (fun i => (i,w i))) ∧
  ∀ b R, 0≤R → ((I.filter fun j => relativeRegion b (originalUpperAffineComp (g j) (r j)) R).card : ℝ) ≤
    Λ*(3*(1+R+T+2*R*T)^3)^Ppack

theorem original_null_admissible_core {k : ℕ} (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (hQE : PublishedRealSemialgebraicity)
    (hHardt : PublishedSemialgebraicHardtTriviality) (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∀ (q : PhysicalSpace) (C : PositiveFrame) (W : CoreOuterThresholds) (H m₀ M δ τ a : ℝ)
      (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ)),
      1≤H → 1≤m₀ → m₀≤M → 0<τ → 0<a → 2≤W.stop → 0<W.pivot →
      δ≤originalModelBoxThreshold k (m-1) Ca Cp Cc H (1+M) (τ/2) →
      modelBoxRateFactor k (m-1) Ca H (1+M)*δ≤1 →
      (univ : Set ℝ).Definable Language.ring S →
      (∀ (F : CoefficientSpace k) g, Sum.elim F g ∈ S → ChosenCoreWindows F q C g H (1+M) τ a Cp W) →
      let n := m-1
      let R := quantifiedCoreRelation n q C W H M δ S
      let A := projectionDomain R
      let Af := fun F : CoefficientSpace k => projectionFiber A F
      (∃ s d : ℕ, ∀ F : CoefficientSpace k, ∃ B : Finset (MvPolynomial (Fin 6) ℝ), B.card≤s ∧
        (∀ f ∈ B, f.totalDegree≤d) ∧ PolynomialSignDetermined B (Af F)) ∧
      (∃ select : A → (ModelDatumIndex k → ℝ), Measurable select ∧ ∀ p : A, Sum.elim p.val (select p) ∈ R) ∧
      ∀ F : CoefficientSpace k,
        let E := {g | CoreOuterFrame F n q C W H g}
        (∀ p ∈ closure (Af F), p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M) ∧
        (∀ g ∈ Af F, ∀ D : CoreModelDatum k, CoreInnerModelAt D F n H δ g →
          CoreRateAndOuterBox F n q C W H M (10*(modelBoxRateFactor k n Ca H (1+M)*δ)) g D) ∧
        ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ)
          (T Λ : ℝ) (Ppack : ℕ), 0≤T →
          (∀ j ∈ I, ‖originalUpperAffineInv (r j)‖≤T) →
          (∀ j ∈ I, let z := originalUpperAffineComp (g j) (r j)
            Sum.elim F z ∈ S ∧ ∃ D, CoreInnerModelAt D F n H δ z) →
          (∀ b L, 2≤L → ((I.filter fun j => relativeRegion b (g j) L).card : ℝ) ≤ Λ*L^Ppack) →
          OriginalIndexedCorePacking (Af F) I g r w T Λ Ppack := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hbuild⟩ := actual_core_with_packing (k := k) hIFT hCauchy m hm hmK
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro q C W H m₀ M δ τ a S hH hm₀ hM hτ ha hStop hPiv hδ hSmall hS hW
  let n := m-1
  let R := quantifiedCoreRelation n q C W H M δ S
  let A := projectionDomain R
  have hA := quantifiedCore_semialgebraic_format hQE hHardt n q C W H M δ hH hStop hPiv.le S hS
  refine ⟨hA.1,hA.2,?_⟩
  intro F
  let Sf := {g | Sum.elim F g ∈ S}
  let Af := {g | g ∈ Sf ∧ ∃ D, CoreInnerModelAt D F n H δ g}
  let E := {g | CoreOuterFrame F n q C W H g}
  have hBuilt := hbuild F Sf q C W H m₀ M δ τ a hH hm₀ hM hτ ha hδ hSmall (fun g hg => hW F g hg)
  have hcert (g : Fin 6 → ℝ) (hg : Sum.elim F g ∈ S) (D : CoreModelDatum k) (hD : CoreInnerModelAt D F n H δ g) :
      CoreRateAndOuterBox F n q C W H M (10*(modelBoxRateFactor k n Ca H (1+M)*δ)) g D := by
    have hgA : g ∈ Af := ⟨hg,D,hD⟩
    obtain ⟨e,b,d,hBox,hRates⟩ := hBuilt.2.1 g hgA D hD
    have he := anchoredOuterBoxCertificate_of_modelBox hBox hH (by linarith) hD.2.2.1.1 (fun p hp => (hRates p hp).1)
    exact ⟨he,b,d,hRates⟩
  have hEq : projectionFiber A F = Af := quantifiedCore_fiber_eq n q C W H M δ S F
    (fun g hg D hD => (hcert g hg D hD).1)
  change (∀ p ∈ closure (projectionFiber A F), p∈E ∧
    HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M) ∧
    (∀ g ∈ projectionFiber A F, ∀ D : CoreModelDatum k, CoreInnerModelAt D F n H δ g →
      CoreRateAndOuterBox F n q C W H M (10*(modelBoxRateFactor k n Ca H (1+M)*δ)) g D) ∧
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ)
      (T Λ : ℝ) (Ppack : ℕ), 0≤T →
      (∀ j ∈ I, ‖originalUpperAffineInv (r j)‖≤T) →
      (∀ j ∈ I, let z := originalUpperAffineComp (g j) (r j)
        Sum.elim F z ∈ S ∧ ∃ D, CoreInnerModelAt D F n H δ z) →
      (∀ b L, 2≤L → ((I.filter fun j => relativeRegion b (g j) L).card : ℝ) ≤ Λ*L^Ppack) →
      OriginalIndexedCorePacking (projectionFiber A F) I g r w T Λ Ppack
  rw [hEq]
  refine ⟨hBuilt.1,fun g hg D hD => hcert g hg.1 D hD,?_⟩
  intro ι _ I g r w T Λ Ppack hT hr hElig hpack
  exact hBuilt.2.2 I g r w T Λ Ppack hT hr hElig hpack

end PaperI.FullParentCore
