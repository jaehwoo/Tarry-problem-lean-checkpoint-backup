import UpperCompRestore
import ThinNullPhysicalSet

/-! I906–918. Specialize all physical input data after choosing the
format and defect powers, without giving up any original packing,
selection, closure or model box conclusion. -/
noncomputable section
namespace PaperI.FullParentCore
open Set Metric FirstOrder PaperI.BoundedCharacteristic
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def rqCoreSource (k : ℕ) (C : PositiveFrame) (H a : ℝ) (lo hi : Fin 3 → ℝ) :
    Set ((MonomialIndex k ⊕ Fin 6) → ℝ) :=
  {x | CoreInitialPhysical (x ∘ Sum.inl) 0 C (x ∘ Sum.inr) H a lo hi}

theorem rqCoreSource_eq (k : ℕ) (D : Fin 3 → ℝ) (hD : ∀ i, 0<D i)
    (H a : ℝ) (lo hi : Fin 3 → ℝ) :
    rqCoreSource k (coreRQPositiveFrame D hD) H a lo hi =
       {x | Sum.elim (rqPhysicalData D H a lo hi) x ∈ rqPhysicalSet k} := by
  ext x
  have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  have hh := rqPhysicalSet_mem D hD H a lo hi (k:=k) (x ∘ Sum.inl) (x ∘ Sum.inr)
  rw [hx] at hh
  exact hh.symm

theorem physical_null_admissible_core_rq {k : ℕ}
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∃ s d : ℕ, ∀ A B : ℕ, ∃ K Cgap : ℕ,
    ∀ (Dphys : Fin 3 → ℝ) (hDphys : ∀ i, 0<Dphys i)
      (P d₁ H m₀ M τ a : ℝ) (lo hi : Fin 3 → ℝ),
      2≤P → 0<d₁ → d₁≤1 → (∀ i, (Dphys i)⁻¹≤2*d₁⁻¹) →
      1≤H → 1≤m₀ → m₀≤M → H≤P^A → 1+M≤P^A →
      0<τ → (P^B)⁻¹≤τ/2 → 0<a → (P^B)⁻¹≤a → (∀ i, 0<lo i) →
      let C := coreRQPositiveFrame Dphys hDphys
      let S' := rqCoreSource k C H a lo hi
      ∀ extra : ℕ,
      let n := m-1
      let δ := (P^(K+extra))⁻¹
      let T := coreRQCoordinateCeiling P d₁ A
      let Ws := coreSafeThresholds k C H T (1+M) τ a Cp lo hi
      let ε := (P^Cgap)⁻¹
        let Wo := coreOuterEnlargement Ws ε lo
        let Q := quantifiedSplitCoreRelation n 0 C Ws H T M δ S'
        let Aall := projectionDomain Q
        0<ε ∧ 0<δ ∧ CoreWindowSlack Ws Wo ε lo ∧ 0<Wo.pivot ∧ 0<Wo.additionalStop ∧
        Wo.defect≤τ ∧ (∀ i, 0<Wo.lo i) ∧
        (univ : Set ℝ).Definable Language.ring Aall ∧
        (∃ select : Aall → (ModelDatumIndex k → ℝ), Measurable select ∧
          ∀ p : Aall, Sum.elim p.val (select p) ∈ Q) ∧
        HasCoreBorelRoots Q n 0 C Ws H M ∧
        ∀ F : CoefficientSpace k,
          let Af := projectionFiber Aall F
          let E := {g | CoreOuterFrame F n 0 C Wo H g}
          (univ : Set ℝ).Definable Language.ring E ∧
          Af = {g | Sum.elim F g ∈ S' ∧ ∃ D, CoreOriginalInnerAt D F n H δ g} ∧
          (∃ U : Finset (MvPolynomial (Fin 6) ℝ), U.card≤s ∧
            (∀ f ∈ U, f.totalDegree≤d) ∧ PolynomialSignDetermined U Af) ∧
          (∀ p ∈ closure Af, p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M) ∧
          (∀ g ∈ Af, ∀ D : CoreModelDatum k, CoreOriginalInnerAt D F n H δ g →
            anchoredOuterBoxCertificate D F n 0 C Ws H M g ∧
            ∃ e : Fin 3 → ℝ, ∃ (b d : OriginalComplexNullParameters → ℂ),
              OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2 D.r D.B D.gamma
                H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter 0 C g)
                (originalModelBoxPhysicalFrame C g) e a b d ∧
              ∀ p : Plane, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
                originalFrameModelChart g D.r D.B D.gamma b d p ∈ E ∧
                |originalFrameModelChart g D.r D.B D.gamma b d p 3-g 3|≤P^(2*A+5) ∧
                originalFrameRateControl g D.gamma d p (P^(K+4)*δ) (P^(A+2))) ∧
          ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ)
            (U Λ : ℝ) (Ppack L : ℕ), 0≤U → U≤P^L →
            (∀ j ∈ I, ‖originalUpperAffineInv (r j)‖≤U) →
            (∀ j ∈ I, let z := originalUpperAffineComp (g j) (r j)
              Sum.elim F z ∈ S' ∧ ∃ D, CoreOriginalInnerAt D F n H δ z) →
            (∀ b R, 2≤R → ((I.filter fun j => relativeRegion b (g j) R).card : ℝ)≤Λ*R^Ppack) →
            OriginalIndexedCorePacking Af I g r w U Λ Ppack ∧
            ∀ b R, 0≤R → R≤P^L → ((I.filter fun j =>
              relativeRegion b (originalUpperAffineComp (g j) (r j)) R).card : ℝ)≤Λ*P^((6*L+11)*Ppack) := by
  obtain ⟨Ca,Cp,Cc,ha,hp,hc,s,d,h⟩ :=
    original_null_admissible_core_rq (k:=k) hIFT hCauchy hQE hHardt m hm hmK
      (rqPhysicalSet k) (rqPhysicalSet_definable k)
  refine ⟨Ca,Cp,Cc,ha,hp,hc,s,d,?_⟩
  intro A B
  obtain ⟨K,G,hk⟩ := h A B
  refine ⟨K,G,?_⟩
  intro D hD P d₁ H m₀ M τ a lo hi hP hd hd1 hInv hH hm₀ hM hHA hMA hτ hτB ha0 haB hlo
  have hx := hk (rqPhysicalData D H a lo hi) D hD P d₁ H m₀ M τ a lo hi hP hd hd1
    hInv hH hm₀ hM hHA hMA hτ hτB ha0 haB hlo (fun F g h' =>
      (rqPhysicalSet_mem D hD H a lo hi F g).mp h')
  intro C S'
  have hs : S' = {x | Sum.elim (rqPhysicalData D H a lo hi) x ∈ rqPhysicalSet k} :=
    rqCoreSource_eq k D hD H a lo hi
  rw [hs]
  exact hx

#print axioms rqCoreSource
#print axioms rqCoreSource_eq
#print axioms physical_null_admissible_core_rq
end PaperI.FullParentCore
