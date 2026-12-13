import PaperILean.CommonNullRelativeFromCore
import PaperILean.CommonNullReferenceSlot
import PaperILean.CommonNullActualParabolicRoster

/-! Preparation of the entire scalar list of the original phase on the
identical padded cap or signed collar. The source window and local boxes
are inputs; the list and its amplitudes are calculated. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
open PaperII.QuarticConnection (tangentFrame)
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem original_signed_seed_contDiffOn {Γ : ℝ → ℝ} {d : Plane → ℝ} {a b : ℝ} {pos : Bool}
    (S : TransverseSeed Γ d a b pos)
    (hΓ : ContDiffOn ℝ ∞ Γ (Ioo a b))
    (hα : ContDiffOn ℝ ∞ (transverseResidual Γ d) (Ioo a b))
    (hSign : ∀ z∈Ioo a b,residualSign (transverseResidual Γ d z) pos) :
    ContDiffOn ℝ ∞ S.point (Ioo 0 (flux (transverseResidual Γ d) a b)) := by
  let α := transverseResidual Γ d
  let ell := flux α a b
  let e := S.clock.val
  have hMap : MapsTo e.symm (Ioo 0 ell) (Ioo a b) := by
    intro s hs
    have h := e.map_target (show s∈e.target by rw [S.clock.property.2.1]; exact hs)
    simpa only [e,S.clock.property.1] using h
  have hDerivative (s : ℝ) (hs : s∈Ioo 0 ell) : HasDerivAt e.symm (α (e.symm s))⁻¹ s := by
    have ho : IsOpen (Ioo (0:ℝ) ell) := isOpen_Ioo
    have he : (fun r => (S.point r).2) =ᶠ[nhds s] e.symm :=
      Filter.eventuallyEq_of_mem (ho.mem_nhds hs) (fun r hr => congrArg Prod.snd (S.original_height r hr))
    exact (S.derivative s hs).2.1.congr_of_eventuallyEq he.symm
  have hInv : ContDiffOn ℝ ∞ e.symm (Ioo 0 ell) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero =>
      rw [CharP.cast_eq_zero,contDiffOn_zero]
      have h := e.symm.continuousOn
      rwa [show e.symm.source = Ioo 0 ell from S.clock.property.2.1] at h
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun s hs => (hDerivative s hs).differentiableAt.differentiableWithinAt,by simp,?_⟩
      refine (((contDiffOn_infty.mp hα n).comp ih hMap).inv ?_).congr ?_
      · intro s hs
        exact unit_flux_nonzero (hSign _ (hMap hs))
      · intro s hs
        exact (hDerivative s hs).deriv
  exact ((hΓ.comp hInv hMap).prodMk hInv).congr (fun s hs => S.original_height s hs)

private theorem original_seed_defect {P m δ M : ℝ} {ratePow framePow : ℕ}
    {a b w : ℝ} {γ : ℝ → Plane} {d v : Plane → ℝ} {E : Set Plane} {frame : Plane → Fin 6 → ℝ}
    (hP : 2≤P) (hm : 1≤m) (hδ : 0≤δ) (hFlow : P^ratePow*δ*(2*m)≤Real.log 2)
    (hSmall : P^ratePow*δ*m^3≤1/16) (hM : 4*m<M) (hwm : w≤m)
    (box : ∀ s∈Ioo a b,CertifiedBox P δ M ratePow framePow E d v frame (γ s)) :
    ∀ x∈fluxRectangle a b w,
      |d (γ (x 0))+v (γ (x 0))*(x 1)-d (collarPoint γ d v x)|≤1 := by
  intro x hx
  have ht : |x 1|≤m := ((abs_lt.mpr hx.2).le).trans hwm
  exact original_box_parabolic_defect_le_one (box (x 0) hx.1) hP hm hδ hFlow hSmall hM ht

theorem prepare_original_parent_on_actual_cap
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {k : ℕ} (hk : 1≤k) {σ : Type} [Finite σ]
    (N : ℕ) {D V G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)}
    (hD : RD D) (hV : RD V) (hG : RD G) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b z w L P δ M m U B : ℝ} {c d v : Plane → ℝ} {E : Set Plane}
      {keep : Plane → Prop} {frame : Plane → Fin 6 → ℝ} {sOut DOut n ratePow framePow : ℕ},
      let γ := horizontalSeed z
      let s₀ := (a+b)/2
      let ref := d (γ s₀)
      let y₀ := (γ s₀).1-ref*(γ s₀).2
      let z₀ := (γ s₀).2
      (Q : TransverseCollarGeometry γ γ d v E keep a b a b w sOut DOut n) →
      2≤P → 1≤m → 0≤δ → δ≤1 → 4*m<M →
      P^ratePow*δ*(2*m)≤Real.log 2 → P^ratePow*δ*m^3≤1/16 →
      a<b → 0<w → w≤m → w≤L → 1≤L → b-a≤L → 0≤U →
      (∀ s∈Ioo a b,CertifiedBox P δ M ratePow framePow E d v frame (γ s)) →
      IsOpen E → ContDiffOn ℝ ∞ c E → ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      ∀ p : NullScalarParameters k σ → ℝ,
      let F := p ∘ Sum.inl
      RealizesOn D p d E → RealizesOn V p v E → RealizesOn G p c E →
      (∀ q∈E,coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d q))≤U) →
      (∀ q∈E,|derivX (derivX c) q|≤B) →
      let f := nullScalarRoster F c (nullNormalScalar F c 0 (γ s₀))
      Nonempty (RelativeJointGerm N γ d v a b w C n (fun x => (Q.differential x).det) f
        (preparedSeedAmplitudes (parabolicScalarBudgets k U L B) (P^ratePow) L) ref y₀ z₀
        (Sum.inr 0) (2*U)) := by
  let J := nullScalarRosterGraph (nullReferenceRelation G) (nullReferenceIndex k σ)
  have hJ : ∀ i,RD (J i) := nullScalarRosterGraph_definable (nullReferenceRelation_definable hG) _
  obtain ⟨C,hC,hPrep⟩ := prepare_actual_buffered_cap_germ_local_relative hDD hCell hHardt hQE N
    (Sum.inr 0 : NullReadoutIndex k) (nullReferenceRelation_definable hD)
    (nullReferenceRelation_definable hV) hJ
  refine ⟨C,hC,?_⟩
  intro a b z w L P δ M m U B c d v E keep frame sOut DOut n ratePow framePow γ s₀ ref y₀ z₀ Q
    hP hm hδ hδ₁ hM hFlow hSmall hab hw hwm hwL hL hLen hU box hE hc hd hv p F hDR hVR hGR hNorm hCurv f
  let refValue := nullNormalScalar F c 0 (γ s₀)
  have hSeed : MapsTo γ (Ioo a b) E :=
    fun s hs => (box s hs).carrier_subset (box s hs).mem_carrier
  have hSeed' (s : ℝ) (_ : s∈Ioo a b) : HasDerivAt (fun u => (γ u).1) 1 s ∧
      HasDerivAt (fun u => (γ u).2) 0 s ∧ (1:ℝ)-d (γ s)*0=1 ∧ |(0:ℝ)|≤1 :=
    ⟨hasDerivAt_id _,hasDerivAt_const _ _,by ring,by norm_num⟩
  have hDef := original_seed_defect hP hm hδ hFlow hSmall hM hwm box (v:=v)
  obtain ⟨hAmp,hRel⟩ := actual_parabolic_scalar_budgets hk F hE hc hNorm hCurv hab
    hw hLen hwL hU hSeed hSeed' (fun x hx => (Q.inside x hx).1) hDef
  exact hPrep Q hP hδ₁ hab hw hL hLen box hd hv (nullReferenceParameters p refValue) f
    (parabolicScalarBudgets k U L B) (nullReferenceRelation_realize hDR refValue)
    (nullReferenceRelation_realize hVR refValue) (originalReferencedScalarRoster_realize hE hGR refValue)
    (nullScalarRoster_contDiffOn F hE hc refValue) hAmp (2*U) hRel

theorem prepare_original_parent_on_actual_flux
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {k : ℕ} (hk : 1≤k) {σ : Type} [Finite σ]
    (N : ℕ) {RM RA : Set ((NullScalarParameters k σ ⊕ Fin 2) → ℝ)}
    {D V G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)}
    (hRM : RD RM) (hRA : RD RA) (hD : RD D) (hV : RD V) (hG : RD G) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b w L P δ M m U B : ℝ} {Γ : ℝ → ℝ} {c d v : Plane → ℝ}
      {E : Set Plane} {keep : Plane → Prop} {pos : Bool}
      {frame : Plane → Fin 6 → ℝ} {sOut DOut n ratePow framePow : ℕ},
      let α := transverseResidual Γ d
      let ell := flux α a b
      (S : TransverseSeed Γ d a b pos) →
      (Q : TransverseCollarGeometry S.point (fun z => (Γ z,z)) d v E keep 0 ell a b w sOut DOut n) →
      2≤P → 1≤m → 0≤δ → δ≤1 → 4*m<M →
      P^ratePow*δ*(2*m)≤Real.log 2 → P^ratePow*δ*m^3≤1/16 →
      0<ell → 0<w → w≤m → w≤L → 1≤L → ell≤L → 0≤U →
      IntervalIntegrable α volume a b → ContDiffOn ℝ ∞ α (Ioo a b) →
      (∀ z∈Ioo a b,residualSign (α z) pos) → ContDiffOn ℝ ∞ Γ (Ioo a b) →
      (∀ s∈Ioo 0 ell,CertifiedBox P δ M ratePow framePow E d v frame (S.point s)) →
      IsOpen E → ContDiffOn ℝ ∞ c E → ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      ∀ p : NullScalarParameters k σ → ℝ,
      let F := p ∘ Sum.inl
      (∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈RM ↔ y=Γ z) →
      (∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈RA ↔ y=α z) →
      RealizesOn D p d E → RealizesOn V p v E → RealizesOn G p c E →
      (∀ q∈E,coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d q))≤U) →
      (∀ q∈E,|derivX (derivX c) q|≤B) →
      let q₀ := S.point (ell/2)
      let f := nullScalarRoster F c (nullNormalScalar F c 0 q₀)
      Nonempty (RelativeJointGerm N S.point d v 0 ell w C n (fun x => (Q.differential x).det) f
        (preparedSeedAmplitudes (parabolicScalarBudgets k U L B) (P^ratePow) L)
        (d q₀) (q₀.1-d q₀*q₀.2) q₀.2 (Sum.inr 0) (2*U)) := by
  let J := nullScalarRosterGraph (nullReferenceRelation G) (nullReferenceIndex k σ)
  have hJ : ∀ i,RD (J i) := nullScalarRosterGraph_definable (nullReferenceRelation_definable hG) _
  obtain ⟨C,hC,hPrep⟩ := prepare_actual_buffered_flux_germ_local_relative hDD hCell hHardt hQE N
    (Sum.inr 0 : NullReadoutIndex k) (nullReferenceRelation_definable hRM) (nullReferenceRelation_definable hRA)
    (nullReferenceRelation_definable hD) (nullReferenceRelation_definable hV) hJ
  refine ⟨C,hC,?_⟩
  intro a b w L P δ M m U B Γ c d v E keep pos frame sOut DOut n ratePow framePow α ell S Q
    hP hm hδ hδ₁ hM hFlow hSmall hell hw hwm hwL hL hLen hU
    hInt hα hSign hΓ box hE hc hd hv p F hCurve hRes hDR hVR hGR hNorm hCurv q₀ f
  have hSeed : MapsTo S.point (Ioo 0 ell) E :=
    fun s hs => (box s hs).carrier_subset (box s hs).mem_carrier
  have hDef := original_seed_defect hP hm hδ hFlow hSmall hM hwm box (v:=v)
  have hab : (0:ℝ)<ell := hell
  obtain ⟨hAmp,hRel⟩ := actual_parabolic_scalar_budgets hk F hE hc hNorm hCurv hab
    hw (by simpa only [sub_zero] using hLen) hwL hU hSeed S.derivative (fun x hx => (Q.inside x hx).1) hDef
  let refValue := nullNormalScalar F c 0 q₀
  have hh : (0+ell)/2=ell/2 := by rw [zero_add]
  rw [hh] at hAmp hRel
  refine hPrep S Q hP hδ₁ hell hw hL hLen hInt hα hSign hΓ box hd hv (nullReferenceParameters p refValue)
    f (parabolicScalarBudgets k U L B) ?_ ?_ (nullReferenceRelation_realize hDR refValue)
    (nullReferenceRelation_realize hVR refValue) (originalReferencedScalarRoster_realize hE hGR refValue)
    (nullScalarRoster_contDiffOn F hE hc refValue) hAmp (2*U) hRel
  · intro z hz y
    exact (nullReferenceRelation_eval p refValue ![z,y] RM).trans (hCurve z hz y)
  · intro z hz y
    exact (nullReferenceRelation_eval p refValue ![z,y] RA).trans (hRes z hz y)

end

end PaperI.CommonNullAssignment
