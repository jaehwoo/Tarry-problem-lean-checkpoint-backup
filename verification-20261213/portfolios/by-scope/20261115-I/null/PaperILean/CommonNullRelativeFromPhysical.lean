import PaperILean.CommonNullLocalGerm
import PaperILean.CommonNullRelativeParabolicGerm

/-! Bind the relative scalar derivative to the identical prepared physical
point, cap or signed flux clock, and actual reciprocal determinant. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private abbrev Curve {σ : Type} (A : Set ((σ ⊕ Fin 2) → ℝ)) (p : σ → ℝ)
    (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ s∈Ioo a b,∀ y,Sum.elim p ![s,y]∈A ↔ y=f s

structure RelativeJointGerm {κ : Type} [Fintype κ] (N : ℕ)
    (γ : ℝ → Plane) (d v : Plane → ℝ) (a b w C : ℝ) (n : ℕ)
    (det : Coordinates → ℝ) (f : κ → Plane → ℝ) (B : ParabolicFieldIndex κ → ℝ)
    (ref y₀ z₀ : ℝ) (parent : κ) (U : ℝ) where
  base : JointGermPreparation N γ d v a b w C n det f B ref y₀ z₀
  derivative : ∀ q∈base.good,∀ j k,j+k≤N →
    |mixedJet (derivY (f parent ∘ parabolicEval γ d v)) j k q|≤C*U/((b-a)^j*(2*w)^k)

theorem prepare_original_cap_germ_from_physical_lists_relative
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (parent : κ) {D V : Set ((σ ⊕ Fin 3) → ℝ)} {F : κ → Set ((σ ⊕ Fin 3) → ℝ)}
    (hD : RD D) (hV : RD V) (hF : ∀ i,RD (F i))
    (z ref y₀ z₀ : MvPolynomial σ ℝ) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b w : ℝ} {d v : Plane → ℝ} {E : Set Plane}
      {keep : Plane → Prop} {sOut DOut n : ℕ} (p : σ → ℝ),
      let γ := horizontalSeed (eval p z)
      let R := Ioo a b ×ˢ Ioo (-w) w
      (Q : TransverseCollarGeometry γ γ d v E keep a b a b w sOut DOut n) →
      a<b → 0<w →
      (∀ s∈Ioo a b,γ s∈E) → ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      RealizesOn D p d E → RealizesOn V p v E →
      ∀ (f : κ → Plane → ℝ) (B : ParabolicFieldIndex κ → ℝ),
      (∀ i,RealizesOn (F i) p (f i) E) → (∀ i,ContDiffOn ℝ ∞ (f i) E) →
      (∀ i q,q∈R → |parabolicFields f id (fun _ => eval p z) (d ∘ γ) (v ∘ γ) (fun _ => 1)
        (eval p ref) (eval p y₀) (eval p z₀) i q|≤B i) →
      ∀ U : ℝ, (∀ q∈R, |derivY (parabolicFields f id (fun _ => eval p z) (d ∘ γ) (v ∘ γ) (fun _ => 1)
        (eval p ref) (eval p y₀) (eval p z₀) (Sum.inl parent)) q|≤U) →
      Nonempty (RelativeJointGerm N γ d v a b w C n (fun x => (Q.differential x).det) f B
        (eval p ref) (eval p y₀) (eval p z₀) parent U) := by
  let X := longitudinalIdentityGraph σ
  let Y := parameterCurveGraph σ z
  let α := parameterCurveGraph σ 1
  let seedD := embeddedSeedFieldGraph D X Y
  let seedV := embeddedSeedFieldGraph V X Y
  let J := parabolicAugmentedReadout F X Y seedD seedV α ref y₀ z₀
  have hX : RD X := longitudinalIdentityGraph_definable
  have hY : RD Y := parameterCurveGraph_definable z
  have hGD : RD seedD := embeddedSeedFieldGraph_definable hD hX hY
  have hGV : RD seedV := embeddedSeedFieldGraph_definable hV hX hY
  obtain ⟨C,hC,hPrep⟩ := prepare_joint_relative_cap_germ hDD hCell hHardt hQE N parent J
    (parabolicAugmentedReadout_definable hF hX hY hGD hGV (parameterCurveGraph_definable _) _ _ _)
  refine ⟨C,hC,?_⟩
  intro a b w d v E keep sOut DOut n p γ R Q hab hw hSeed hd hv hD' hV' f B hF' hFsm hAmp U hU
  have hX' (s : ℝ) (_ : s∈Ioo a b) (t : ℝ) : Sum.elim p ![s,t]∈X ↔ t=id s :=
    longitudinalIdentityGraph_realize p s t
  have hY' (s : ℝ) (_ : s∈Ioo a b) (t : ℝ) : Sum.elim p ![s,t]∈Y ↔ t=eval p z :=
    parameterCurveGraph_realize z p s t
  have hAlpha (s : ℝ) (_ : s∈Ioo a b) (t : ℝ) : Sum.elim p ![s,t]∈α ↔ t=(1:ℝ) := by
    simpa only [map_one] using parameterCurveGraph_realize (1 : MvPolynomial σ ℝ) p s t
  have hDF := embeddedSeedFieldGraph_realize hD' hX' hY' hSeed
  have hVF := embeddedSeedFieldGraph_realize hV' hX' hY' hSeed
  have hγ : ContDiffOn ℝ ∞ γ (Ioo a b) := contDiff_id.contDiffOn.prodMk contDiffOn_const
  have hSD := hd.comp hγ hSeed
  have hSV := hv.comp hγ hSeed
  have hD₀ (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ (d ∘ γ) s :=
    (hSD.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hV₀ (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ (v ∘ γ) s :=
    (hSV.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hDet (x : Plane) (hx : x∈R) :
      parabolicJacobian (fun _ => 1) (d ∘ γ) (v ∘ γ) (fun _ => eval p z) x≠0 := by
    have h' : (![x.1,x.2] : Coordinates)∈fluxRectangle a b w := hx
    have hh := horizontal_cap_det_readout Q hD₀ hV₀ _ h'
    have hm := Q.det_lower _ h'
    have he : parabolicJacobian (fun _ => 1) (d ∘ γ) (v ∘ γ) (fun _ => eval p z) x =
        horizontalCapDeterminant (eval p z) d v x.1 x.2 := by
      simp [parabolicJacobian,horizontalCapDeterminant,γ,Function.comp_def]
    rw [he,← (show (Q.differential ![x.1,x.2]).det=horizontalCapDeterminant (eval p z) d v x.1 x.2 from hh)]
    linarith
  have hMap : MapsTo (parabolicBaseMap id (fun _ => eval p z) (d ∘ γ) (v ∘ γ)) R E :=
    fun x hx => (Q.inside ![x.1,x.2] (show ![x.1,x.2]∈fluxRectangle a b w from hx)).1
  have hNe : ∀ x∈Ioo a b,(1:ℝ)≠0 := fun _ _ => one_ne_zero
  obtain ⟨G,hG,hGR,hIM,hGA,hRes⟩ := hPrep Q hab hw hD₀ hV₀ p f B
    (eval p ref) (eval p y₀) (eval p z₀)
    (parabolic_input_fields_smooth contDiff_id.contDiffOn contDiffOn_const hSD hSV contDiffOn_const
      hNe hDet hFsm hMap _ _ _)
    (parabolicAugmentedReadout_realize hF' hX' hY' hDF hVF hAlpha hNe hDet hMap _ _ _)
    hAmp U hU
  exact ⟨⟨⟨G,hG,hGR,hIM,hGA,fun q hq => ⟨(hRes q hq).1,(hRes q hq).2.1,(hRes q hq).2.2.1⟩⟩,
    fun q hq => (hRes q hq).2.2.2⟩⟩

theorem prepare_original_slot_flux_germ_relative
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (parent : κ) {M αGraph : Set ((σ ⊕ Fin 2) → ℝ)} {D V : Set ((σ ⊕ Fin 3) → ℝ)}
    {F : κ → Set ((σ ⊕ Fin 3) → ℝ)}
    (hM : RD M) (hαGraph : RD αGraph) (hD : RD D) (hV : RD V) (hF : ∀ i,RD (F i))
    (ref y₀ z₀ : MvPolynomial σ ℝ) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b w : ℝ} {Γ : ℝ → ℝ} {d v : Plane → ℝ}
      {E : Set Plane} {keep : Plane → Prop} {pos : Bool} {sOut DOut n : ℕ},
      let α := transverseResidual Γ d
      let ell := flux α a b
      let R := Ioo a b ×ˢ Ioo (-w) w
      (S : TransverseSeed Γ d a b pos) →
      (Q : TransverseCollarGeometry S.point (fun z => (Γ z,z)) d v E keep 0 ell a b w sOut DOut n) →
      IntervalIntegrable α volume a b → ContDiffOn ℝ ∞ α (Ioo a b) →
      (∀ z∈Ioo a b,residualSign (α z) pos) → 0<ell → 0<w →
      ContDiffOn ℝ ∞ Γ (Ioo a b) → ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      graphArc a b Γ⊆E →
      ∀ (p : σ → ℝ) (f : κ → Plane → ℝ) (B : ParabolicFieldIndex κ → ℝ),
      Curve M p Γ a b → Curve αGraph p α a b →
      RealizesOn D p d E → RealizesOn V p v E → (∀ i,RealizesOn (F i) p (f i) E) →
      (∀ i,ContDiffOn ℝ ∞ (f i) E) →
      (∀ i q,q∈R → |parabolicFields f Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) α
        (eval p ref) (eval p y₀) (eval p z₀) i q|≤B i) →
      ∀ U : ℝ, (∀ q∈R, |derivY (parabolicFields f Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) α
        (eval p ref) (eval p y₀) (eval p z₀) (Sum.inl parent)) q|≤U) →
      Nonempty (RelativeJointGerm N S.point d v 0 ell w C n (fun x => (Q.differential x).det) f B
        (eval p ref) (eval p y₀) (eval p z₀) parent U) := by
  let Y := longitudinalIdentityGraph σ
  let seedD := embeddedSeedFieldGraph D M Y
  let seedV := embeddedSeedFieldGraph V M Y
  let J := parabolicAugmentedReadout F M Y seedD seedV αGraph ref y₀ z₀
  have hY : RD Y := longitudinalIdentityGraph_definable
  have hGD : RD seedD := embeddedSeedFieldGraph_definable hD hM hY
  have hGV : RD seedV := embeddedSeedFieldGraph_definable hV hM hY
  obtain ⟨C,hC,hPrep⟩ := prepare_joint_relative_flux_germ hDD hCell hHardt hQE N parent J (curveAsField αGraph)
    (parabolicAugmentedReadout_definable hF hM hY hGD hGV hαGraph _ _ _) (curveAsField_definable hαGraph)
  refine ⟨C,hC,?_⟩
  intro a b w Γ d v E keep pos sOut DOut n α ell R S Q hI hα hSign hell hw hΓ hd hv hSeed p f B hM' hAlpha
    hD' hV' hF' hFsm hAmp U hU
  have hY' : Curve Y p id a b := fun s _ y => longitudinalIdentityGraph_realize p s y
  have hSeed' (z : ℝ) (hz : z∈Ioo a b) : (Γ z,z)∈E := hSeed ⟨hz,rfl⟩
  have hDF := embeddedSeedFieldGraph_realize hD' hM' hY' hSeed'
  have hVF := embeddedSeedFieldGraph_realize hV' hM' hY' hSeed'
  have hSD : ContDiffOn ℝ ∞ (fun z => d (Γ z,z)) (Ioo a b) :=
    hd.comp (hΓ.prodMk contDiff_id.contDiffOn) hSeed'
  have hSV : ContDiffOn ℝ ∞ (fun z => v (Γ z,z)) (Ioo a b) :=
    hv.comp (hΓ.prodMk contDiff_id.contDiffOn) hSeed'
  have hD₀ (z : ℝ) (hz : z∈Ioo a b) : DifferentiableAt ℝ (fun z => d (Γ z,z)) z :=
    (hSD.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hV₀ (z : ℝ) (hz : z∈Ioo a b) : DifferentiableAt ℝ (fun z => v (Γ z,z)) z :=
    (hSV.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hInput (x : Plane) (hx : x∈R) :
      (![S.clock.val x.1,x.2] : Coordinates)∈fluxRectangle 0 ell w := by
    have h := S.clock.val.map_source (show x.1∈S.clock.val.source by rw [S.clock.property.1]; exact hx.1)
    exact ⟨by simpa only [S.clock.property.2.1] using h,hx.2⟩
  have hleft (x : Plane) (hx : x∈R) : S.clock.val.symm (S.clock.val x.1)=x.1 :=
    S.clock.val.left_inv (by rw [S.clock.property.1]; exact hx.1)
  have hDet (x : Plane) (hx : x∈R) :
      parabolicJacobian α (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) id x≠0 := by
    have hh := flux_collar_det_readout S Q hD₀ hV₀ _ (hInput x hx)
    have hm := Q.det_lower _ (hInput x hx)
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,hleft x hx,Prod.mk.eta] at hh
    rw [← hh]
    linarith
  have hMap : MapsTo (parabolicBaseMap Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z))) R E := by
    intro x hx
    have he := S.graph x.1 hx.1
    have h := (Q.inside _ (hInput x hx)).1
    simpa only [collarPoint,collarMap,Matrix.cons_val_zero,Matrix.cons_val_one,he,parabolicBaseMap,id_eq] using h
  have hNe (z : ℝ) (hz : z∈Ioo a b) : α z≠0 := unit_flux_nonzero (hSign z hz)
  obtain ⟨G,hG,hGR,hIM,hGA,hRes⟩ := hPrep S Q hI hα hSign hell hw hD₀ hV₀ p f B
    (eval p ref) (eval p y₀) (eval p z₀)
    (parabolic_input_fields_smooth hΓ contDiff_id.contDiffOn hSD hSV hα hNe hDet hFsm hMap _ _ _)
    (parabolicAugmentedReadout_realize hF' hM' hY' hDF hVF hAlpha hNe hDet hMap _ _ _)
    (curveAsField_readout hAlpha) hAmp U hU
  refine ⟨⟨⟨G,hG,hGR,hIM,?_,?_⟩,?_⟩⟩
  · simpa only [sub_zero] using hGA
  · intro q hq
    have h := hRes q hq
    simpa only [sub_zero] using And.intro h.1 (And.intro h.2.1 h.2.2.1)
  · intro q hq
    simpa only [sub_zero] using (hRes q hq).2.2.2


end

end PaperI.CommonNullAssignment
