import PaperILean.CommonNullUniformFormats
import PaperILean.CommonNullSeedGermBridge

/-! Both literal parabolic branches use a single graph family fixed
before the phase and then read its actual seed and scalar values. -/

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

structure JointGermPreparation {κ : Type} [Fintype κ] (N : ℕ)
    (γ : ℝ → Plane) (d v : Plane → ℝ) (a b w C : ℝ) (n : ℕ)
    (det : Coordinates → ℝ) (F : κ → Plane → ℝ) (B : ParabolicFieldIndex κ → ℝ)
    (ref y₀ z₀ : ℝ) where
  good : Set Plane
  borel : MeasurableSet good
  contained : good⊆Ioo a b ×ˢ Ioo (-w) w
  physical_borel : MeasurableSet (parabolicEval γ d v '' good)
  physical_area : ENNReal.ofReal ((b-a)*w)≤(2*(n:ℝ≥0∞))*volume (parabolicEval γ d v '' good)
  bounds : ∀ q∈good,
    let A := fun s => (γ s).1-ref*(γ s).2-y₀
    let Hb := fun s => (γ s).2-z₀
    let D := fun s => d (γ s)-ref
    let v' := v ∘ γ
    (∀ i j k,j+k≤N → |mixedJet (F i ∘ parabolicEval γ d v) j k q|
        ≤ C*B (Sum.inl i)/((b-a)^j*(2*w)^k)) ∧
      (∀ j,j≤N → |iteratedDeriv j A q.1|≤C*B (Sum.inr 0)/(b-a)^j ∧
        |iteratedDeriv j Hb q.1|≤C*B (Sum.inr 1)/(b-a)^j ∧
        |iteratedDeriv j D q.1|≤C*B (Sum.inr 2)/(b-a)^j ∧
        |iteratedDeriv j v' q.1|≤C*B (Sum.inr 3)/(b-a)^j) ∧
      ∀ j k,j+k≤N → |mixedJet (fun x : Plane => (det ![x.1,x.2])⁻¹) j k q|
        ≤ C*B (Sum.inr 4)/((b-a)^j*(2*w)^k)

/-- Formulas for the physical scalars, four seed fields and true inverse
determinant use only the incoming fixed graphs and fixed parameter positions. -/
theorem prepare_original_slot_flux_germ
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) {M αGraph : Set ((σ ⊕ Fin 2) → ℝ)} {D V : Set ((σ ⊕ Fin 3) → ℝ)}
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
      Nonempty (JointGermPreparation N S.point d v 0 ell w C n (fun x => (Q.differential x).det) f B
        (eval p ref) (eval p y₀) (eval p z₀)) := by
  let Y := longitudinalIdentityGraph σ
  let seedD := embeddedSeedFieldGraph D M Y
  let seedV := embeddedSeedFieldGraph V M Y
  let J := parabolicAugmentedReadout F M Y seedD seedV αGraph ref y₀ z₀
  have hY : RD Y := longitudinalIdentityGraph_definable
  have hGD : RD seedD := embeddedSeedFieldGraph_definable hD hM hY
  have hGV : RD seedV := embeddedSeedFieldGraph_definable hV hM hY
  obtain ⟨C,hC,hPrep⟩ := prepare_joint_intrinsic_flux_germ hDD hCell hHardt hQE N J (curveAsField αGraph)
    (parabolicAugmentedReadout_definable hF hM hY hGD hGV hαGraph _ _ _) (curveAsField_definable hαGraph)
  refine ⟨C,hC,?_⟩
  intro a b w Γ d v E keep pos sOut DOut n α ell R S Q hI hα hSign hell hw hΓ hd hv hSeed p f B hM' hAlpha
    hD' hV' hF' hFsm hAmp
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
    (curveAsField_readout hAlpha) hAmp
  refine ⟨⟨G,hG,hGR,hIM,?_,?_⟩⟩
  · simpa only [sub_zero] using hGA
  · simpa only [sub_zero] using hRes

end

end PaperI.CommonNullAssignment
