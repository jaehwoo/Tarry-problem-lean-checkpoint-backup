import PaperILean.CommonNullOneSlotGerm

/-! A single cap format with a parameter for its actual section height
works for every phase and every interval from I1045. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem prepare_original_cap_germ_from_physical_lists
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) {D V : Set ((σ ⊕ Fin 3) → ℝ)} {F : κ → Set ((σ ⊕ Fin 3) → ℝ)}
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
      Nonempty (JointGermPreparation N γ d v a b w C n (fun x => (Q.differential x).det) f B
        (eval p ref) (eval p y₀) (eval p z₀)) := by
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
  obtain ⟨C,hC,hPrep⟩ := prepare_joint_intrinsic_cap_germ hDD hCell hHardt hQE N J
    (parabolicAugmentedReadout_definable hF hX hY hGD hGV (parameterCurveGraph_definable _) _ _ _)
  refine ⟨C,hC,?_⟩
  intro a b w d v E keep sOut DOut n p γ R Q hab hw hSeed hd hv hD' hV' f B hF' hFsm hAmp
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
    hAmp
  exact ⟨⟨G,hG,hGR,hIM,hGA,hRes⟩⟩

end

end PaperI.CommonNullAssignment
