import PaperILean.CommonNullParabolicList
import PaperILean.CommonNullCertificate

/-! Image-area and relative scalar preparation are retained on the same
evaluation set in a genuine parabolic collar. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory FirstOrder
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.Preparation
open PaperI.ParabolicCollar PaperI.GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def parabolicEval (γ : ℝ → Plane) (d v : Plane → ℝ) (q : Plane) : Plane :=
  collarPoint γ d v ![q.1,q.2]

theorem prepared_parabolic_rectangle_image {a b w : ℝ} {G : Set Plane}
    (hGm : MeasurableSet G) (hG : G ⊆ Ioo a b ×ˢ Ioo (-w) w)
    (γ : ℝ → Plane) (d v : Plane → ℝ) (J : Coordinates → Coordinates →L[ℝ] Coordinates)
    (hJ : ∀ p∈fluxRectangle a b w, HasFDerivAt (collarMap γ d v) (J p) p)
    (hdet : ∀ p∈fluxRectangle a b w, (1/2 : ℝ)≤(J p).det)
    (N : ℕ) (hN : ∀ y, Finite {x | x∈fluxRectangle a b w ∧ collarMap γ d v x=y} ∧
      Nat.card {x | x∈fluxRectangle a b w ∧ collarMap γ d v x=y}≤N) :
    MeasurableSet (parabolicEval γ d v '' G) ∧
      volume G ≤ (2*(N : ℝ≥0∞))*volume (parabolicEval γ d v '' G) := by
  let pl : Coordinates ≃ᵐ Plane := MeasurableEquiv.finTwoArrow
  let H := pl ⁻¹' G
  have hHm : MeasurableSet H := pl.measurable hGm
  have hHH : H⊆fluxRectangle a b w := by
    intro p hp
    exact hG hp
  have h := prepared_collar_image_area hHm hHH _ J hJ hdet N hN
  have hV : volume H = volume G := (volume_preserving_finTwoArrow ℝ).measure_preimage hGm.nullMeasurableSet
  have he : pl '' (collarMap γ d v '' H) = parabolicEval γ d v '' G := by
    rw [image_image]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨pl y,hy,?_⟩
      have h : ![y 0,y 1] = y := by ext j; fin_cases j <;> rfl
      simp [pl,parabolicEval,collarPoint,h]
    · rintro ⟨y,hy,rfl⟩
      refine ⟨pl.symm y,?_ ,?_⟩
      · change pl (pl.symm y)∈G
        rwa [pl.apply_symm_apply]
      · change pl (collarMap γ d v (pl.symm y)) = parabolicEval γ d v y
        have h : pl.symm y = ![y.1,y.2] := by rfl
        rw [h]
        rfl
  simpa only [pl,he,hV] using h

/-- Apply I932 to all seed fields, the inverse Jacobian and the requested
chart list in their actual flux coordinate. Additional relative amplitudes
are supplied by adjoining the specified first derivatives to `f`. -/
theorem prepare_transverse_collar_fields
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    {σ ι : Type} [Finite σ] [Fintype ι] (N : ℕ)
    (F : ι → Set ((σ ⊕ Fin 3) → ℝ)) (alphaGraph : Set ((σ ⊕ Fin 3) → ℝ))
    (hF : ∀ i,RD (F i)) (hA : RD alphaGraph) :
    ∃ C : ℝ, 1≤C ∧ ∀ (p : σ → ℝ) {Γ : ℝ → ℝ} {d v : Plane → ℝ} {a b w : ℝ} {positive : Bool},
      (S : TransverseSeed Γ d a b positive) →
      let alpha := transverseResidual Γ d
      let ell := flux alpha a b
      let R := Ioo a b ×ˢ Ioo (-w) w
      let R' := Ioo 0 ell ×ˢ Ioo (-w) w
      (hi : IntervalIntegrable alpha volume a b) → (hc : ContDiffOn ℝ ∞ alpha (Ioo a b)) →
      (hs : ∀ z∈Ioo a b,residualSign (alpha z) positive) → 0<ell → 0<w →
      ∀ (f : ι → Plane → ℝ) (B : ι → ℝ),
      (∀ i,ContDiffOn ℝ ∞ (f i) R) →
      (∀ i,RealizesOn (F i) p (f i) R) → RealizesOn alphaGraph p (fun q => alpha q.1) R →
      (∀ i q,q∈R → |f i q|≤B i) →
      ∀ (J : Coordinates → Coordinates →L[ℝ] Coordinates) (m : ℕ),
      (∀ q∈fluxRectangle 0 ell w,HasFDerivAt (collarMap S.point d v) (J q) q) →
      (∀ q∈fluxRectangle 0 ell w,(1/2 : ℝ)≤(J q).det) →
      (∀ y,Finite {x | x∈fluxRectangle 0 ell w ∧ collarMap S.point d v x=y} ∧
        Nat.card {x | x∈fluxRectangle 0 ell w ∧ collarMap S.point d v x=y}≤m) →
      ∃ G : Set Plane, MeasurableSet G ∧ G⊆R' ∧
        MeasurableSet (parabolicEval S.point d v '' G) ∧
        ENNReal.ofReal (ell*w)≤(2*(m:ℝ≥0∞))*volume (parabolicEval S.point d v '' G) ∧
        ∀ q∈G,∀ i j k,j+k≤N → |mixedJet (fluxPush S.clock.val.symm (f i)) j k q|≤C*B i/(ell^j*(2*w)^k) := by
  obtain ⟨C,hC,h⟩ := prepare_actual_flux_list hDD hCell hHardt hQE N F alphaGraph hF hA
  refine ⟨C,hC,?_⟩
  intro p Γ d v a b w positive S
  dsimp only
  intro hi hc hs hell hw f B hSm hF' hA' hAmp J m hJ hD hM
  obtain ⟨G,hGm,hGR,hGA,hJets⟩ := h p f B hi hc hs S.clock hell (show -w<w by linarith) hSm hF' hA' hAmp
  obtain ⟨hm,hA⟩ := prepared_parabolic_rectangle_image hGm hGR _ _ _ J hJ hD m hM
  refine ⟨G,hGm,hGR,hm,?_ ,?_⟩
  · have hh : flux (transverseResidual Γ d) a b*w = flux (transverseResidual Γ d) a b*(w- -w)/2 := by ring
    exact (hh.symm ▸ hGA).trans hA
  · simpa only [show w- -w=2*w by ring] using hJets

end

end PaperI.CommonNullAssignment
