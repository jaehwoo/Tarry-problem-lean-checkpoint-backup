import PaperILean.CommonNullCapGermFromCore

/-! Bind the raw analytic preparation to the actual buffered signed
graph, its flux interval and its physical scalar list. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def extendCurveCoefficients {σ β : Type} (F : Set ((σ ⊕ Fin 2) → ℝ)) :
    Set (((σ ⊕ β) ⊕ Fin 2) → ℝ) :=
  {q | q ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∈ F}

theorem extendCurveCoefficients_definable {σ β : Type} {F : Set ((σ ⊕ Fin 2) → ℝ)}
    (hF : RD F) : RD (extendCurveCoefficients (β:=β) F) := hF.preimage_comp _

theorem extendCurveCoefficients_realize {σ β : Type} {F : Set ((σ ⊕ Fin 2) → ℝ)}
    {p : σ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ s∈Ioo a b,∀ x,Sum.elim p ![s,x]∈F ↔ x=f s) (q : β → ℝ) :
    ∀ s∈Ioo a b,∀ x,Sum.elim (Sum.elim p q) ![s,x]∈extendCurveCoefficients F ↔ x=f s := by
  intro s hs x
  change ((Sum.elim (Sum.elim p q) ![s,x]) ∘ _)∈F ↔ _
  have h : (Sum.elim (Sum.elim p q) ![s,x]) ∘
      Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr = Sum.elim p ![s,x] := by
    funext i
    cases i <;> rfl
  rw [h]
  exact hF s hs x

theorem prepare_actual_buffered_flux_germ
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) {G A : Set ((σ ⊕ Fin 2) → ℝ)} {D V : Set ((σ ⊕ Fin 3) → ℝ)}
    {F : κ → Set ((σ ⊕ Fin 3) → ℝ)} (hG : RD G) (hA : RD A)
    (hD : RD D) (hV : RD V) (hF : ∀ i,RD (F i)) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b w L P δ M : ℝ} {Γ : ℝ → ℝ} {d v : Plane → ℝ}
      {E : Set Plane} {keep : Plane → Prop} {pos : Bool}
      {frame : Plane → Fin 6 → ℝ} {sOut DOut n ratePow framePow : ℕ},
      let α := transverseResidual Γ d
      let ell := flux α a b
      (S : TransverseSeed Γ d a b pos) →
      (Q : TransverseCollarGeometry S.point (fun z => (Γ z,z)) d v E keep 0 ell a b w sOut DOut n) →
      2≤P → δ≤1 → 0<ell → 0<w → 1≤L → ell≤L →
      IntervalIntegrable α volume a b → ContDiffOn ℝ ∞ α (Ioo a b) →
      (∀ z∈Ioo a b,residualSign (α z) pos) → ContDiffOn ℝ ∞ Γ (Ioo a b) →
      (∀ s∈Ioo 0 ell,CertifiedBox P δ M ratePow framePow E d v frame (S.point s)) →
      ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      ∀ (p : σ → ℝ) (f : κ → Plane → ℝ) (B : κ → ℝ),
      (∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈G ↔ y=Γ z) →
      (∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈A ↔ y=α z) →
      RealizesOn D p d E → RealizesOn V p v E →
      (∀ i,RealizesOn (F i) p (f i) E) → (∀ i,ContDiffOn ℝ ∞ (f i) E) →
      (∀ i q,q∈E → |f i q|≤B i) →
      let q₀ := S.point (ell/2)
      Nonempty (JointGermPreparation N S.point d v 0 ell w C n (fun x => (Q.differential x).det) f
        (preparedSeedAmplitudes B (P^ratePow) L) (d q₀) (q₀.1-d q₀*q₀.2) q₀.2) := by
  let σ' := σ ⊕ Fin 3
  let G' := extendCurveCoefficients (β:=Fin 3) G
  let A' := extendCurveCoefficients (β:=Fin 3) A
  let D' := extendFieldCoefficients (β:=Fin 3) D
  let V' := extendFieldCoefficients (β:=Fin 3) V
  let F' := fun i => extendFieldCoefficients (β:=Fin 3) (F i)
  obtain ⟨C,hC,hPrep⟩ := prepare_original_slot_flux_germ hDD hCell hHardt hQE N
    (M:=G') (αGraph:=A') (D:=D') (V:=V') (F:=F')
    (extendCurveCoefficients_definable hG) (extendCurveCoefficients_definable hA)
    (extendFieldCoefficients_definable hD) (extendFieldCoefficients_definable hV)
    (fun i => extendFieldCoefficients_definable (hF i)) (X (Sum.inr 0)) (X (Sum.inr 1)) (X (Sum.inr 2))
  refine ⟨C,hC,?_⟩
  intro a b w L P δ M Γ d v E keep pos frame sOut DOut n ratePow framePow α ell S Q
    hP hδ hEll hw hL hLen hInt hα hs hΓ box hd hv p f B hG' hA' hd' hv' hF' hf hAmp q₀
  let u : Fin 3 → ℝ := ![d q₀,q₀.1-d q₀*q₀.2,q₀.2]
  let p' : σ' → ℝ := Sum.elim p u
  have h₀ : ell/2∈Ioo 0 ell := ⟨by linarith,by linarith⟩
  have hU : 1≤P^ratePow := one_le_pow₀ (by linarith)
  have hArc : graphArc a b Γ⊆E := by
    rintro ⟨y,z⟩ ⟨hz,hy⟩
    have h := S.clock.val.map_source (show z∈S.clock.val.source by rw [S.clock.property.1]; exact hz)
    have hx : S.clock.val z∈Ioo 0 ell := by simpa only [S.clock.property.2.1] using h
    have hb := (box _ hx).carrier_subset (box _ hx).mem_carrier
    rw [S.graph _ hz] at hb
    change y=Γ z at hy
    rw [hy]
    exact hb
  have hSeed₀ (z : ℝ) (hz : z∈Ioo a b) : (Γ z,z)∈E := hArc ⟨hz,rfl⟩
  have hGeo := hΓ.prodMk contDiff_id.contDiffOn
  have hSD := hd.comp hGeo hSeed₀
  have hSV := hv.comp hGeo hSeed₀
  have hD₀ (z : ℝ) (hz : z∈Ioo a b) : DifferentiableAt ℝ (fun z => d (Γ z,z)) z :=
    (hSD.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hV₀ (z : ℝ) (hz : z∈Ioo a b) : DifferentiableAt ℝ (fun z => v (Γ z,z)) z :=
    (hSV.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hRate (s : ℝ) (hs : s∈Ioo 0 ell) : DifferentiableAt ℝ d (S.point s) ∧
      fderiv ℝ d (S.point s) (d (S.point s),1)=v (S.point s) ∧
      |fderiv ℝ d (S.point s) (1,0)|≤P^ratePow ∧ |v (S.point s)|≤P^ratePow := by
    obtain ⟨hd₁,_,hZ,hY,_,_,hV₁⟩ := (box s hs).small_rates (S.point s) (box s hs).mem_carrier
    exact ⟨hd₁.differentiableAt (by simp),hZ,hY.trans (mul_le_of_le_one_right (by positivity) hδ),hV₁⟩
  have hAmp' := prepared_flux_input_amplitudes S Q hU hL hLen h₀ hD₀ hV₀ hRate hAmp
  have start := hPrep S Q hInt hα hs hEll hw hΓ hd hv hArc p' f (preparedSeedAmplitudes B (P^ratePow) L)
    (extendCurveCoefficients_realize hG' u) (extendCurveCoefficients_realize hA' u)
    (extendFieldCoefficients_realize hd' u) (extendFieldCoefficients_realize hv' u)
    (fun i => extendFieldCoefficients_realize (hF' i) u) hf
  simp only [eval_X] at start
  have hSlot₀ : p' (Sum.inr 0)=d q₀ := rfl
  have hSlot₁ : p' (Sum.inr 1)=q₀.1-d q₀*q₀.2 := rfl
  have hSlot₂ : p' (Sum.inr 2)=q₀.2 := rfl
  rw [hSlot₀,hSlot₁,hSlot₂] at start
  exact start hAmp'

end

end PaperI.CommonNullAssignment
