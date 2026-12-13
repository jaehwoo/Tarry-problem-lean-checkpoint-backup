import PaperILean.CommonNullJointPhysical
import PaperILean.CommonNullRawAmplitudes

/-! Read the capsule germ from physical graphs on the original buffered
horizontal cap. Four coefficient values extend the original parameters. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def extendFieldCoefficients {σ β : Type} (F : Set ((σ ⊕ Fin 3) → ℝ)) :
    Set (((σ ⊕ β) ⊕ Fin 3) → ℝ) :=
  {q | q ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∈ F}

theorem extendFieldCoefficients_definable {σ β : Type} {F : Set ((σ ⊕ Fin 3) → ℝ)}
    (hF : RD F) : RD (extendFieldCoefficients (β:=β) F) := hF.preimage_comp _

theorem extendFieldCoefficients_realize {σ β : Type} {F : Set ((σ ⊕ Fin 3) → ℝ)}
    {p : σ → ℝ} {f : Plane → ℝ} {E : Set Plane} (hF : RealizesOn F p f E) (q : β → ℝ) :
    RealizesOn (extendFieldCoefficients F) (Sum.elim p q) f E := by
  intro x hx y
  change ((Sum.elim (Sum.elim p q) ![x.1,x.2,y]) ∘ _)∈F ↔ _
  have h : (Sum.elim (Sum.elim p q) ![x.1,x.2,y]) ∘
      Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr = Sum.elim p ![x.1,x.2,y] := by
    funext i
    cases i <;> rfl
  rw [h]
  exact hF x hx y

theorem prepare_actual_buffered_cap_germ
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) {D V : Set ((σ ⊕ Fin 3) → ℝ)} {F : κ → Set ((σ ⊕ Fin 3) → ℝ)}
    (hD : RD D) (hV : RD V) (hF : ∀ i,RD (F i)) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b z w L P δ M : ℝ} {d v : Plane → ℝ} {E : Set Plane}
      {keep : Plane → Prop} {frame : Plane → Fin 6 → ℝ} {sOut DOut n ratePow framePow : ℕ},
      let γ := horizontalSeed z
      let s₀ := (a+b)/2
      let ref := d (γ s₀)
      let y₀ := (γ s₀).1-ref*(γ s₀).2
      let z₀ := (γ s₀).2
      (Q : TransverseCollarGeometry γ γ d v E keep a b a b w sOut DOut n) →
      2≤P → δ≤1 → a<b → 0<w → 1≤L → b-a≤L →
      (∀ s∈Ioo a b,CertifiedBox P δ M ratePow framePow E d v frame (γ s)) →
      ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      ∀ (p : σ → ℝ) (f : κ → Plane → ℝ) (B : κ → ℝ),
      RealizesOn D p d E → RealizesOn V p v E →
      (∀ i,RealizesOn (F i) p (f i) E) → (∀ i,ContDiffOn ℝ ∞ (f i) E) →
      (∀ i q,q∈E → |f i q|≤B i) →
      Nonempty (JointGermPreparation N γ d v a b w C n (fun x => (Q.differential x).det) f
        (preparedSeedAmplitudes B (P^ratePow) L) ref y₀ z₀) := by
  let σ' := σ ⊕ Fin 4
  let D' := extendFieldCoefficients (β:=Fin 4) D
  let V' := extendFieldCoefficients (β:=Fin 4) V
  let F' := fun i => extendFieldCoefficients (β:=Fin 4) (F i)
  obtain ⟨C,hC,hPrep⟩ := prepare_original_cap_germ_from_physical_lists hDD hCell hHardt hQE N
    (D:=D') (V:=V') (F:=F') (extendFieldCoefficients_definable hD)
    (extendFieldCoefficients_definable hV) (fun i => extendFieldCoefficients_definable (hF i))
    (X (Sum.inr 0)) (X (Sum.inr 1)) (X (Sum.inr 2)) (X (Sum.inr 3))
  refine ⟨C,hC,?_⟩
  intro a b z w L P δ M d v E keep frame sOut DOut n ratePow framePow γ s₀ ref y₀ z₀ Q
    hP hδ hab hw hL hLen box hd hv p f B hd' hv' hF' hf hAmp
  let u : Fin 4 → ℝ := ![z,ref,y₀,z₀]
  let p' : σ' → ℝ := Sum.elim p u
  have h₀ : s₀∈Ioo a b := ⟨by dsimp [s₀]; linarith,by dsimp [s₀]; linarith⟩
  have hP₁ : 1≤P := by linarith
  have hU : 1≤P^ratePow := one_le_pow₀ hP₁
  have hΓ (s : ℝ) (hs : s∈Ioo a b) : γ s∈E := (box s hs).carrier_subset (box s hs).mem_carrier
  have hγ : ContDiffOn ℝ ∞ γ (Ioo a b) := contDiff_id.contDiffOn.prodMk contDiffOn_const
  have hSD := hd.comp hγ hΓ
  have hSV := hv.comp hγ hΓ
  have hD₀ (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ (d ∘ γ) s :=
    (hSD.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hV₀ (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ (v ∘ γ) s :=
    (hSV.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hRate (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ d (γ s) ∧
      fderiv ℝ d (γ s) (d (γ s),1)=v (γ s) ∧
      |fderiv ℝ d (γ s) (1,0)|≤P^ratePow ∧ |v (γ s)|≤P^ratePow := by
    obtain ⟨hd₁,_,hZ,hY,_,_,hV₁⟩ := (box s hs).small_rates (γ s) (box s hs).mem_carrier
    exact ⟨hd₁.differentiableAt (by simp),hZ,hY.trans (mul_le_of_le_one_right (by positivity) hδ),hV₁⟩
  have hAmp' := prepared_cap_input_amplitudes Q hU hL hLen h₀ hD₀ hV₀ hRate hAmp
  have start := hPrep (a:=a) (b:=b) (w:=w) (d:=d) (v:=v) (E:=E) (keep:=keep)
    (sOut:=sOut) (DOut:=DOut) (n:=n) p'
  let result (z r y v₀ : ℝ) :=
    let γ := horizontalSeed z
    ∀ (Q : TransverseCollarGeometry γ γ d v E keep a b a b w sOut DOut n),
    (∀ s∈Ioo a b,γ s∈E) →
    (∀ i q,q∈Ioo a b ×ˢ Ioo (-w) w →
      |parabolicFields f id (fun _ => z) (d ∘ γ) (v ∘ γ) (fun _ => 1) r y v₀ i q|≤
        preparedSeedAmplitudes B (P^ratePow) L i) →
    Nonempty (JointGermPreparation N γ d v a b w C n (fun x => (Q.differential x).det) f
      (preparedSeedAmplitudes B (P^ratePow) L) r y v₀)
  have h : result (eval p' (X (Sum.inr 0))) (eval p' (X (Sum.inr 1)))
      (eval p' (X (Sum.inr 2))) (eval p' (X (Sum.inr 3))) := by
    intro Q' hh hAmp''
    exact start Q' hab hw hh hd hv (extendFieldCoefficients_realize hd' u)
      (extendFieldCoefficients_realize hv' u) f (preparedSeedAmplitudes B (P^ratePow) L)
      (fun i => extendFieldCoefficients_realize (hF' i) u) hf hAmp''
  have he (i : Fin 4) : eval p' (X (Sum.inr i))=u i := by rw [eval_X]; rfl
  rw [he,he,he,he] at h
  exact h Q hΓ hAmp'

end

end PaperI.CommonNullAssignment
