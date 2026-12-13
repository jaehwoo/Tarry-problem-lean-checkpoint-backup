import PaperILean.CommonNullParabolicAssembly
import PaperILean.CommonNullUniformCenteredGerm

/-! Read the actual centered germ on the same parameter set in the
indexed certificate. Its exponent is uniform before the phase. -/

namespace PaperI.CommonNullAssignment

open Set
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.ParabolicCollar PaperI.ShortProjectionCaps

noncomputable section

theorem actual_parabolic_certificate_centered (C : ℝ)
    (ratePow mPow sizePow K N : ℕ) :
    ∃ es : ℕ, ∀ {ι κ : Type} [DecidableEq ι] [Fintype κ]
      {γ : ℝ → Plane} {d v c : Plane → ℝ} {f : κ → Plane → ℝ} {B : κ → ℝ}
      {a b P δ M m s₀ w U Λ : ℝ} {parent : κ} {e framePow n : ℕ} {X : NullScale}
      {E : Set Plane} {retain : Plane → Prop} {frame : Plane → Fin 6 → ℝ}
      {det : Coordinates → ℝ} {A ν : ℝ → ℝ} {patch : NullPatch d v}
      {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ},
      1≤C → 2≤P → 1≤m → m≤P^mPow → 0≤δ → δ≤1 →
      4*m<M → P^ratePow*δ*(2*m)≤Real.log 2 → P^ratePow*δ*m^3≤1/16 →
      0<w → w≤m → w≤X.L → b-a≤X.L → 0<b-a → X.L≤P^sizePow*(b-a) → (P^K)⁻¹≤2*w →
      s₀∈Ioo a b →
      (∀ s∈Ioo a b,CertifiedBox P δ M ratePow framePow E d v frame (γ s)) →
      (∀ r∈Ioo a b,HasDerivAt (fun s => (γ s).1) (A r) r ∧
        HasDerivAt (fun s => (γ s).2) (ν r) r ∧ A r-d (γ r)*ν r=1 ∧ |ν r|≤1) →
      ContDiffOn ℝ ∞ γ (Ioo a b) → ContDiffOn ℝ ∞ (d ∘ γ) (Ioo a b) →
      ContDiffOn ℝ ∞ (v ∘ γ) (Ioo a b) →
      (R : ActualPreparedParabolic N e n γ d v c a b w C P Λ E retain X patch f B
        (preparedSeedAmplitudes B (P^ratePow) X.L) det (d (γ s₀))
        ((γ s₀).1-d (γ s₀)*(γ s₀).2) (γ s₀).2 parent U labels rep fixed) →
      ∀ q∈R.certificate.prepared.goodParam,
        CenteredGermBounds (fun s => (γ s).1) (fun s => (γ s).2) (d ∘ γ) (v ∘ γ)
          (fun x : Plane => (det ![x.1,x.2])⁻¹) q.1 q.2 (d (parabolicEval γ d v q)) P X.L δ es N := by
  obtain ⟨es,hCenter⟩ := uniformly_prepared_actual_centered_germ C ratePow mPow sizePow K N
  refine ⟨es,?_⟩
  intro ι κ _ _ γ d v c f B a b P δ M m s₀ w U Λ parent e framePow n X E retain frame det A ν patch
    labels rep fixed hC hP hm hmP hδ hδ₁ hM hSmall hSmall₃ hw hwm hwL hLen hLen₀ hLen' hw'
    hs₀ hBox hSeed hγ hd hv R q hq
  exact hCenter hC hP X.L_one hm hmP hδ hδ₁ hM hSmall hSmall₃ hw hwm hwL hLen hLen₀ hLen' hw'
    hs₀ hBox hSeed hγ hd hv R.germ.base q (R.same_good ▸ hq)

end

end PaperI.CommonNullAssignment
