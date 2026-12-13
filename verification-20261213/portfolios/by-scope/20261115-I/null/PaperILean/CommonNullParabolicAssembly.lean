import PaperILean.CommonNullOriginalParabolicGerm
import PaperILean.CommonNullReplacePreparation

/-! The indexed paths and fixed-frame endpoints are retained when the
same patch is prepared with its literal original parent scalar list. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.Preparation PaperI.ParabolicCollar
open PaperI.ShortProjectionCaps PaperII.EndpointRangesWhole

noncomputable section

structure ActualPreparedParabolic {ι κ : Type} [DecidableEq ι] [Fintype κ]
    (N e n : ℕ) (γ : ℝ → Plane) (d v c : Plane → ℝ)
    (a b w C P Λ : ℝ) (E : Set Plane) (keep : Plane → Prop)
    (X : NullScale) (patch : NullPatch d v) (f : κ → Plane → ℝ)
    (B : κ → ℝ) (BJ : ParabolicFieldIndex κ → ℝ) (det : Coordinates → ℝ)
    (ref y₀ z₀ : ℝ) (parent : κ) (U : ℝ)
    (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ) where
  germ : RelativeJointGerm N γ d v a b w C n det f BJ ref y₀ z₀ parent U
  certificate : IndexedPreparedPatch d v c N P Λ e E keep X f B labels rep fixed
  patch_eq : certificate.prepared.patch = patch
  same_good : certificate.prepared.goodParam = germ.base.good
  longitudinal_eq : certificate.prepared.longitudinal = b-a
  transverse_eq : certificate.prepared.transverse = 2*w
  fixed_ranges : ∀ i∈labels,∀ q∈patch.region,
    let g := fixedEndpointFrame (fixed i) c d q
    |g 5|≤P^e*X.L ∧ |g 3|≤P^e*X.L ∧ |g 4|+|g 4-g 3*g 5|≤P^e*X.L^2

theorem assemble_actual_prepared_parabolic {ι κ₀ κ : Type}
    [DecidableEq ι] [Fintype κ₀] [Fintype κ]
    (C : ℝ) (n e₀ scalePow : ℕ) :
    ∃ e : ℕ, ∀ {γ : ℝ → Plane} {d v c : Plane → ℝ} {F₀ : κ₀ → Plane → ℝ}
      {F : κ → Plane → ℝ} {B₀ : κ₀ → ℝ} {B : κ → ℝ} {BJ : ParabolicFieldIndex κ → ℝ}
      {a b w P Λ ref y₀ z₀ U : ℝ} {parent : κ} {N : ℕ} {det : Coordinates → ℝ}
      {E : Set Plane} {retain : Plane → Prop} {X : NullScale}
      {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ},
      2≤P → 0≤Λ → a<b → 0<w → (∀ i,0≤B i) → (∀ i,BJ (Sum.inl i)=B i) →
      volume E ≠ ⊤ → X.S≤P^scalePow*((b-a)*w) →
      (V : RelativeJointGerm N γ d v a b w C n det F BJ ref y₀ z₀ parent U) →
      (old : IndexedPreparedPatch d v c N P Λ e₀ E retain X F₀ B₀ labels rep fixed) →
      (old.prepared.patch = .transverseCollar γ a b w ∨
        ∃ z,old.prepared.patch = .cap a b z w ∧ γ=horizontalSeed z) →
      (∀ i∈labels,∀ q∈old.prepared.patch.region,
        let g := fixedEndpointFrame (fixed i) c d q
        |g 5|≤P^e₀*X.L ∧ |g 3|≤P^e₀*X.L ∧ |g 4|+|g 4-g 3*g 5|≤P^e₀*X.L^2) →
      Nonempty (ActualPreparedParabolic N (max e e₀) n γ d v c a b w C P Λ E retain X
        old.prepared.patch F B BJ det ref y₀ z₀ parent U labels rep fixed) := by
  obtain ⟨e,hReplace⟩ := replace_parabolic_preparation (ι:=ι) (κ₀:=κ₀) (κ:=κ) C n e₀ scalePow
  refine ⟨e,?_⟩
  intro γ d v c F₀ F B₀ B BJ a b w P Λ ref y₀ z₀ U parent N det E retain X labels rep fixed
    hP hΛ hab hw hB hBJ hE hArea V old hChart hRanges
  obtain ⟨new,hpatch,hgood,hLong,hTrans⟩ := hReplace hP hΛ hab hw hB hBJ hE hArea V.base old hChart
  have hP₁ : 1≤P := by linarith
  have hExp : P^e≤P^(max e e₀) := pow_le_pow_right₀ hP₁ (le_max_left ..)
  have hExp₀ : P^e₀≤P^(max e e₀) := pow_le_pow_right₀ hP₁ (le_max_right ..)
  have hLe0 : 0≤X.L := zero_le_one.trans X.L_one
  have hS0 : 0≤X.S := zero_le_one.trans X.S_one
  have hInv : (P^(max e e₀))⁻¹≤(P^e)⁻¹ := inv_anti₀ (by positivity) hExp
  let prep : PreparedPhysicalPatch d v N P (max e e₀) E retain X F B :=
    { patch := new.prepared.patch
      inside := new.prepared.inside
      admissible := new.prepared.admissible
      goodParam := new.prepared.goodParam
      goodParam_measurable := new.prepared.goodParam_measurable
      goodParam_subset := new.prepared.goodParam_subset
      goodPhysical := new.prepared.goodPhysical
      goodPhysical_eq := new.prepared.goodPhysical_eq
      goodPhysical_measurable := new.prepared.goodPhysical_measurable
      goodPhysical_subset := new.prepared.goodPhysical_subset
      area := (mul_le_mul_of_nonneg_right hInv hS0).trans new.prepared.area
      longitudinal := new.prepared.longitudinal
      transverse := new.prepared.transverse
      pos_long := new.prepared.pos_long
      pos_short := new.prepared.pos_short
      scalar_jets := fun q hq i j k hj => (new.prepared.scalar_jets q hq i j k hj).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (hB i))
          (mul_nonneg (pow_nonneg new.prepared.pos_long.le _) (pow_nonneg new.prepared.pos_short.le _))) }
  let cert : IndexedPreparedPatch d v c N P Λ (max e e₀) E retain X F B labels rep fixed :=
    ⟨prep,new.count.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp hΛ) hS0),
      fun i hi q hq => (new.path i hi q hq).mono (mul_le_mul_of_nonneg_right hExp hLe0),new.fixed_area⟩
  refine ⟨⟨V,cert,hpatch,hgood,hLong,hTrans,?_⟩⟩
  intro i hi q hq
  obtain ⟨h₁,h₂,h₃⟩ := hRanges i hi q hq
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hExp₀ hLe0),
    h₂.trans (mul_le_mul_of_nonneg_right hExp₀ hLe0),
    h₃.trans (mul_le_mul_of_nonneg_right hExp₀ (sq_nonneg _))⟩

end

end PaperI.CommonNullAssignment
