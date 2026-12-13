import PaperILean.CommonNullJointPhysical

/-! Refine the original geometric certificate by preparing a different
finite field list on its exact patch; the original count and paths stay in use. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ENNReal
open PaperI.BoundedCharacteristic PaperI.ParabolicCollar PaperI.ShortProjectionCaps
open PaperI.ModerateCorridor PaperII.EndpointRangesWhole

noncomputable section

theorem replace_parabolic_preparation {κ₀ κ ι : Type} [Fintype κ₀] [Fintype κ] [DecidableEq ι]
    (C : ℝ) (n e₀ scalePow : ℕ) :
    ∃ e : ℕ, ∀ {γ : ℝ → Plane} {d v c : Plane → ℝ} {F : κ → Plane → ℝ}
      {F₀ : κ₀ → Plane → ℝ} {B₀ : κ₀ → ℝ} {B : κ → ℝ} {BJ : ParabolicFieldIndex κ → ℝ}
      {a b w P Λ ref y₀ z₀ : ℝ} {N : ℕ} {det : Coordinates → ℝ}
      {E : Set Plane} {retain : Plane → Prop} {X : NullScale}
      {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ},
      2≤P → 0≤Λ → a<b → 0<w → (∀ i,0≤B i) → (∀ i,BJ (Sum.inl i)=B i) →
      volume E ≠ ⊤ → X.S≤P^scalePow*((b-a)*w) →
      (V : JointGermPreparation N γ d v a b w C n det F BJ ref y₀ z₀) →
      (old : IndexedPreparedPatch d v c N P Λ e₀ E retain X F₀ B₀ labels rep fixed) →
      (old.prepared.patch = .transverseCollar γ a b w ∨
        ∃ z,old.prepared.patch = .cap a b z w ∧ γ=horizontalSeed z) →
      ∃ out : IndexedPreparedPatch d v c N P Λ e E retain X F B labels rep fixed,
        out.prepared.patch=old.prepared.patch ∧ out.prepared.goodParam=V.good ∧
        out.prepared.longitudinal=b-a ∧ out.prepared.transverse=2*w := by
  obtain ⟨q,hq⟩ := uniform_constant_le_power (max C (2*n))
  let e := q+e₀+scalePow
  refine ⟨e,?_⟩
  intro γ d v c F F₀ B₀ B BJ a b w P Λ ref y₀ z₀ N det E retain X labels rep fixed
    hP hΛ hab hw hB hBJ hE hScale V old hChart
  let patch := old.prepared.patch
  let image := parabolicEval γ d v '' V.good
  have hDom : patch.paramDomain=Ioo a b ×ˢ Ioo (-w) w := by
    rcases hChart with h | ⟨z,h,hγ⟩ <;> change patch = _ at h <;> rw [h] <;> rfl
  have hMap : patch.evalAt=parabolicEval γ d v := by
    rcases hChart with h | ⟨z,h,hγ⟩
    · change patch = _ at h
      rw [h]
      rfl
    · change patch = _ at h
      rw [h,hγ]
      rfl
  have hRegion (x : Plane) (hx : x∈V.good) : parabolicEval γ d v x∈patch.region := by
    have ht := V.contained hx
    rcases hChart with h | ⟨z,h,hγ⟩
    · change patch = _ at h
      rw [h]
      exact ⟨![x.1,x.2],ht,rfl⟩
    · change patch = _ at h
      rw [h,hγ]
      exact ⟨![x.1,x.2],ht,rfl⟩
  have hImage : image⊆old.prepared.patch.region := by
    rintro _ ⟨x,hx,rfl⟩
    exact hRegion x hx
  have hFin : volume image≠⊤ :=
    ne_top_of_le_ne_top hE (measure_mono (hImage.trans old.prepared.inside))
  have h₁ : 1≤P := by linarith
  have hPos (k : ℕ) : 0<P^k := by positivity
  have hEq : image=patch.evalAt '' V.good := by rw [hMap]
  have hQ : C≤P^q ∧ (2*(n:ℝ))≤P^q :=
    ⟨(le_max_left _ _).trans (hq P hP),(le_max_right _ _).trans (hq P hP)⟩
  have hExp : P^e₀≤P^e := pow_le_pow_right₀ h₁ (by dsimp [e]; omega)
  have hArea : (P^e)⁻¹*X.S≤volume.real image := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)) hFin)
      V.physical_area
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat] at h
    rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab.le) hw.le)] at h
    have hv : 0≤volume.real image := ENNReal.toReal_nonneg
    apply (inv_mul_le_iff₀ (hPos e)).mpr
    calc
      _ ≤ P^scalePow*((b-a)*w) := hScale
      _ ≤ P^scalePow*((2*(n:ℝ))*volume.real image) := mul_le_mul_of_nonneg_left h (hPos _).le
      _ ≤ P^scalePow*(P^q*volume.real image) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ.2 hv) (hPos _).le
      _ = P^(q+scalePow)*volume.real image := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by dsimp [e]; omega)) hv
  let prep : PreparedPhysicalPatch d v N P e E retain X F B :=
    ⟨patch,old.prepared.inside,old.prepared.admissible,V.good,V.borel,
      hDom.symm ▸ V.contained,image,hEq,V.physical_borel,hImage,hArea,b-a,2*w,
      sub_pos.mpr hab,by positivity,fun x hx i j k hj => by
        rw [hMap]
        have h := (V.bounds x hx).1 i j k hj
        rw [hBJ] at h
        exact h.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hQ.1.trans
            (pow_le_pow_right₀ h₁ (by dsimp [e]; omega))) (hB i))
          (mul_nonneg (pow_nonneg (sub_nonneg.mpr hab.le) j) (pow_nonneg (by positivity) k)))⟩
  let out : IndexedPreparedPatch d v c N P Λ e E retain X F B labels rep fixed :=
    ⟨prep,old.count.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hExp hΛ) (zero_le_one.trans X.S_one)),
      fun i hi p hp => (old.path i hi p hp).mono
        (mul_le_mul_of_nonneg_right hExp (zero_le_one.trans X.L_one)),
      fun i _ => by
        obtain ⟨hm,he⟩ := physical_fixed_area (fixed i) c d V.physical_borel
        exact ⟨hm,congrArg ENNReal.toReal he⟩⟩
  exact ⟨out,rfl,rfl,rfl,rfl⟩

end

end PaperI.CommonNullAssignment
