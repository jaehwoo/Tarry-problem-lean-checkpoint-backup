import PaperILean.CommonNullGermPreparationBounds

/-! The centered germ exponent is chosen before the phase, seed,
frame, and labels. The actual analytic conversion remains unchanged. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.Preparation PaperI.ParabolicCollar

noncomputable section

theorem uniformly_prepared_actual_centered_germ (C : ℝ)
    (ratePow mPow sizePow K N : ℕ) :
    ∃ e : ℕ, ∀ {κ : Type} [Fintype κ]
      {γ : ℝ → Plane} {d v : Plane → ℝ} {F : κ → Plane → ℝ} {B : κ → ℝ}
      {a b w P L δ M m s₀ : ℝ} {E : Set Plane} {frame : Plane → Fin 6 → ℝ}
      {framePow n : ℕ} {det : Coordinates → ℝ} {A ν : ℝ → ℝ},
      1≤C → 2≤P → 1≤L → 1≤m → m≤P^mPow → 0≤δ → δ≤1 →
      4*m<M → P^ratePow*δ*(2*m)≤Real.log 2 → P^ratePow*δ*m^3≤1/16 →
      0<w → w≤m → w≤L → b-a≤L → 0<b-a → L≤P^sizePow*(b-a) → (P^K)⁻¹≤2*w →
      s₀∈Ioo a b →
      (∀ s∈Ioo a b,CertifiedBox P δ M ratePow framePow E d v frame (γ s)) →
      (∀ r∈Ioo a b,HasDerivAt (fun s => (γ s).1) (A r) r ∧
        HasDerivAt (fun s => (γ s).2) (ν r) r ∧ A r-d (γ r)*ν r=1 ∧ |ν r|≤1) →
      ContDiffOn ℝ ∞ γ (Ioo a b) → ContDiffOn ℝ ∞ (d ∘ γ) (Ioo a b) →
      ContDiffOn ℝ ∞ (v ∘ γ) (Ioo a b) →
      (V : JointGermPreparation N γ d v a b w C n det F (preparedSeedAmplitudes B (P^ratePow) L)
        (d (γ s₀)) ((γ s₀).1-d (γ s₀)*(γ s₀).2) (γ s₀).2) →
      ∀ q∈V.good,
        CenteredGermBounds (fun s => (γ s).1) (fun s => (γ s).2) (d ∘ γ) (v ∘ γ)
          (fun x : Plane => (det ![x.1,x.2])⁻¹) q.1 q.2 (d (parabolicEval γ d v q)) P L δ e N := by
  -- The graph-format bound C is fixed before P and can be absorbed in a power.
  obtain ⟨cPow,hConst⟩ := uniform_constant_le_power (max C 9)
  let jPow := 2*ratePow+3*mPow+3
  let rPow := max (ratePow+3) mPow
  let cPow' := max jPow (2*cPow+ratePow)
  obtain ⟨e,hConvert⟩ := polynomial_conversion_of_prepared_germ N rPow sizePow K cPow'
  refine ⟨e,?_⟩
  intro κ _ γ d v F B a b w P L δ M m s₀ E frame framePow n det A ν hC hP hL hm hmP hδ hδ₁ hM hS hS₃ hw hwm hwL hLen hLen₀ hLen' hw' hs₀ box hSeed hγ hd hv V q hq
  obtain ⟨hs,ht⟩ := V.contained hq
  let U := P^ratePow
  let ref := d (γ s₀)
  have hP₁ : 1≤P := by linarith
  have hP₀ : 0<P := by linarith
  have hU : 1≤U := one_le_pow₀ hP₁
  have hU₀ : 0≤U := by linarith
  have htP : |q.2|≤m := (abs_le.mpr ⟨ht.1.le,ht.2.le⟩).trans hwm
  have htL : |q.2|≤L := (abs_le.mpr ⟨ht.1.le,ht.2.le⟩).trans hwL
  have htR : |q.2|≤P^rPow := (htP.trans hmP).trans (pow_le_pow_right₀ hP₁ (le_max_right _ _))
  have hRates (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ d (γ s) ∧
      fderiv ℝ d (γ s) (d (γ s),1)=v (γ s) ∧ |fderiv ℝ d (γ s) (1,0)|≤U ∧ |v (γ s)|≤U := by
    obtain ⟨hd₁,_,hZ,hY,_,_,hV⟩ := (box s hs).small_rates (γ s) (box s hs).mem_carrier
    exact ⟨hd₁.differentiableAt (by simp),hZ,hY.trans (mul_le_of_le_one_right hU₀ hδ₁),hV⟩
  have hTail := (buffered_parabolic_slope_defect (box q.1 hs) hP hm hδ hS hS₃ hM htP).2
  have hTail₁ : |d (γ q.1)+v (γ q.1)*q.2-d (parabolicEval γ d v q)|≤1 := by
    let h := U*δ
    have h₁ : h*|q.2|^2≤1/16 := (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg _) htP 2).trans (pow_le_pow_right₀ hm (by omega))) (by positivity)).trans hS₃
    have h₃ : h*|q.2|^3≤1/16 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) htP 3) (by positivity)).trans hS₃
    have h₂ : h≤1 := by
      have hm₃ := mul_le_mul_of_nonneg_left (one_le_pow₀ hm (n:=3)) (show 0≤h by positivity)
      have hS₃' : h*m^3≤1/16 := hS₃
      linarith only [hm₃,hS₃']
    have h₄ : h^2*|q.2|^3≤1/16 := by
      have h' := mul_le_mul_of_nonneg_right h₂ (show 0≤h*|q.2|^3 by positivity)
      rw [one_mul,← mul_assoc,← pow_two] at h'
      exact h'.trans h₃
    change |d (γ q.1)+v (γ q.1)*q.2-d (parabolicEval γ d v q)|≤h*|q.2|^2+h^2*|q.2|^3 at hTail
    exact hTail.trans (by linarith only [h₁,h₄])
  have hDref : |d (parabolicEval γ d v q)-ref|≤P^rPow*L := by
    have h₀ : 0≤L := by linarith
    have h₀' : (0:ℝ)≤U*L^2 := by positivity
    obtain ⟨_,hSlope,_⟩ := anchored_collar_ranges hU hL hLen htL hs₀ hs hSeed hRates
      (p:=γ s₀) (by simpa only [sub_self,abs_zero] using h₀)
      (by simpa only [sub_self,abs_zero] using mul_nonneg hU₀ h₀)
      (by simpa only [sub_self,abs_zero,mul_zero,sub_zero] using h₀') hTail₁
    have hPow : 5*U≤P^rPow := by
      have h₈ : (5:ℝ)≤P^3 := (show (5:ℝ)≤2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP 3)
      calc
        _ ≤ P^3*U := mul_le_mul_of_nonneg_right h₈ hU₀
        _ = P^(ratePow+3) := by dsimp [U]; rw [pow_add]; ring
        _ ≤ _ := pow_le_pow_right₀ hP₁ (le_max_left _ _)
    exact hSlope.trans (mul_le_mul_of_nonneg_right hPow h₀)
  obtain ⟨ha,hb,hUnit,hν⟩ := hSeed q.1 hs
  obtain ⟨hLin,hB',hD'⟩ := actual_centered_collar_first_jet (box q.1 hs) hP hm hmP hδ hδ₁ hM hS hS₃ htP
    ha hb hUnit hν
  have hExp : P^jPow≤P^cPow' := pow_le_pow_right₀ hP₁ (le_max_left _ _)
  have hUniform : C*9*U≤P^cPow' := by
    have hC : C≤P^cPow := (le_max_left _ _).trans (hConst P hP)
    have h9 : (9:ℝ)≤P^cPow := (le_max_right _ _).trans (hConst P hP)
    calc
      _ ≤ (P^cPow)^2*U := mul_le_mul_of_nonneg_right (by rw [pow_two]; exact mul_le_mul hC h9 (by norm_num) (by positivity)) hU₀
      _ = P^(2*cPow+ratePow) := by dsimp [U]; rw [pow_add,pow_mul]; ring
      _ ≤ _ := pow_le_pow_right₀ hP₁ (le_max_right _ _)
  have hC0 : 0≤C := by linarith
  have hCoe : C*3≤P^cPow' ∧ C*(5*U)≤P^cPow' ∧ C*U≤P^cPow' ∧ C*2≤P^cPow' := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals apply le_trans _ hUniform
    all_goals nlinarith only [hU,hC0,mul_nonneg hC0 (sub_nonneg.mpr hU)]
  refine hConvert (ref:=ref) (y₀:=(γ s₀).1-ref*(γ s₀).2) (z₀:=(γ s₀).2)
    hP hL hLen₀ hLen' hw hw' hδ hδ₁ htR hDref
    ((contDiff_fst.contDiffOn.comp hγ (fun _ _ => mem_univ _)).contDiffAt (isOpen_Ioo.mem_nhds hs))
    ((contDiff_snd.contDiffOn.comp hγ (fun _ _ => mem_univ _)).contDiffAt (isOpen_Ioo.mem_nhds hs))
    (hd.contDiffAt (isOpen_Ioo.mem_nhds hs)) (hv.contDiffAt (isOpen_Ioo.mem_nhds hs)) ?_ ?_
    (hLin.trans (mul_le_mul_of_nonneg_right hExp hδ)) hB' (hD'.trans (mul_le_mul_of_nonneg_right hExp hδ))
  · intro j hj
    have h := (V.bounds q hq).2.1 j hj
    refine ⟨h.1.trans ?_,h.2.1.trans ?_,h.2.2.1.trans ?_,h.2.2.2.trans ?_⟩ <;>
      apply div_le_div_of_nonneg_right _ (pow_nonneg hLen₀.le _)
    · change C*(9*U*L^2)≤P^cPow'*L^2
      rw [← mul_assoc C (9*U),← mul_assoc C 9]
      exact mul_le_mul_of_nonneg_right hUniform (sq_nonneg _)
    · change C*(3*L)≤P^cPow'*L
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCoe.1 (by linarith)
    · change C*(5*U*L)≤P^cPow'*L
      rw [← mul_assoc C (5*U)]
      exact mul_le_mul_of_nonneg_right hCoe.2.1 (by linarith)
    · exact hCoe.2.2.1
  · intro j k hjk
    exact ((V.bounds q hq).2.2 j k hjk).trans
      (div_le_div_of_nonneg_right hCoe.2.2.2 (by positivity))

end

end PaperI.CommonNullAssignment
