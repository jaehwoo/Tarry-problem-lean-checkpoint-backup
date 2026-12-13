import PaperILean.CommonNullFinalTypes

/-! The fixed-frame endpoint ranges in the parabolic certificate give the
candidate-area factor and the separate shear width on the exact good set. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperII.EndpointRangesWhole

noncomputable section

def parabolicEndpointCandidate (P : ℝ) (e : ℕ) (L : ℝ) : Set Plane :=
  Icc (-(P^e*L^2)) (P^e*L^2) ×ˢ Icc (-(P^e*L)) (P^e*L)

theorem original_parabolic_endpoint_factor {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {N e es ratePow fs fd : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop}
    {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (R : OriginalParabolicBandResult F P Λ δ U B N e es ratePow fs fd E c d v retain labels rep fixed route tag)
    (hP : 2≤P) :
    let L := R.scale.L
    let exactGood := R.certificate.certificate.prepared.goodPhysical
    (∀ i∈labels, fixedEndpointProjection (fixed i) c d '' R.patch.region ⊆ parabolicEndpointCandidate P e L) ∧
    volume.real (parabolicEndpointCandidate P e L)/volume.real exactGood ≤ P^(3*e+2)*L^2 ∧
    volume.real (Icc (-(P^e*L)) (P^e*L)) ≤ P^(e+1)*L := by
  intro L G
  have hP₀ : 0<P := by linarith
  have he : 0<P^e := pow_pos hP₀ _
  have hL : 1≤L := R.scale.L_one
  have hL₀ : 0<L := by linarith
  have hGood := R.certificate.certificate.prepared.area
  have hS : L≤R.scale.S := le_mul_of_one_le_right hL₀.le R.scale.W_one
  have hLG : (P^e)⁻¹*L≤volume.real G :=
    (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr he.le)).trans hGood
  have hG : 0<volume.real G := (mul_pos (inv_pos.mpr he) hL₀).trans_le hLG
  have hN : 0≤P^e*L^2 := by positivity
  have hB : 0≤P^e*L := by positivity
  have hVol : volume.real (parabolicEndpointCandidate P e L)=4*(P^e)^2*L^3 := by
    simp only [parabolicEndpointCandidate,measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,
      Real.volume_Icc,sub_neg_eq_add,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (add_nonneg hN hN),ENNReal.toReal_ofReal (add_nonneg hB hB)]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i hi x hx
    rcases hx with ⟨q,hq,rfl⟩
    obtain ⟨h₁,_,h₃⟩ := R.certificate.fixed_ranges i hi q hq
    exact ⟨abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans h₃),abs_le.mp h₁⟩
  · rw [hVol]
    have hPow : (4:ℝ)*P^(3*e)≤P^(3*e+2) := by
      rw [pow_add,mul_comm 4]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    calc
      _ ≤ (4*(P^e)^2*L^3)/((P^e)⁻¹*L) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLG
      _ = 4*P^(3*e)*L^2 := by
        rw [Nat.mul_comm 3 e,pow_mul]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
  · rw [measureReal_def,Real.volume_Icc,sub_neg_eq_add,ENNReal.toReal_ofReal (add_nonneg hB hB),
      pow_succ,show P^e*L+P^e*L=P^e*2*L by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP he.le) hL₀.le

/-- Every original label reaches the same literal patch, with the common
exponent and with the full retained conditions on the whole path. -/
theorem original_common_patch_paths {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {N maxPow ratePow compPow : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop}
    {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (R : OriginalNullBandResult F P Λ δ U B N maxPow ratePow compPow E c d v retain labels rep fixed route tag)
    (hP : 1≤P) (hRetain : ∀ q∈E,retain q) :
    ∃ patch : NullPatch d v, patch.route=route ∧ patch.region⊆E ∧
      ∀ i∈labels,∀ q∈patch.region,
        IntrinsicReach {q∈E | retain q} d (rep i) q (P^maxPow*R.scale.L) := by
  rcases R.certificate with ⟨e,he,s,hs,D,hD,Q,hQ⟩ | ⟨e,he,es,hes,s,hs,D,hD,Q,hQ⟩
  · have hReach (i : ι) (hi : i∈labels) (q : Plane) (hq : q∈Q.certificate.prepared.patch.region) :
        IntrinsicReach {x∈E | retain x} d (rep i) q (P^maxPow*R.scale.L) := by
      have hIn : q∈ribbon (corridorMid Q.l Q.r) Q.a Q.b (Q.cR*Q.w) := by
        rwa [Q.certificate.actual_patch] at hq
      have hSub : graphCorridor Q.a Q.b Q.l Q.r ⊆ {x∈E | retain x} :=
        fun x hx => ⟨Q.path_inside hx,Q.path_admissible x hx⟩
      have hStep := reach_mono_set hSub (Q.certificate.original.path i hi q hIn)
      have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP he) (zero_le_one.trans Q.scale.L_one)
      rw [← hQ]
      exact hStep.mono hPow
    rcases Q.actual_route with hR | ⟨hR,_,hv⟩
    · refine ⟨Q.certificate.prepared.patch,?_,Q.certificate.prepared.inside,hReach⟩
      rw [Q.certificate.actual_patch]
      exact hR.symm
    · refine ⟨Q.certificate.prepared.patch.asVertical,hv,?_,?_⟩
      · rw [NullPatch.asVertical_region]
        exact Q.certificate.prepared.inside
      · intro i hi q hq
        rw [NullPatch.asVertical_region] at hq
        exact hReach i hi q hq
  · have hSub : E ⊆ {x∈E | retain x} := fun x hx => ⟨hx,hRetain x hx⟩
    have hRoute : Q.patch.route=route := by
      rcases Q.actual_route with ⟨z,hr,_,hp⟩ | ⟨hr,hp⟩
      · rw [hp]
        exact hr.symm
      · rw [hp]
        exact hr.symm
    refine ⟨Q.patch,hRoute,?_,?_⟩
    · rw [← Q.certificate.patch_eq]
      exact Q.certificate.certificate.prepared.inside
    · intro i hi q hq
      have hIn : q∈Q.certificate.certificate.prepared.patch.region := by rwa [Q.certificate.patch_eq]
      have hStep := reach_mono_set hSub (Q.certificate.certificate.path i hi q hIn)
      have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP he) (zero_le_one.trans Q.scale.L_one)
      rw [← hQ]
      exact hStep.mono hPow

end

end PaperI.CommonNullAssignment
