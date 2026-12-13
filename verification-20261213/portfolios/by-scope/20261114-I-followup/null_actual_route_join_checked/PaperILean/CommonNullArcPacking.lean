import PaperILean.CommonNullRouteLengths

/-! Packing the lower-dimensional graph arc uses its true intrinsic
length, including when its original area and width are zero. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory Filter
open scoped Topology
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps

noncomputable section

theorem actual_graph_arc_intrinsic_length {a b T : ℝ} {Γ : ℝ → ℝ} {E A : Set Plane} {d : Plane → ℝ}
    (hab : a<b) (hΓ : AnalyticOnNhd ℝ Γ (Ioo a b)) (hSign : OneDerivativeSign Γ (Ioo a b))
    (hBound : ∀ z∈Ioo a b,|Γ z|≤T)
    (hA : graphArc a b Γ⊆A) (hAE : closure A⊆E) (hD : ContinuousOn d E) :
    ∃ K : ActualBandArc (graphArc a b Γ) E d,
      coframeLength d K.path K.duration = b-a + flux (transverseResidual Γ d) a b := by
  -- Rebuild the accepted arc using the same closed extension so its
  -- parameter can be used in the flux identity.
  obtain ⟨F⟩ := analyticClosedSide hab hΓ hSign hBound
  have hEq : graphArc a b Γ = graphArc a b F.extend := by
    ext p
    constructor <;> rintro ⟨hz,hy⟩
    · exact ⟨hz,hy.trans (F.agrees hz).symm⟩
    · exact ⟨hz,hy.trans (F.agrees hz)⟩
  let γ := corridorSide a F.extend
  have hInt : 0<b-a := sub_pos.mpr hab
  have hShape : graphArc a b Γ = γ '' Ioo 0 (b-a) := hEq.trans graphArc_eq_image
  have hfun : MapsTo (fun z : ℝ => a+z) (Icc 0 (b-a)) (Icc a b) := by
    intro z hz
    change a≤a+z ∧ a+z≤b
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hΓc : ContinuousOn γ (Icc 0 (b-a)) :=
    (F.continuous.comp (continuous_const.add continuous_id).continuousOn hfun).prodMk
        (continuous_const.add continuous_id).continuousOn
  have hMap : MapsTo γ (Ioo 0 (b-a)) A := fun z hz => hA (hShape.symm ▸ mem_image_of_mem _ hz)
  have hOuter : MapsTo γ (Icc 0 (b-a)) E := by
    have h := hMap.closure_of_continuousOn (by rwa [closure_Ioo hInt.ne])
    rw [closure_Ioo hInt.ne] at h
    exact h.mono_right hAE
  have hF (z : ℝ) (hz : z∈Ioo a b) : HasDerivAt F.extend (deriv F.extend z) z :=
    (F.derivative z hz).deriv.symm ▸ F.derivative z hz
  have hIF := intervalIntegrable_deriv_of_one_sign hab.le F.continuous hF F.sign
  have hAC := acPath_corridorSide hab.le F.continuous hF hIF
  have hα : IntervalIntegrable (transverseResidual Γ d) volume a b :=
    actual_arc_residual_integrable hab hΓ hSign hBound hD ((closure_mono hA).trans hAE)
  let g := fun z => |transverseResidual Γ d z|+1
  have hStyle : coframeSpeed d γ =ᵐ[volume.restrict (uIoc 0 (b-a))] fun t => g (a+t) := by
    change ∀ᵐ t ∂volume.restrict (uIoc 0 (b-a)), coframeSpeed d γ t=g (a+t)
    rw [uIoc_of_le hInt.le,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
    apply Eventually.of_forall
    intro t ht
    have hz : a+t∈Ioo a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hZ : HasDerivAt (fun t : ℝ => a+t) 1 t := (hasDerivAt_id t).const_add a
    have hDer : HasDerivAt γ (deriv F.extend (a+t),1) t := by
      have hh := ((hF (a+t) hz).scomp t hZ).prodMk hZ
      simpa only [one_smul,Function.comp_def] using hh
    simp only [coframeSpeed,hDer.deriv,mul_one,abs_one,γ,corridorSide,g,transverseResidual]
    rw [(F.derivative _ hz).deriv,F.agrees hz]
  have hIg : IntervalIntegrable g volume a b := hα.abs.add (continuous_const.intervalIntegrable _ _)
  have hIg' : IntervalIntegrable (fun t => g (a+t)) volume 0 (b-a) := by
    convert hIg.comp_add_left a using 1 <;> try ring
  have hI : IntervalIntegrable (coframeSpeed d γ) volume 0 (b-a) := by
    rw [intervalIntegrable_iff] at hIg' ⊢
    exact hIg'.congr hStyle.symm
  refine ⟨⟨γ,b-a,hInt,hShape,hOuter,hAC,hI⟩,?_⟩
  change coframeLength d γ (b-a) = _
  rw [coframeLength, intervalIntegral.integral_congr_ae_restrict hStyle]
  have hShift : (∫ x in (0:ℝ)..b-a,g (a+x))=∫ x in a..b,g x := by
    simpa only [zero_add,sub_add_cancel,add_comm a] using intervalIntegral.integral_comp_add_right g a (a:=0) (b:=b-a)
  rw [hShift]
  unfold g
  rw [intervalIntegral.integral_add hα.abs (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,mul_one,flux]
  ring

theorem actual_signed_arc_original_count {ι : Type} [DecidableEq ι]
    {a b T P Λ m : ℝ} {Γ : ℝ → ℝ} {E A : Set Plane} {d : Plane → ℝ}
    {labels piece : Finset ι} {rep : ι → Plane} {orig : ι → AffineMatrix}
    {rPow aPow fPow packPow : ℕ} (hP : 2≤P)
    (model : BandModelNeighborhoods labels rep orig E d P rPow aPow fPow)
    (packing : OriginalPacking labels orig Λ packPow)
    (hLong : 1≤b-a) (hΓ : AnalyticOnNhd ℝ Γ (Ioo a b))
    (hSign : OneDerivativeSign Γ (Ioo a b)) (hBound : ∀ z∈Ioo a b,|Γ z|≤T)
    (hA : graphArc a b Γ⊆A) (hAE : closure A⊆E) (hD : ContinuousOn d E)
    (hp : piece⊆labels) (hRep : ∀ i∈piece,rep i∈graphArc a b Γ)
    (hFlux : b-a≤flux (transverseResidual Γ d) a b) :
    let ell := flux (transverseResidual Γ d) a b
    let X := roundedNullScale (max m ell) m (le_max_left _ _)
    (piece.card : ℝ)≤P^(fPow*packPow+rPow+2)*Λ*X.S := by
  dsimp only
  let ell := flux (transverseResidual Γ d) a b
  let X := roundedNullScale (max m ell) m (le_max_left _ _)
  let k := fPow*packPow+rPow
  have hP₀ : 0≤P := by linarith
  have hEll : 1≤ell := hLong.trans hFlux
  have hS : ell≤X.S := calc
    _ ≤ X.L := (le_max_right _ _).trans (le_roundedDyadicScale _)
    _ ≤ X.S := le_mul_of_one_le_right (by linarith [X.L_one]) X.W_one
  obtain ⟨K,hK⟩ := actual_graph_arc_intrinsic_length (by linarith) hΓ hSign hBound hA hAE hD
  have hCount := bandModel_arc_count hP model packing K hp hRep
  rw [hK] at hCount
  have h₄ : (4:ℝ)≤P^2 := by nlinarith
  calc
    _ ≤ P^k*Λ*(1+(b-a+ell)) := hCount
    _ ≤ P^k*Λ*(4*X.S) := mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (pow_nonneg hP₀ _) packing.nonnegative)
    _ ≤ P^k*Λ*(P^2*X.S) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans X.S_one))
      (mul_nonneg (pow_nonneg hP₀ _) packing.nonnegative)
    _ = _ := by
      change P^k*Λ*(P^2*X.S) = P^(k+2)*Λ*X.S
      rw [pow_add]
      ring

end

end PaperI.CommonNullAssignment
