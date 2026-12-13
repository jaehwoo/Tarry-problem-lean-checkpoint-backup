import PaperILean.Nov18CollarTags
import PaperILean.Nov18OriginalCollarGeometry
import PaperILean.Nov18CollarRoster
import PaperILean.Nov18CollarReciprocal

noncomputable section
namespace PaperI.CollarVolume

open Filter Set CollarNet CollarScalar CollarH3 WideRibbon CommonNullAssignment
open StrongAtlas StrongAtlasActualConstantColumn Preparation PaperII.EndpointRangesWhole
open scoped Topology ContDiff

variable {ι : Type} [DecidableEq ι] {k m : ℕ} {F : CoefficientSpace k} {anchor : Fin 6→ℝ}
variable {P L δ : ℝ} {e es rate ss sd u pp sp : ℕ}
variable (X : OriginalCollarPhase (ι:=ι) m F anchor P L δ e es rate ss sd u pp sp)

def OriginalCollarPhase.relativeFrameAt (q : CollarPlane) := fixedEndpointFrame anchor X.c X.d (X.eval q)
def OriginalCollarPhase.normalizedCoefficients (q : CollarPlane) :=
  originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) (X.relativeFrameAt q)
def OriginalCollarPhase.normalizedGraph (q : CollarPlane) :=
  originalGaussGraphPullback (X.relativeFrameAt q) (originalGaussGraphPullback anchor (tangentGraph X.c))

theorem OriginalCollarPhase.coefficients_at (q : CollarPlane) :
    X.normalizedCoefficients q = originalUpperCoefficientPullback F (endpointFrame X.c X.d (X.eval q)) := by
  rw [normalizedCoefficients,relativeFrameAt,endpoint_fixed_relative,originalUpperCoefficientPullback_relative]

theorem OriginalCollarPhase.graph_at (q : CollarPlane) :
    X.normalizedGraph q = originalGaussGraphPullback (endpointFrame X.c X.d (X.eval q)) (tangentGraph X.c) := by
  rw [normalizedGraph,relativeFrameAt,endpoint_fixed_relative,chosen_fixed_graph_pullback_relative]

theorem OriginalCollarPhase.prep_nonneg_at (q : CollarPlane)
    (hq : q∈X.Q.certificate.certificate.prepared.goodParam) : 0≤X.Q.C := by
  have h := (X.Q.certificate.germ.base.bounds q (X.Q.certificate.same_good ▸ hq)).2.2 0 0 (by omega)
  change abs _ ≤ X.Q.C*(2:ℝ)/((X.Q.b-X.Q.a)^0*(2*X.Q.w)^0) at h
  simp only [pow_zero,mul_one,div_one] at h
  linarith only [le_trans (abs_nonneg _) h]

private theorem raise_raw {k : ℕ} {S : Seed} {L A B : ℝ} (h : RawPrepared k S L A) (hab : A≤B) :
    RawPrepared k S L B :=
  ⟨h.aFirst.trans hab,fun j hj hj' => (h.aHigh j hj hj').trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _)),
    fun j hj => (h.bHigh j hj).trans hab,h.dZero.trans hab,fun j hj => (h.dHigh j hj).trans hab,
    fun j hj => (h.vHigh j hj).trans hab⟩

private theorem scalar_cost {k es u : ℕ} :
    ∃ w : ℕ, ∀ {P cost factor U : ℝ}, 2≤P → 0≤cost → cost≤P^es →
      0≤factor → factor≤P^(u+u*(2*k+1)+u*(2*k+1)) → 0≤U → U≤P^u →
      cost*(factor*((4+nullOriginalNormalBudget k)*U))≤P^w := by
  obtain ⟨b,hb⟩ := uniform_constant_le_power (4+nullOriginalNormalBudget k)
  let z := u+u*(2*k+1)+u*(2*k+1)
  refine ⟨es+(z+(b+u)),?_⟩
  intro P cost factor U hP hc hce hf hfe hU hUe
  have hB : 0≤4+nullOriginalNormalBudget k := by linarith [nullOriginalNormalBudget_pos k]
  exact (mul_le_mul hce (mul_le_mul hfe (mul_le_mul (hb P hP) hUe hU (by positivity))
    (mul_nonneg hB hU) (by positivity)) (mul_nonneg hf (mul_nonneg hB hU)) (by positivity)).trans_eq
    (by rw [pow_add P es,pow_add P z,pow_add P b])

theorem selected_original_point {k D : ℕ} (hk : 9≤k) (hD : 6≤D) (es u sp : ℕ) :
    ∃ me b w : ℕ, ∀ {ι : Type} [DecidableEq ι] {m e rate ss sd pp : ℕ}
      {F : CoefficientSpace k} {anchor : Fin 6 → ℝ} {P L δ : ℝ},
      2≤P → δ≤(P^(es+me))⁻¹ →
      ∀ (X : OriginalCollarPhase (ι:=ι) m F anchor P L δ e es rate ss sd u pp sp)
      (q : CollarPlane), q∈X.Q.certificate.certificate.prepared.goodParam →
      PhysicalEndpoint m (X.normalizedCoefficients q) (X.normalizedGraph q) P pp sp →
      ∃ z∈validTags k (P^(es+1)) (P^me)⁻¹ L,
        let a := rounded (P^me)⁻¹ L z
        let T := seedFromCoeffs k a
        (∀ i, |a i|≤P^(es+2)) ∧ (P^b)⁻¹≤|seedQuadratic D hD T (X.normalizedGraph q)| ∧
          ScalarTaylorBounds (X.normalizedCoefficients q) (X.normalizedGraph q) T L (P^w) := by
  obtain ⟨n,b,hselect⟩ := select_conditioned_collar_tag (k:=k) hD (by omega) sp
  let me := max 3 n+1
  obtain ⟨bGrid,w0,hW⟩ := collar_net_prefactors k (es+1) me
  obtain ⟨w,hw⟩ := scalar_cost (k:=k) (es:=w0) (u:=u)
  refine ⟨me,b,w,?_⟩
  intro ι _ m e rate ss sd pp F anchor P L δ hP hδ X q hq hPt
  let S := centeredSeedAt X.Q.γ X.d X.v q
  let c := (P^me)⁻¹
  let M := P^(es+1)
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hL : 1≤L := X.length_eq ▸ X.Q.scale.L_one
  have hc : 0<c := inv_pos.mpr (pow_pos hP0 _)
  have hM : 1≤M := one_le_pow₀ hP1
  have hc1 : c≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hScale := collar_mesh_scale hP n es hδ
  have hsmall : P^es*δ≤1/4 := by linarith only [hScale.trans (min_le_left _ _),hc]
  have hδ1 : δ≤1 := hδ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hP1))
  have hGerm := X.Q.centered q hq
  obtain ⟨hS0,hFit,hRaw⟩ := centeredSeedAt_raw (k:=k) hP X.Q.scale.L_one hδ1 le_rfl hGerm
  obtain ⟨_,hJ0,hJhi,hRec⟩ := same_good_reciprocal X.Q hq hP hsmall X.seed_smooth X.slope_smooth X.rate_smooth
  have hν : |deriv S.b 0|≤1 := hGerm.linear.2.1
  have hqR := X.Q.certificate.germ.base.contained (X.Q.certificate.same_good ▸ hq)
  have hSm := original_seed_smooth X.seed_smooth X.slope_smooth X.rate_smooth q hqR.1 (2*k+1)
  have hRaise : P^es≤M := pow_le_pow_right₀ hP1 (by omega)
  have hRec' : boundedWidth (2*k) (fun x => (S.jac x)⁻¹) X.Q.scale.L M :=
    fun i hi j => (hRec i (by omega) j).trans hRaise
  have hB : |wideGraphB (X.normalizedGraph q)|≤P^sp :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hPt.slopeUpper
  have hR : |wideGraphR (X.normalizedGraph q)/2|≤P^sp := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hPt.slopeUpper,abs_nonneg (wideGraphB (X.normalizedGraph q)),pow_nonneg hP0.le sp]
  obtain ⟨_,z,hz,hr,hT0,hLo,hHi,hQuad,_,hN⟩ :=
    hselect hP X.Q.scale.L_one hM hc hν hScale S (X.normalizedGraph q)
      hS0 hSm (raise_raw hRaw hRaise) hFit hJ0 hJhi hRec' hR hB hPt.slopeLower
  let T := seedFromCoeffs k (rounded c X.Q.scale.L z)
  let Cnet := collarWidthConstant (2*k-1) ((2:ℝ)^(2*k)*M)
  have hNet (f : CollarPlane → ℝ) (A : ℝ) (hA : 0≤A) (hf : ContDiffAt ℝ (2*k:ℕ) f 0) :
      (boundedWidth (2*k) (f ∘ S.map) X.Q.scale.L A →
        retainedBoundedWidth k (f ∘ T.map) X.Q.scale.L (P^w0*A)) ∧
      (criticalWidth (2*k) (f ∘ S.map) X.Q.scale.L A →
        retainedCriticalWidth k (f ∘ T.map) X.Q.scale.L (P^w0*A)) := by
    have hAmp := mul_le_mul_of_nonneg_right (hW P hP).2 hA
    obtain ⟨hb,hc'⟩ := hN f A hA hf
    exact ⟨fun h i hi j hj => (hb h i hi j hj).trans hAmp,
      fun h i hi hi' j hj => (hc' h i hi hi' j hj).trans hAmp⟩
  let g := endpointFrame X.c X.d (X.eval q)
  have hCQ := X.prep_nonneg_at q hq
  have hRows := assigned_collar_scalar_rows X.Q hq (by omega) hCQ X.U_nonneg (by positivity : 0≤P^w0)
    g rfl rfl rfl rfl X.openE X.smooth X.seed_smooth X.slope_smooth X.rate_smooth T
    (seedFromCoeffs_smooth ..) hT0 hNet
  have hl : 0<X.Q.b-X.Q.a := X.Q.certificate.longitudinal_eq ▸ X.Q.certificate.certificate.prepared.pos_long
  have hWidth : 0<2*X.Q.w := X.Q.certificate.transverse_eq ▸ X.Q.certificate.certificate.prepared.pos_short
  have hLong : X.Q.scale.L≤P^u*(X.Q.b-X.Q.a) := by rw [X.length_eq]; exact X.genuine_length
  have hLoss := parameterLoss_le_power (N:=2*k+1) hP hl hWidth hLong X.width_lower
  let A := X.Q.C*parameterLoss (2*k+1) X.Q.scale.L (X.Q.b-X.Q.a) (2*X.Q.w)
  have hA : 0≤A := by dsimp [A,parameterLoss]; positivity
  have hAp : A≤P^(u+u*(2*k+1)+u*(2*k+1)) := by
    calc
      _ ≤ P^u*P^(u*(2*k+1)+u*(2*k+1)) := mul_le_mul X.prep_bound hLoss
          (by unfold parameterLoss; positivity) (by positivity)
      _ = _ := by rw [← pow_add,Nat.add_assoc]
  have hCo := hw hP (by positivity : 0≤P^w0) le_rfl hA hAp X.U_nonneg X.U_bound
  suffices answer : ∃ z∈validTags k M c X.Q.scale.L,
      let a := rounded c X.Q.scale.L z
      let T := seedFromCoeffs k a
      (∀ i, |a i|≤P^(es+2)) ∧ (P^b)⁻¹≤|seedQuadratic D hD T (X.normalizedGraph q)| ∧
        ScalarTaylorBounds (X.normalizedCoefficients q) (X.normalizedGraph q) T X.Q.scale.L (P^w) by
    simpa only [X.length_eq] using answer
  refine ⟨z,validTags_mem.mpr ⟨hz,hLo,hHi⟩,?_,hQuad,?_⟩
  · intro i
    calc
      _ ≤ P^es+c := matched_coeff_bound X.Q.scale.L_one (by positivity) hc.le hRaw z hr i
      _ ≤ M+M := add_le_add hRaise (hc1.trans hM)
      _ ≤ M*P := by nlinarith only [mul_le_mul_of_nonneg_left hP (zero_le_one.trans hM)]
      _ = _ := (pow_succ P (es+1)).symm
  · rw [X.coefficients_at,X.graph_at]
    intro j hj i l hi hil
    exact (hRows j hj i l hi hil).trans (mul_le_mul_of_nonneg_right hCo (by
      have hl0 : 0<X.Q.scale.L := zero_lt_one.trans_le X.Q.scale.L_one
      split
      · unfold parentWidth parentNativeWidth
        split <;> positivity
      · unfold scalarWidth boundedNativeWidth
        positivity))

end PaperI.CollarVolume
