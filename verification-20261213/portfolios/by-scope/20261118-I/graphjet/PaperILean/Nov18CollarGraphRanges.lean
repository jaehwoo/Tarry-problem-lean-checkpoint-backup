import PaperILean.Nov18CollarGraphTransport
import PaperILean.Nov18CollarMap
import PaperILean.Nov17GaussVolumeOutput

noncomputable section
namespace PaperI.CollarGraph
open MvPolynomial Matrix StrongAtlas CollarNet CollarVolume NullSlice Filter
open BinaryExternalJetTransport
open StrongAtlasActualConstantColumn (spatialTaylorCoeff)
open scoped ContDiff Matrix Topology

private theorem seedFamilyJet {k n : ℕ} {H : ℝ} (hH : 0≤H) (c : ℕ → ℝ) (hc : ∀ i, |c i|≤H) :
    JetLE n (taylor k c) 0 H := by
  intro i _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,taylor_raw]
  split
  · exact hc i
  · rwa [abs_zero]

private theorem seedFamilyBounds {k : ℕ} {u : SeedIndex k → ℝ} {H : ℝ}
    (hu : ∀ j, |u j|≤H) (hH : 0≤H) (n : ℕ) :
    let S := seedFromCoeffs k u
    JetLE n S.a 0 H ∧ JetLE n S.b 0 H ∧ JetLE n S.d 0 H ∧ JetLE n S.v 0 H := by
  have hp (idx : Fin k → SeedIndex k) (i : ℕ) : |positiveFamily k u idx i|≤H := by
    unfold positiveFamily
    split
    · exact hu _
    · simpa using hH
  have hq (idx : Fin (k+1) → SeedIndex k) (i : ℕ) : |fullFamily k u idx i|≤H := by
    unfold fullFamily
    split
    · exact hu _
    · simpa using hH
  exact ⟨seedFamilyJet hH _ (hp _),seedFamilyJet hH _ (hp _),
    seedFamilyJet hH _ (hq _),seedFamilyJet hH _ (hq _)⟩

private theorem planeIn_norm : ‖planeIn‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 1)

private theorem planeOut_norm : ‖planeOut‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  fin_cases i
  · exact norm_fst_le v
  · exact norm_snd_le v

private theorem roundedPlaneJet (k n : ℕ) (u : SeedIndex k → ℝ) (H : ℝ)
    (hH : 1≤H) (hu : ∀ j, |u j|≤H) :
    JetLE n (seedFromCoeffs k u).map 0 ((2+2^(n:ℕ)+(2^n)^2)*H) := by
  let S := seedFromCoeffs k u
  let s := ContinuousLinearMap.fst ℝ ℝ ℝ
  let t := ContinuousLinearMap.snd ℝ ℝ ℝ
  let A := (2:ℝ)^n
  have hH0 := zero_le_one.trans hH
  obtain ⟨ha,hb,hd,hv⟩ := seedFamilyBounds hu hH0 n
  obtain ⟨has,hbs,hds,hvs⟩ := seedFromCoeffs_smooth k u n
  have hPre {f : ℝ → ℝ} (hs : ContDiffAt ℝ n f 0) (hj : JetLE n f 0 H) :
      JetLE n (f ∘ s) 0 H := hj.pre s hs (collar_fst_norm_le ℝ ℝ)
  have hSm {f : ℝ → ℝ} (hs : ContDiffAt ℝ n f 0) : ContDiffAt ℝ n (f ∘ s) 0 :=
    hs.comp 0 s.contDiff.contDiffAt
  have ht : JetLE n t 0 1 := JetLE.linear (collar_snd_norm_le ℝ ℝ)
  have hts : ContDiffAt ℝ n t 0 := t.contDiff.contDiffAt
  have hdt := (hPre hds hd).mul (hSm hds) hts ht
  have hvt := (hPre hvs hv).mul (hSm hvs) hts ht
  have hvtt := hvt.mul ((hSm hvs).mul hts) hts ht
  have hhalf := hvtt.const_smul (1/2:ℝ) (((hSm hvs).mul hts).mul hts)
  have hX := ((hPre has ha).add (hSm has) ((hSm hds).mul hts) hdt).add
    ((hSm has).add ((hSm hds).mul hts)) ((((hSm hvs).mul hts).mul hts).const_smul (1/2:ℝ)) hhalf
  have hY := (hPre hbs hb).add (hSm hbs) hts ht
  let B := (2+A+A^2)*H
  have hB : 0≤B := by dsimp [B,A]; positivity
  have hX' : JetLE n (fun v : CollarPlane => (S.map v).1) 0 B := by
    have he : (fun v : CollarPlane => (S.map v).1) =
        fun v => ((S.a ∘ s) v + (S.d ∘ s) v * t v) + (1/2:ℝ) • ((S.v ∘ s) v * t v * t v) := by
      funext v
      dsimp [Seed.map,s,t]
      ring
    rw [he]
    apply hX.mono
    dsimp [B,A]
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    nlinarith [mul_nonneg (sq_nonneg ((2:ℝ)^n)) hH0]
  have hY' : JetLE n (fun v : CollarPlane => (S.map v).2) 0 B := by
    apply hY.mono
    dsimp [B,A]
    nlinarith [mul_nonneg (sq_nonneg ((2:ℝ)^n)) hH0,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) n) hH0]
  have hS := Seed.map_smooth (seedFromCoeffs_smooth k u n)
  exact hX'.prodMk hS.fst hS.snd hY'

/-- The full fixed collar polynomial, including its quadratic transverse term,
has uniform endpoint jets of every order once its rounded coefficients are bounded. -/
theorem roundedTangentJet (k n : ℕ) (u : SeedIndex k → ℝ) (H : ℝ)
    (hH : 1≤H) (hu : ∀ j, |u j|≤H) :
    JetLE n (tangentMap (seedFromCoeffs k u)) 0 ((2+2^(n:ℕ)+(2^n)^2)*H) := by
  let S := seedFromCoeffs k u
  let B := (2+(2:ℝ)^n+((2:ℝ)^n)^2)*H
  have hB : 0≤B := by dsimp [B]; positivity
  have hS := Seed.map_smooth (seedFromCoeffs_smooth k u n)
  have hS' : JetLE n S.map 0 B := roundedPlaneJet k n u H hH hu
  have hsP : ContDiffAt ℝ n S.map (planeIn 0) := by rw [map_zero]; exact hS
  have hP : JetLE n S.map (planeIn 0) B := by rw [map_zero]; exact hS'
  have hI : JetLE n (S.map ∘ planeIn) 0 B := JetLE.pre planeIn hsP hP planeIn_norm
  have hsI : ContDiffAt ℝ n (S.map ∘ planeIn) 0 := hsP.comp 0 planeIn.contDiff.contDiffAt
  change JetLE n (planeOut ∘ (S.map ∘ planeIn)) 0 B
  exact (JetLE.post planeOut hsI hI).mono (mul_le_of_le_one_left hB planeOut_norm)

open private PaperI.GaussVolume.spatialTaylorCoeff_abs_le_of_JetLE from PaperILean.Nov17GaussVolumeOutput in
private theorem matrix_entry_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ψ : Tangent → Tangent) (H : ℝ), 1≤H → ψ 0=0 →
      ContDiffAt ℝ n ψ 0 → JetLE n ψ 0 H →
      ∀ a b, |fullJetMatrix n ψ a b| ≤ C * H^n := by
  classical
  let f := fun (b : FullIndex n) (v : Tangent) =>
    eval v (monomial (fullExponent b) (1:ℝ))
  let B := 1 + ∑ b : FullIndex n, ∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ j (f b) 0‖
  have hB : 1≤B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hf (b : FullIndex n) : JetLE n (f b) 0 B := by
    intro j hj
    refine (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (f b) 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : j<n+1))).trans ?_
    apply le_trans (Finset.single_le_sum (f := fun b => ∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ j (f b) 0‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ b))
    exact le_add_of_nonneg_left zero_le_one
  refine ⟨partitionBound n * B,one_le_mul_of_one_le_of_one_le (one_le_partitionBound n) hB,?_⟩
  intro ψ H hH h0 hψ hJ a b
  have hs : ContDiffAt ℝ n (f b) (ψ 0) := (BinaryExternalJetTransport.contDiff_evalPolynomial _ _).contDiffAt
  have hj : JetLE n (f b) (ψ 0) B := by rw [h0]; exact hf b
  have hg := hJ.comp hψ hs hj hH
  have hle := fullExponent_order a
  change |jetCoeff (fullExponent a) (f b ∘ ψ)| ≤ _
  rw [WideRibbon.jetCoeff_eq_spatialTaylorCoeff _ ((hs.comp 0 hψ).of_le (by exact_mod_cast hle))]
  exact PaperI.GaussVolume.spatialTaylorCoeff_abs_le_of_JetLE hle hg


private def pairIndex (n i j : ℕ) (h : i+j≤n) : FullIndex n :=
  (DerivativeAtlasLayerIndex.fullNaturalIndexEquiv n).symm ⟨![i,j],by simpa [Fin.sum_univ_two] using h⟩

private theorem pairIndex_coords {n i j : ℕ} (h : i+j≤n) :
    fullExponent (pairIndex n i j h) 0 = i ∧ fullExponent (pairIndex n i j h) 1 = j := by
  rw [DerivativeAtlasLayerIndex.fullNaturalIndexEquiv_exponent]
  simp only [pairIndex,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

/-- Uniform pullback bound in terms of the physical graph's Taylor coefficients.
The degree of the rounded seed and both transverse coordinates are arbitrary. -/
theorem rounded_spatial_bound (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {k : ℕ} (u : SeedIndex k → ℝ) {H B : ℝ}, 1≤H → 0≤B →
      (∀ j, |u j|≤H) → ∀ c : Tangent → ℝ, ContDiffAt ℝ n c 0 →
      (∀ i j, i+j≤n → |spatialTaylorCoeff i j c|≤B) →
      ∀ i j, i+j≤n → |spatialTaylorCoeff i j (c ∘ tangentMap (seedFromCoeffs k u))|≤ C*H^n*B := by
  classical
  obtain ⟨A,hA,ha⟩ := matrix_entry_bound n
  let K := 2+(2:ℝ)^n+((2:ℝ)^n)^2
  have hK : 1≤K := by dsimp [K]; linarith [pow_pos (by norm_num : (0:ℝ)<2) n,sq_nonneg ((2:ℝ)^n)]
  let d : ℝ := Fintype.card (FullIndex n)
  refine ⟨d*A*K^n,by dsimp [d]; positivity,?_⟩
  intro k u H B hH hB hu c hc hC i j hij
  let ψ := tangentMap (seedFromCoeffs k u)
  have hs := tangentMap_smooth (seedFromCoeffs_smooth k u n)
  have h0 := tangentMap_center (seedFromCoeffs_centered k u)
  have hJ := roundedTangentJet k n u H hH hu
  have HE := ha ψ (K*H) (one_le_mul_of_one_le_of_one_le hK hH) h0 hs hJ
  have hH0 : 0≤H := zero_le_one.trans hH
  have hA0 : 0≤A := zero_le_one.trans hA
  have hK0 : 0≤K := zero_le_one.trans hK
  have hV : ‖spatialJet n c‖≤B := (pi_norm_le_iff_of_nonneg hB).mpr
    (fun a => by simpa only [Real.norm_eq_abs] using hC _ _ (fullExponent_order a))
  have hb := GaussAtlas.matrix_mulVec_sup_bound (fullJetMatrix n ψ) (A*(K*H)^n) (by positivity) HE (spatialJet n c)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  rw [← spatialJet_comp hc hs h0] at hb'
  have he := (norm_le_pi_norm (spatialJet n (c ∘ ψ)) (pairIndex n i j hij)).trans hb'
  change |spatialTaylorCoeff (fullExponent (pairIndex n i j hij) 0) (fullExponent (pairIndex n i j hij) 1)
    (c ∘ ψ)| ≤ d*(A*(K*H)^n)*B at he
  rw [(pairIndex_coords hij).1,(pairIndex_coords hij).2,mul_pow] at he
  exact he.trans_eq (by ring)

private theorem raised_widths (n : ℕ) (A : FullIndex n → ℝ) (hA : ∀ a, 1≤A a) (H : ℝ) (hH : 1≤H)
    (c : Tangent → ℝ) (hc : ∀ a, |spatialJet n c a|≤A a*H^(2*(fullExponent a 0+fullExponent a 1))) :
    ∀ i j, i+j≤n → |spatialTaylorCoeff i j c|≤(∑ a,A a)*H^(2*n) := by
  intro i j h
  let a := pairIndex n i j h
  have hx := hc a
  change |spatialTaylorCoeff (fullExponent a 0) (fullExponent a 1) c| ≤ _ at hx
  dsimp only [a] at hx
  rw [(pairIndex_coords h).1,(pairIndex_coords h).2] at hx
  exact hx.trans (mul_le_mul (Finset.single_le_sum (fun b _ => zero_le_one.trans (hA b)) (Finset.mem_univ a))
    (pow_le_pow_right₀ hH (by omega)) (by positivity) (Finset.sum_nonneg fun b _ => zero_le_one.trans (hA b)))

open ParentLift

/-- Actual base graph on the normalized parent sheet, in its fixed rounded collar coordinates. -/
theorem base_native_graph_bound (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : SeedIndex k → ℝ) {H : ℝ}, 1≤H → (∀ s, |u s|≤H) →
      ∀ (F : CoefficientSpace k), coefficientEuclideanNorm F≤H →
      originalNormalPhase F 2 0≠0 → |(originalNormalPhase F 2 0)⁻¹|≤H →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1] = 0) →
      ∀ i j, i+j≤2*k → |spatialTaylorCoeff i j (c ∘ tangentMap (seedFromCoeffs k u))|≤ C*H^(6*k) := by
  classical
  let n := 2*k
  obtain ⟨B,hB,hb⟩ := rounded_spatial_bound n
  choose A hA ha using fun a : FullIndex n => baseParent_originalGraph_rowBound k
    (fullExponent a 0) (fullExponent a 1) ((fullExponent_order a).trans (by dsimp [n]; omega))
  have hA0 := Finset.sum_nonneg (s:=Finset.univ) (fun a _ => zero_le_one.trans (hA a))
  refine ⟨B*(∑ a,A a),mul_nonneg hB hA0,?_⟩
  intro u H hH hu F hF hp hi c hc h1 hr i j hij
  have hp' : originalNormalPhase F (1+1) ![c 0,(0:Tangent) 0,(0:Tangent) 1]≠0 := by
    rwa [hc,physical_origin_vector]
  have hs := (originalNormalPhase_same_graph_smooth F 1 c 0 h1.continuousAt hr hp').of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hC := raised_widths n A hA H hH c (fun a => ha a H hH F hF hp hi c hc h1 hr)
  have e := hb u hH (mul_nonneg hA0 (pow_nonneg (zero_le_one.trans hH) _)) hu c hs hC i j hij
  rw [show 6*k=n+2*n by dsimp [n]; omega,pow_add]
  exact e.trans_eq (by ring)

/-- Actual lifted graph in the complete parent coefficient space, uniform in all retained rows. -/
theorem lifted_native_graph_bound (k r : ℕ) (hr : 1≤r) (hrk : r≤k) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : SeedIndex k → ℝ) {H : ℝ}, 1≤H → (∀ s, |u s|≤H) →
      ∀ (F : CoefficientSpace k), coefficientEuclideanNorm F≤H →
      originalNormalPhase F (r+2) 0≠0 → |(originalNormalPhase F (r+2) 0)⁻¹|≤H →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0) →
      ∀ i j, i+j≤2*(k-r) → |spatialTaylorCoeff i j (c ∘ tangentMap (seedFromCoeffs k u))|≤ C*H^(6*(k-r)) := by
  classical
  let n := 2*(k-r)
  obtain ⟨B,hB,hb⟩ := rounded_spatial_bound n
  choose A hA ha using fun a : FullIndex n => liftedParent_originalGraph_rowBound hr hrk
    (fullExponent a 0) (fullExponent a 1) ((fullExponent_order a).trans (by dsimp [n]; omega))
  have hA0 := Finset.sum_nonneg (s:=Finset.univ) (fun a _ => zero_le_one.trans (hA a))
  refine ⟨B*(∑ a,A a),mul_nonneg hB hA0,?_⟩
  intro u H hH hu F hF hp hi c hc h1 hroot i j hij
  have hp' : originalNormalPhase F (r+1+1) ![c 0,(0:Tangent) 0,(0:Tangent) 1]≠0 := by
    rwa [hc,physical_origin_vector]
  have hs := (originalNormalPhase_same_graph_smooth F (r+1) c 0 h1.continuousAt hroot hp').of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hC := raised_widths n A hA H hH c (fun a => ha a H hH F hF hp hi c hc h1 hroot)
  have e := hb u hH (mul_nonneg hA0 (pow_nonneg (zero_le_one.trans hH) _)) hu c hs hC i j hij
  rw [show 6*(k-r)=n+2*n by dsimp [n]; omega,pow_add]
  exact e.trans_eq (by ring)

end PaperI.CollarGraph
