import PaperILean.AffinePullback
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-! II130–135. The only external input is the cited bounded-amplitude quadratic
extension theorem. The coefficient convention, affine reduction and both
conclusions are derived on the original physical and coefficient measures. -/

open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal

noncomputable section
namespace PaperII.QuadraticUpper

open PaperI

private def exponent (i : Fin 9) : BoundedExponent 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![2,0,0], ![1,1,0],
    ![1,0,1], ![0,2,0], ![0,1,1], ![0,0,2]] i

private def orderedMonomial (i : Fin 9) : MonomialIndex 2 :=
  ⟨exponent i, by fin_cases i <;> decide⟩

private theorem orderedMonomial_injective : Function.Injective orderedMonomial := by
  have h : ∀ i j : Fin 9, exponent i = exponent j → i = j := by decide
  intro i j hij
  exact h i j (congrArg Subtype.val hij)

private theorem orderedMonomial_surjective : Function.Surjective orderedMonomial := by
    intro α
    let i := (α.val 0).val
    let j := (α.val 1).val
    let k := (α.val 2).val
    have h₁ : 1 ≤ i+j+k := by simpa only [i,j,k,totalDegree,Fin.sum_univ_three] using α.property.1
    have h₂ : i+j+k ≤ 2 := by simpa only [i,j,k,totalDegree,Fin.sum_univ_three] using α.property.2
    have hi := (α.val 0).isLt
    have hj := (α.val 1).isLt
    have hk := (α.val 2).isLt
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp [i]; omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by dsimp [j]; omega
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by dsimp [k]; omega
    have build {n : Fin 9} (hx : (exponent n 0).val = i) (hy : (exponent n 1).val = j)
        (hz : (exponent n 2).val = k) : orderedMonomial n = α := by
      apply Subtype.ext
      funext l
      apply Fin.ext
      fin_cases l
      · exact hx
      · exact hy
      · exact hz
    rcases hi' with i0 | i1 | i2 <;> rcases hj' with j0 | j1 | j2 <;>
      rcases hk' with k0 | k1 | k2 <;> try omega
    · exact ⟨2, build i0.symm j0.symm k1.symm⟩
    · exact ⟨8, build i0.symm j0.symm k2.symm⟩
    · exact ⟨1, build i0.symm j1.symm k0.symm⟩
    · exact ⟨7, build i0.symm j1.symm k1.symm⟩
    · exact ⟨6, build i0.symm j2.symm k0.symm⟩
    · exact ⟨0, build i1.symm j0.symm k0.symm⟩
    · exact ⟨5, build i1.symm j0.symm k1.symm⟩
    · exact ⟨4, build i1.symm j1.symm k0.symm⟩
    · exact ⟨3, build i2.symm j0.symm k0.symm⟩

/-- Exactly the ordered linear and quadratic frequency coordinates, in the
order `x,y,z,x²,xy,xz,y²,yz,z²`. -/
def monomialEquiv : Fin 9 ≃ MonomialIndex 2 :=
  Equiv.ofBijective orderedMonomial ⟨orderedMonomial_injective, orderedMonomial_surjective⟩

private def quadraticVector (x : PhysicalSpace) : Fin 9 → ℝ :=
  ![x 0, x 1, x 2, (x 0)^2, x 0*x 1, x 0*x 2, (x 1)^2, x 1*x 2, (x 2)^2]

/-- Reindexing transfers literal product Lebesgue measure. -/
def toFrequency : CoefficientSpace 2 ≃ᵐ (Fin 9 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 9 => ℝ) monomialEquiv.symm

private theorem toFrequency_apply (F : CoefficientSpace 2) (i : Fin 9) :
    toFrequency F i = F (monomialEquiv i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 9 => ℝ)
    monomialEquiv.symm F (monomialEquiv i)
  simpa only [Equiv.symm_apply_apply, toFrequency] using h

private theorem coefficientMeasure_volume (k : ℕ) : coefficientMeasure k = volume :=
  volume_pi.symm

private theorem physicalMeasure_volume : physicalMeasure = volume :=
  volume_pi.symm

private theorem toFrequency_measurePreserving :
    MeasurePreserving toFrequency (coefficientMeasure 2) volume := by
  rw [coefficientMeasure_volume]
  exact volume_measurePreserving_piCongrLeft _ monomialEquiv.symm

/-- The ordinary real polynomial representative is the literal dot product
of the nine independent frequencies and the displayed moment vector. -/
theorem phase_frequency (F : CoefficientSpace 2) (x : PhysicalSpace) :
    phase F x = ∑ i : Fin 9, toFrequency F i * quadraticVector x i := by
  rw [phase]
  apply Fintype.sum_equiv monomialEquiv.symm
  intro α
  rw [toFrequency_apply, Equiv.apply_symm_apply]
  have h (i : Fin 9) : (∏ j : Fin 3, x j ^ ((monomialEquiv i).val j).val) = quadraticVector x i := by
    fin_cases i <;> simp [monomialEquiv, orderedMonomial, exponent, quadraticVector, Fin.prod_univ_three]
  simpa only [Equiv.apply_symm_apply] using congrArg (fun a => F α * a) (h (monomialEquiv.symm α))

private def osc (u : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ))

private theorem osc_norm (u : ℝ) : ‖osc u‖ = 1 := by
  simpa [osc, mul_comm] using Complex.norm_exp_ofReal_mul_I u

private theorem osc_add (u v : ℝ) : osc (u+v) = osc u * osc v := by
  simp [osc, mul_add, Complex.exp_add]

private def FourierExtension (g : PhysicalSpace → ℂ) (ξ : Fin 9 → ℝ) : ℂ :=
  ∫ x in unitCube, g x * osc ((2 * Real.pi) * ∑ i, ξ i * quadraticVector x i) ∂physicalMeasure

/-- The published bounded-amplitude cube estimate of Mockenhaupt in the
standard Fourier convention, as stated in Basu–Guo–Zhang–Zorin-Kranich §1.3.
No conclusion on off-cube support or normalized phase coordinates is included. -/
def PublishedMockenhauptQuadraticCube : Prop :=
  ∀ p : ℝ, 8 < p → ∃ C : ℝ, 0 < C ∧ ∀ g : PhysicalSpace → ℂ,
    MemLp g ∞ (physicalMeasure.restrict unitCube) →
    MemLp (FourierExtension g) (ENNReal.ofReal p) volume ∧
      eLpNorm (FourierExtension g) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm g ∞ (physicalMeasure.restrict unitCube)

private def ordinaryExtension (g : PhysicalSpace → ℂ) (F : CoefficientSpace 2) : ℂ :=
  ∫ x in unitCube, g x * osc (phase F x) ∂physicalMeasure

private theorem det_equiv_ne_zero {ι : Type*} [Fintype ι]
    (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : LinearMap.det L.toLinearMap ≠ 0 := by
  have h : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hd := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  intro hz
  rw [hz, zero_mul] at hd
  exact zero_ne_one hd

private def mapFactor {ι : Type*} [Fintype ι] (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : ENNReal :=
  ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹|

private theorem linear_map_volume {ι : Type*} [Fintype ι]
    (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    Measure.map L (volume : Measure (ι → ℝ)) = mapFactor L • volume := by
  simpa only [mapFactor, LinearEquiv.coe_coe] using
    Real.map_linearMap_volume_pi_eq_smul_volume_pi (det_equiv_ne_zero L)

private theorem linear_comp_bound {ι : Type*} [Fintype ι]
    (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (p : ℝ) (f : (ι → ℝ) → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (f ∘ L) (ENNReal.ofReal p) volume ∧
      eLpNorm (f ∘ L) (ENNReal.ofReal p) volume =
        (mapFactor L)^((1 / ENNReal.ofReal p).toReal) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hmeas : AEMeasurable L (volume : Measure (ι → ℝ)) :=
    L.toLinearMap.continuous_on_pi.measurable.aemeasurable
  have hmap : MemLp f (ENNReal.ofReal p) (Measure.map L volume) := by
    rw [linear_map_volume]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hmap.comp_of_map hmeas, ?_⟩
  rw [← eLpNorm_map_measure hmap.aestronglyMeasurable hmeas, linear_map_volume,
    eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top]
  rfl

private theorem ordinary_eq_fourier (g : PhysicalSpace → ℂ) (F : CoefficientSpace 2)
    (h : (2 * Real.pi : ℝ) ≠ 0) :
    ordinaryExtension g F =
      FourierExtension g ((2 * Real.pi)⁻¹ • toFrequency F) := by
  unfold ordinaryExtension FourierExtension
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_frequency]
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]
  rw [← mul_assoc (2 : ℝ) Real.pi]
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

private theorem ordinary_cube_bound (hPublished : PublishedMockenhauptQuadraticCube)
    (p : ℝ) (hp : 8 < p) : ∃ C : ENNReal, C < ⊤ ∧ ∀ g : PhysicalSpace → ℂ,
      MemLp g ∞ (physicalMeasure.restrict unitCube) →
      MemLp (ordinaryExtension g) (ENNReal.ofReal p) (coefficientMeasure 2) ∧
        eLpNorm (ordinaryExtension g) (ENNReal.ofReal p) (coefficientMeasure 2) ≤
          C * eLpNorm g ∞ (physicalMeasure.restrict unitCube) := by
  obtain ⟨C, -, hC⟩ := hPublished p hp
  have hτ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let L := LinearEquiv.smulOfNeZero ℝ (Fin 9 → ℝ) (2 * Real.pi : ℝ)⁻¹ (inv_ne_zero hτ)
  let q := (1 / ENNReal.ofReal p).toReal
  have hfactor : (mapFactor L)^q < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨(mapFactor L)^q * ENNReal.ofReal C, ENNReal.mul_lt_top hfactor ENNReal.ofReal_lt_top, ?_⟩
  intro g hg
  obtain ⟨hLp,hBound⟩ := hC g hg
  obtain ⟨h₁,h₂⟩ := linear_comp_bound L p (FourierExtension g) hLp
  have hmp := toFrequency_measurePreserving
  have heq : ordinaryExtension g = (FourierExtension g ∘ L) ∘ toFrequency := by
    funext F
    simpa only [L, Function.comp_apply, LinearEquiv.smulOfNeZero_apply] using ordinary_eq_fourier g F hτ
  rw [heq]
  refine ⟨h₁.comp_measurePreserving hmp, ?_⟩
  rw [eLpNorm_comp_measurePreserving h₁.aestronglyMeasurable hmp, h₂, mul_assoc]
  exact mul_le_mul_left' hBound _

private def scalarMatrix (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  s • 1

private theorem scalarMatrix_det (s : ℝ) : (scalarMatrix s).det = s^3 := by
  simp [scalarMatrix, Matrix.det_smul]

private theorem scalarMatrix_det_ne_zero {s : ℝ} (hs : 0 < s) : (scalarMatrix s).det ≠ 0 := by
  rw [scalarMatrix_det]
  exact pow_ne_zero _ hs.ne'

private def dilate (c : PhysicalSpace) (s : ℝ) (x : PhysicalSpace) : PhysicalSpace := c + s • x

private theorem dilate_apply (c : PhysicalSpace) (s : ℝ) (x : PhysicalSpace) :
    dilate c s x = affinePoint c (scalarMatrix s) x := by
  change c + s • x = c + (scalarMatrix s) *ᵥ x
  rw [scalarMatrix, smul_mulVec_assoc, one_mulVec]

private theorem continuous_dilate (c : PhysicalSpace) (s : ℝ) : Continuous (dilate c s) :=
  continuous_const.add (continuous_const.smul continuous_id)

private theorem map_dilate_measure (c : PhysicalSpace) {s : ℝ} (hs : 0 < s) :
    Measure.map (dilate c s) physicalMeasure = ENNReal.ofReal (s^3)⁻¹ • physicalMeasure := by
  have hmul : Continuous (fun x : PhysicalSpace => s • x) := continuous_const.smul continuous_id
  have hlinear : (fun x : PhysicalSpace => s • x) = ⇑(Matrix.toLin' (scalarMatrix s)) := by
    funext x
    change s • x = (scalarMatrix s) *ᵥ x
    rw [scalarMatrix, smul_mulVec_assoc, one_mulVec]
  rw [physicalMeasure_volume]
  have hTranslation := measurePreserving_add_left (volume : Measure PhysicalSpace) c
  have hMap₀ : Measure.map (fun x : PhysicalSpace => s • x) (volume : Measure PhysicalSpace) =
      ENNReal.ofReal (s^3)⁻¹ • volume := by
    rw [hlinear,
      Real.map_matrix_volume_pi_eq_smul_volume_pi (scalarMatrix_det_ne_zero hs), scalarMatrix_det,
      abs_of_pos (inv_pos.mpr (pow_pos hs _))]
  have hcompose : (dilate c s) = (fun x : PhysicalSpace => c + x) ∘ (fun x : PhysicalSpace => s • x) := rfl
  rw [hcompose, ← Measure.map_map hTranslation.measurable hmul.measurable, hMap₀,
    Measure.map_smul, hTranslation.map_eq]

private theorem exists_support_dilation (K : Set PhysicalSpace) (hK : IsCompact K) :
    ∃ (c : PhysicalSpace) (s : ℝ), 0 < s ∧ K ⊆ dilate c s '' unitCube := by
  obtain ⟨R,hR,hB⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨fun _ => -R, 2*R, by positivity, ?_⟩
  intro x hx
  have hBounds (i : Fin 3) : -R ≤ x i ∧ x i ≤ R := by
    have h := (norm_le_pi_norm x i).trans (hB x hx)
    rw [Real.norm_eq_abs, abs_le] at h
    exact h
  let z : PhysicalSpace := fun i => (x i + R)/(2*R)
  have hz : z ∈ unitCube := by
    intro i
    change (x i+R)/(2*R) ∈ Icc 0 1
    constructor
    · exact div_nonneg (by linarith only [(hBounds i).1]) (by positivity)
    · apply (div_le_iff₀ (show 0 < 2*R by positivity)).2
      linarith only [(hBounds i).2]
  refine ⟨z,hz,?_⟩
  funext i
  change -R + (2*R)*((x i+R)/(2*R)) = x i
  field_simp

private theorem off_dilated_cube_zero {a : PhysicalSpace → ℂ} {K : Set PhysicalSpace}
    {c : PhysicalSpace} {s : ℝ} (hs : 0 < s) (hK : tsupport a ⊆ K)
    (hIn : K ⊆ dilate c s '' unitCube) {x : PhysicalSpace} (hx : x ∉ unitCube) :
    a (dilate c s x) = 0 := by
  apply image_eq_zero_of_nmem_tsupport
  intro hmem
  obtain ⟨y, hy, hxy⟩ := hIn (hK hmem)
  have heq : y = x := by
    funext i
    have h := congrFun hxy i
    change c i + s*y i = c i + s*x i at h
    apply (mul_left_cancel₀ hs.ne')
    linarith only [h]
  exact hx (heq ▸ hy)

private theorem measurableSet_cube : MeasurableSet unitCube := by
  have h : unitCube = Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [unitCube, Set.mem_pi, Pi.le_def, forall_and]
  rw [h]
  exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc

private theorem continuous_osc_phase (F : CoefficientSpace 2) :
    Continuous (fun x : PhysicalSpace => osc (phase F x)) := by
  unfold osc
  have hf : Continuous (phase F) := by
    unfold phase
    exact continuous_finset_sum _ fun _ _ => continuous_const.mul
      (continuous_finset_prod _ fun _ _ => (continuous_apply _).pow _)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hf)).cexp

private theorem aestronglyMeasurable_amplitude (a : PhysicalSpace → ℂ) (ha : Continuous a) :
    AEStronglyMeasurable (amplitudeIntegral a : CoefficientSpace 2 → ℂ) (coefficientMeasure 2) := by
  unfold amplitudeIntegral
  have hf : Continuous (fun z : CoefficientSpace 2 × PhysicalSpace => phase z.1 z.2) := by
    unfold phase
    exact continuous_finset_sum _ fun _ _ => ((continuous_apply _).comp continuous_fst).mul
      (continuous_finset_prod _ fun _ _ => ((continuous_apply _).comp continuous_snd).pow _)
  have h : Continuous (Function.uncurry
      (fun (F : CoefficientSpace 2) (x : PhysicalSpace) =>
        a x * Complex.exp (Complex.I * (phase F x : ℂ)))) :=
    (ha.comp continuous_snd).mul (continuous_const.mul (Complex.continuous_ofReal.comp hf)).cexp
  rw [physicalMeasure_volume]
  exact (h.stronglyMeasurable.integral_prod_right (ν := (volume : Measure PhysicalSpace))).aestronglyMeasurable

private theorem norm_affine_amplitude (a : PhysicalSpace → ℂ) (ha : Continuous a)
    {K : Set PhysicalSpace} {c : PhysicalSpace} {s : ℝ} (hs : 0 < s) (haK : tsupport a ⊆ K)
    (hK : K ⊆ dilate c s '' unitCube) (F : CoefficientSpace 2) :
    ‖amplitudeIntegral a F‖ = s^3 *
      ‖ordinaryExtension (a ∘ dilate c s) (affineCoefficientMap 2 c (scalarMatrix s) F)‖ := by
  let B := scalarMatrix s
  let A := affineCoefficientMap 2 c B F
  let f := fun x : PhysicalSpace => a x * osc (phase F x)
  have hf : Continuous f := ha.mul (continuous_osc_phase F)
  have h : (∫ x, f x ∂Measure.map (dilate c s) physicalMeasure) =
      ∫ x, f (dilate c s x) ∂physicalMeasure :=
    integral_map (continuous_dilate c s).measurable.aemeasurable hf.aestronglyMeasurable
  rw [map_dilate_measure c hs, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at h
  have hphase (x : PhysicalSpace) : phase F (dilate c s x) = phase A x + phase F c := by
    rw [dilate_apply, show phase A x = _ from phase_affineCoefficientMap 2 c B F x]
    ring
  have hterm : (fun x => f (dilate c s x)) = (fun x => osc (phase F c) *
      (unitCube.indicator (fun x => a (dilate c s x) * osc (phase A x)) x)) := by
    funext x
    by_cases hx : x ∈ unitCube
    · rw [indicator_of_mem hx]
      simp only [f, hphase, osc_add]
      ring
    · rw [indicator_of_not_mem hx, mul_zero]
      simp [f, off_dilated_cube_zero hs haK hK hx]
  rw [hterm, integral_const_mul, integral_indicator measurableSet_cube] at h
  have hh := congrArg norm h
  change ‖(s^3)⁻¹ • amplitudeIntegral a F‖ =
    ‖osc (phase F c) * ordinaryExtension (a ∘ dilate c s) A‖ at hh
  rw [norm_smul, norm_mul, osc_norm, one_mul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hs _))] at hh
  calc
    ‖amplitudeIntegral a F‖ = s^3 * ((s^3)⁻¹ * ‖amplitudeIntegral a F‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
    _ = _ := congrArg (fun x => s^3 * x) hh

private theorem smooth_zero_finite {a : PhysicalSpace → ℂ} (ha : Continuous a)
    (hcompact : HasCompactSupport a) : smoothSeminorm 0 a < ⊤ := by
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuous ha
  refine lt_of_le_of_lt (b := ENNReal.ofReal M) ?_ ENNReal.ofReal_lt_top
  unfold smoothSeminorm
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  have h : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
  rw [h, norm_iteratedFDeriv_zero]
  exact ENNReal.ofReal_le_ofReal (hM x)

private theorem amplitude_essSup_bound (a : PhysicalSpace → ℂ) (T : PhysicalSpace → PhysicalSpace) :
    eLpNorm (a ∘ T) ∞ (physicalMeasure.restrict unitCube) ≤ smoothSeminorm 0 a := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards with x
  have h : ENNReal.ofReal ‖a (T x)‖ ≤ smoothSeminorm 0 a := by
    unfold smoothSeminorm
    calc
      _ = ENNReal.ofReal ‖iteratedFDeriv ℝ (0 : ℕ) a (T x)‖ := by rw [norm_iteratedFDeriv_zero]
      _ ≤ (⨆ y : PhysicalSpace, ENNReal.ofReal ‖iteratedFDeriv ℝ (0 : Fin 1).val a y‖) :=
        le_iSup (fun y : PhysicalSpace => ENNReal.ofReal ‖iteratedFDeriv ℝ (0 : Fin 1).val a y‖) (T x)
      _ ≤ _ := le_iSup (fun i : Fin 1 => ⨆ y : PhysicalSpace,
        ENNReal.ofReal ‖iteratedFDeriv ℝ i.val a y‖) (0 : Fin 1)
  exact (ofReal_norm_eq_enorm _).symm.trans_le h

private theorem supported_bound (p : ℝ) (C : ENNReal) (hC : C < ⊤)
    (hCube : ∀ g : PhysicalSpace → ℂ, MemLp g ∞ (physicalMeasure.restrict unitCube) →
      MemLp (ordinaryExtension g) (ENNReal.ofReal p) (coefficientMeasure 2) ∧
        eLpNorm (ordinaryExtension g) (ENNReal.ofReal p) (coefficientMeasure 2) ≤
          C * eLpNorm g ∞ (physicalMeasure.restrict unitCube))
    (K : Set PhysicalSpace) (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : PhysicalSpace → ℂ, SmoothCompactAmplitude a → tsupport a ⊆ K →
      MemLp (amplitudeIntegral a : CoefficientSpace 2 → ℂ) (ENNReal.ofReal p)
          (coefficientMeasure 2) ∧
        eLpNorm (amplitudeIntegral a : CoefficientSpace 2 → ℂ) (ENNReal.ofReal p)
          (coefficientMeasure 2) ≤ ENNReal.ofReal D * smoothSeminorm 0 a := by
  obtain ⟨c,s,hs,hK'⟩ := exists_support_dilation K hK
  let L := affineCoefficientEquiv 2 c (scalarMatrix s) (scalarMatrix_det_ne_zero hs)
  let q := (1 / ENNReal.ofReal p).toReal
  let D := ENNReal.ofReal (s^3) * (mapFactor L)^q * C
  have hfactor : (mapFactor L)^q < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hD : D < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfactor) hC
  refine ⟨D.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro a ha haK
  let g := a ∘ dilate c s
  have hcont := ha.1.continuous
  have hA : MemLp g ∞ (physicalMeasure.restrict unitCube) :=
    ⟨(hcont.comp (continuous_dilate c s)).aestronglyMeasurable,
      (amplitude_essSup_bound a (dilate c s)).trans_lt (smooth_zero_finite hcont ha.2)⟩
  obtain ⟨hE,hBound⟩ := hCube g hA
  rw [coefficientMeasure_volume] at hE hBound
  obtain ⟨h₁,h₂⟩ := linear_comp_bound L p (ordinaryExtension g) hE
  have h₃ := h₁.const_smul (s^3)
  rw [← coefficientMeasure_volume] at h₃
  have hEq : ∀ F : CoefficientSpace 2,
      ‖(s^3 • (ordinaryExtension g ∘ L)) F‖ = ‖amplitudeIntegral a F‖ := by
    intro F
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (norm_affine_amplitude a hcont hs haK hK' F).symm
  have hEqAE := Eventually.of_forall (f := ae (coefficientMeasure 2)) hEq
  refine ⟨h₃.congr_norm (aestronglyMeasurable_amplitude a hcont) hEqAE, ?_⟩
  rw [← eLpNorm_congr_norm_ae hEqAE, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity),
    coefficientMeasure_volume, h₂, ENNReal.ofReal_toReal hD.ne]
  dsimp only [D,q]
  have hBound' := hBound.trans (mul_le_mul_left' (amplitude_essSup_bound a (dilate c s)) C)
  simp only [mul_assoc]
  exact mul_le_mul_left' (mul_le_mul_left' hBound' _) _

/-- The two conclusions of Proposition II130–135. The external theorem is
exactly the published cube restriction estimate for bounded amplitudes. -/
theorem quadratic_upper_bound (hPublished : PublishedMockenhauptQuadraticCube)
    (p : ℝ) (hp : 8 < p) :
    ((∀ a : PhysicalSpace → ℂ, SmoothCompactAmplitude a →
      MemLp (amplitudeIntegral a : CoefficientSpace 2 → ℂ) (ENNReal.ofReal p)
        (coefficientMeasure 2)) ∧ SmoothUniformBound 2 p) ∧
    MemLp (cubeIntegral : CoefficientSpace 2 → ℂ) (ENNReal.ofReal p) (coefficientMeasure 2) := by
  obtain ⟨C,hC,hCube⟩ := ordinary_cube_bound hPublished p hp
  have support := supported_bound p C hC hCube
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨_,_,h⟩ := support (tsupport a) ha.2
    exact (h a ha Set.Subset.rfl).1
  · intro K hK
    obtain ⟨D,hD,h⟩ := support K hK
    exact ⟨0,D,hD, fun a ha haK => (h a ha haK).2⟩
  · obtain ⟨h,_⟩ := hCube (fun _ => 1) (memLp_top_const 1)
    have heq : ordinaryExtension (fun _ => 1) = (cubeIntegral : CoefficientSpace 2 → ℂ) := by
      funext F
      simp [ordinaryExtension, osc, cubeIntegral]
    rwa [heq] at h

end PaperII.QuadraticUpper

#print axioms PaperII.QuadraticUpper.quadratic_upper_bound
