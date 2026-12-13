import PaperILean.OrderMParameterizedShear
import PaperILean.PolynomialSignDefinability

/-! Paper I I2345–2396. The null joint measure uses physical endpoint variables
on its image and (η,f) on its parameter space. The fixed Gauss fiber uses (a,f).
The quantitative theorem retains the entire selected free slice and original window. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology Function

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers OriginalHaarWindowMeasures

abbrev CoefficientFiber {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :=
  FreeCoordinates r × FrameSpace

def gaussIncidence {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (v : Center)
    (p : CoefficientFiber r) : CoefficientSpace k :=
  (haarIncidence .gauss r (p, v)).1

def squareGaussIncidence {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (v : Center) :
    CoefficientFiber r → CoefficientFiber r :=
  splitCoefficients r ∘ gaussIncidence r v

private theorem gaussSquare_section {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (v : Center) :
    squareGaussIncidence r v = Prod.fst ∘ squareHaarIncidence .gauss r ∘ (fun p => (p, v)) :=
  rfl

private theorem smooth_gaussSquare {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (v : Center) :
    ContDiff ℝ ⊤ (squareGaussIncidence r v) := by
  rw [gaussSquare_section]
  exact contDiff_fst.comp ((smooth_squareHaarIncidence .gauss r).comp
    (contDiff_id.prodMk contDiff_const))

private theorem squareGauss_det {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (v : Center)
    (p : CoefficientFiber r) :
    (fderiv ℝ (squareGaussIncidence r v) p).det =
      (fderiv ℝ (squareHaarIncidence .gauss r) (p, v)).det := by
  let T := squareHaarIncidence .gauss r
  let D := fderiv ℝ T (p, v)
  let Dx := fderiv ℝ (squareGaussIncidence r v) p
  let pr := ContinuousLinearMap.fst ℝ (CoefficientFiber r) Center
  let pr' := ContinuousLinearMap.snd ℝ (CoefficientFiber r) Center
  let ins := ContinuousLinearMap.inl ℝ (CoefficientFiber r) Center
  have hd : HasFDerivAt T D (p, v) :=
    ((smooth_squareHaarIncidence .gauss r).differentiable (by simp) _).hasFDerivAt
  have hi : HasFDerivAt (fun y => (y, v)) ins p := by
    simpa [ins, Prod.mk_add_mk] using
      (ins.hasFDerivAt (x := p)).add_const (0, v)
  have hdx : Dx = pr.comp (D.comp ins) := by
    change fderiv ℝ (squareGaussIncidence r v) p = _
    rw [gaussSquare_section]
    exact (pr.hasFDerivAt.comp p (hd.comp p hi)).fderiv
  have hdy : pr'.comp D = pr' := by
    have h := (pr'.hasFDerivAt.comp (p, v) hd).fderiv
    have he : pr' ∘ T = pr' := rfl
    rw [he, pr'.fderiv] at h
    exact h.symm
  have h1 (u : CoefficientFiber r) : D (u, 0) = (Dx u, 0) := by
    apply Prod.ext
    · rw [hdx]
      rfl
    · exact congrArg (fun L : Parameters r →L[ℝ] Center => L (u, 0)) hdy
  have h2 (w : Center) : (D (0, w)).2 = (LinearMap.id : Center →ₗ[ℝ] Center) w :=
    congrArg (fun L : Parameters r →L[ℝ] Center => L (0, w)) hdy
  have hdet := det_product_triangle D.toLinearMap Dx.toLinearMap LinearMap.id h1 h2
  change LinearMap.det Dx.toLinearMap = LinearMap.det D.toLinearMap
  rw [hdet, LinearMap.det_id, mul_one]

/-- Exact Gauss coefficient density on all local selected slices at the fixed `(a,f)`. -/
theorem fixed_gauss_sheet_density {k m : ℕ} (hm : 2 ≤ m) (hk : m + 1 ≤ k) (v : Center)
    (S : Set (CoefficientFiber (rowIndex .gauss hm hk))) (hS : MeasurableSet S)
    (hgraph : ∀ p ∈ S, RegularGraph .gauss m (zeroNormal _ p.1)) :
    ∃ R : ℕ → Set (CoefficientFiber (rowIndex .gauss hm hk)),
      (∀ n, MeasurableSet (R n)) ∧ Pairwise (Disjoint on R) ∧ (⋃ n, R n) = S ∧
      ∀ n, Measure.map (gaussIncidence (rowIndex .gauss hm hk) v)
        ((volume.restrict (R n)).withDensity (fun p => coefficientWeight .gauss m (zeroNormal _ p.1))) =
        volume.restrict (gaussIncidence (rowIndex .gauss hm hk) v '' R n) := by
  let r := rowIndex .gauss hm hk
  let T := squareGaussIncidence r v
  let I := gaussIncidence r v
  let E := splitCoefficientMeasurable r
  letI : (volume : Measure (CoefficientFiber r)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hD p : HasFDerivAt T (fderiv ℝ T p) p :=
    ((smooth_gaussSquare r v).differentiable (by simp) p).hasFDerivAt
  obtain ⟨R, hR, hdis, hcov, hi⟩ := measurable_injective_partition (T := T) hS
    (fun p hp => local_injective_of_nonzero_det
      ((smooth_gaussSquare r v).contDiffAt.of_le (by simp))
      (by rw [squareGauss_det]; exact haarJacobian_regular .gauss hm hk (p, v) (hgraph p hp)))
  refine ⟨R, hR, hdis, hcov, ?_⟩
  intro n
  have hsub : R n ⊆ S := hcov ▸ subset_iUnion R n
  have hd : ∀ᵐ p ∂((volume : Measure (CoefficientFiber r)).restrict (R n)),
      ENNReal.ofReal |(fderiv ℝ T p).det| = coefficientWeight .gauss m (zeroNormal r p.1) := by
    filter_upwards [ae_restrict_mem (hR n)] with p hp
    rw [squareGauss_det]
    exact haarJacobian_eq_weight .gauss hm hk (p, v) (hgraph p (hsub hp))
  have hmT := (smooth_gaussSquare r v).continuous.measurable
  have he := map_withDensity_abs_det_fderiv_eq_addHaar volume (hR n)
    (fun p _ => (hD p).hasFDerivWithinAt) (hi n) hmT
  rw [withDensity_congr_ae hd] at he
  have hcomp : E.symm ∘ T = I :=
    funext fun p => E.symm_apply_apply (I p)
  have hpres := MeasurePreserving.symm E (measurePreserving_splitCoefficients r)
  have hpre : E.symm ⁻¹' (I '' R n) = T '' R n := by
    rw [E.preimage_symm, Set.image_image]
    rfl
  have him : MeasurableSet (I '' R n) := by
    have hn : MeasurableSet (T '' R n) :=
      measurable_image_of_fderivWithin (hR n) (fun p _ => (hD p).hasFDerivWithinAt) (hi n)
    have hh : E.symm '' (T '' R n) = I '' R n := by
      rw [Set.image_image]
      exact congrArg (fun g : CoefficientFiber r → CoefficientSpace k => g '' R n) hcomp
    rw [← hh]
    exact E.symm.measurableSet_image.mpr hn
  have h := congrArg (Measure.map E.symm) he
  rw [Measure.map_map E.symm.measurable hmT, hcomp] at h
  rw [← hpres.map_eq, Measure.restrict_map E.symm.measurable him, hpre]
  exact h

/-- The normalization data of the source, specified using forward pullback of
the original coefficients rather than a presumed incidence or volume identity. -/
def SelectedFrame {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (q : PhysicalCoordinates k) (p : Parameters r) : Prop :=
  let g := haarFrame chart p.1.2 p.2
  originalUpperCoefficientPullback q.1 g = zeroNormal r p.1.1 ∧
    q.2 = match chart with
      | .null => ![g 4, g 5]
      | .gauss => ![g 0, g 5]

theorem selectedFrame_reconstruction {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (q : PhysicalCoordinates k) (p : Parameters r)
    (h : SelectedFrame chart r q p) : haarIncidence chart r p = q := by
  obtain ⟨h₁, h₂⟩ := h
  apply Prod.ext
  · rw [haarIncidence_coefficients, ← h₁]
    exact NullFiberCoordinates.coefficient_reconstruction q.1 _
  · symm
    cases chart
    · rw [h₂]
      ext i
      fin_cases i <;> simp [haarFrame, haarIncidence, nullCoordinates, incidenceMap,
        body, OrderMSlice.nullSubgroup, seed, originalUpperAffineComp]
    · rw [h₂]
      ext i
      fin_cases i <;> simp [haarFrame, frame_gauss, haarIncidence, incidenceMap]

/-- The original fixed coefficient set, an admissible selected sheet, and the prescribed
full-slice output and point areas. The hypotheses encode the stated set, box, and
conditioning data. None is an incidence-density or a Haar-volume estimate. -/
structure CoefficientPointSheet (k m : ℕ) (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k) where
  S : Set (Parameters (rowIndex chart hm hk))
  candidate : Set Center
  phaseSet : Set (CoefficientSpace k)
  good : Set (PhysicalCoordinates k)
  originalWindow : Set (CoefficientSpace k)
  goodArea : ℝ≥0∞
  candidateArea : ℝ≥0∞
  measurableS : MeasurableSet S
  measurableCandidate : MeasurableSet candidate
  measurablePhaseSet : MeasurableSet phaseSet
  measurableGood : MeasurableSet good
  goodArea_pos : goodArea ≠ 0
  goodArea_finite : goodArea ≠ ∞
  goodArea_lower : ∀ F ∈ phaseSet, goodArea ≤ (volume : Measure Center) {v | (F,v) ∈ good}
  candidateArea_upper : (volume : Measure Center) candidate ≤ candidateArea
  selectedFrames : ∀ q ∈ good, ∃ p ∈ S, SelectedFrame chart (rowIndex chart hm hk) q p
  pointsInCandidate : ∀ p ∈ S, p.2 ∈ candidate
  originalAdmissible : ∀ p ∈ S, (haarIncidence chart (rowIndex chart hm hk) p).1 ∈ originalWindow
  regularGraph : ∀ p ∈ S, RegularGraph chart m (zeroNormal _ p.1.1)

structure PointFactorInputs (k m : ℕ) (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    extends CoefficientPointSheet k m chart hm hk where
  freeSet : Set (FreeCoordinates (rowIndex chart hm hk))
  output : FreeCoordinates (rowIndex chart hm hk) → FreeCoordinates (rowIndex chart hm hk)
  outputBox : Set (FreeCoordinates (rowIndex chart hm hk))
  lowerJacobian : ℝ
  multiplicity : ℕ
  measurableFreeSet : MeasurableSet freeSet
  measurableOutputBox : MeasurableSet outputBox
  fullSliceBound : ∀ p ∈ S, p.1.1 ∈ freeSet
  outputBoxContains : output '' freeSet ⊆ outputBox
  outputSmooth : ∀ u ∈ freeSet, ContDiffAt ℝ 1 output u
  lowerJacobian_pos : 0 < lowerJacobian
  determinantBound : ∀ u ∈ freeSet, lowerJacobian ≤ |(fderiv ℝ output u).det|
  multiplicityBound : ∀ y, (freeSet ∩ output ⁻¹' {y}).encard ≤ multiplicity

/-- The shear coordinate is external to each full square map, with one output
box and one uniform bound for the section determinants and preimage counts. -/
structure ShearPointFactorInputs (k m : ℕ) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    extends CoefficientPointSheet k m .null hm hk where
  interval : Set ℝ
  freeSet : ℝ → Set (FreeCoordinates (rowIndex .null hm hk))
  output : ℝ → FreeCoordinates (rowIndex .null hm hk) → FreeCoordinates (rowIndex .null hm hk)
  outputBox : Set (FreeCoordinates (rowIndex .null hm hk))
  lowerJacobian : ℝ
  multiplicity : ℕ
  measurableInterval : MeasurableSet interval
  measurableFreeSet : ∀ t ∈ interval, MeasurableSet (freeSet t)
  measurableOutputBox : MeasurableSet outputBox
  fullSliceBound : ∀ p ∈ S, p.1.2 3 ∈ interval ∧ p.1.1 ∈ freeSet (p.1.2 3)
  outputBoxContains : ∀ t ∈ interval, output t '' freeSet t ⊆ outputBox
  outputSmooth : ∀ t ∈ interval, ∀ u ∈ freeSet t, ContDiffAt ℝ 1 (output t) u
  lowerJacobian_pos : 0 < lowerJacobian
  determinantBound : ∀ t ∈ interval, ∀ u ∈ freeSet t, lowerJacobian ≤ |(fderiv ℝ (output t) u).det|
  multiplicityBound : ∀ t ∈ interval, ∀ y, (freeSet t ∩ output t ⁻¹' {y}).encard ≤ multiplicity

private theorem pointFactor_coverage {k m : ℕ} {chart : Chart} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (X : CoefficientPointSheet k m chart hm hk) :
    X.good ⊆ haarIncidence chart (rowIndex chart hm hk) '' X.S := by
  intro q hq
  obtain ⟨p, hp, hf⟩ := X.selectedFrames q hq
  exact ⟨p, hp, selectedFrame_reconstruction chart _ q p hf⟩

private theorem polynomialWindow_measurable {k : ℕ}
    (A : Finset (MvPolynomial (MonomialIndex k) ℝ)) (W : Set (CoefficientSpace k))
    (hW : PolynomialSignDetermined A W) : MeasurableSet W := by
  convert hasPolynomialSignDescription_borel (show HasPolynomialSignDescription W from ⟨A, hW⟩)
  exact BorelSpace.measurable_eq


def activeSubgroup (chart : Chart) : OriginalHaarSubgroup :=
  if chart = .null then .H0 else .H

def pointFactorOutput {k m : ℕ} {chart : Chart} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (X : PointFactorInputs k m chart hm hk) : ℝ≥0∞ :=
  (X.multiplicity : ℝ≥0∞) * ENNReal.ofReal X.lowerJacobian⁻¹ *
    volume X.outputBox * (X.candidateArea / X.goodArea)

theorem ordinary_point_factor {k m : ℕ} {chart : Chart} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (X : PointFactorInputs k m chart hm hk) (hW : MeasurableSet X.originalWindow)
    (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ p ∈ X.S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ B)
    (C : ℝ≥0∞)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup chart)
      (orbitCosetWindow (activeSubgroup chart) X.originalWindow J g₀
        (if chart = .null then false else true)) ≤ C) :
    volume X.phaseSet ≤
      ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * B ^ 4) * C * pointFactorOutput X := by
  let r := rowIndex chart hm hk
  have hH u (hu : u ∈ X.freeSet) v (hv : v ∈ X.candidate) :
      (volume : Measure FrameSpace) {w | ((u,w),v) ∈ X.S} ≤ C := by
    have hsub : {w | ((u,w),v) ∈ X.S} ⊆ {w |
      originalUpperCoefficientPullback (zeroNormal r u)
        (originalUpperAffineInv (haarFrame chart w v)) ∈ X.originalWindow} := by
      intro w hw
      have h := X.originalAdmissible ((u, w), v) (show ((u,w),v) ∈ X.S from hw)
      rw [haarIncidence_coefficients] at h
      exact h
    exact (measure_mono hsub).trans (haar_frame_window_le chart X.originalWindow hW _ v C (hHaar _))
  have h := estimate_from_literal_fibers chart hm hk X.S X.measurableS
    X.freeSet X.measurableFreeSet X.candidate X.measurableCandidate X.phaseSet X.measurablePhaseSet
    X.good X.measurableGood X.goodArea X.goodArea_pos X.goodArea_finite X.goodArea_lower
    (pointFactor_coverage X.toCoefficientPointSheet) X.fullSliceBound X.pointsInCandidate B hB hbounded X.regularGraph C hH
    X.output X.outputBox X.measurableOutputBox X.outputBoxContains X.outputSmooth
    X.lowerJacobian X.lowerJacobian_pos X.determinantBound X.multiplicity X.multiplicityBound
    X.candidateArea X.candidateArea_upper
  simpa only [pointFactorOutput, mul_assoc] using h

def shearPointFactorOutput {k m : ℕ} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (X : ShearPointFactorInputs k m hm hk) : ℝ≥0∞ :=
  (X.multiplicity : ℝ≥0∞) * ENNReal.ofReal X.lowerJacobian⁻¹ *
    volume X.outputBox * (X.candidateArea / X.goodArea)

theorem shear_interval_point_factor {k m : ℕ} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (X : ShearPointFactorInputs k m hm hk) (hW : MeasurableSet X.originalWindow)
    (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ p ∈ X.S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ B)
    (C : ℝ≥0∞)
    (hHaar : ∀ J g₀, subgroupHaar .H3 (orbitCosetWindow .H3 X.originalWindow J g₀ false) ≤ C) :
    volume X.phaseSet ≤
      ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * B ^ 4) * C *
        (volume : Measure ℝ) X.interval * shearPointFactorOutput X := by
  let r := rowIndex .null hm hk
  let D := ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * B ^ 4)
  let CA := ENNReal.ofReal X.lowerJacobian⁻¹ * (X.multiplicity : ℝ≥0∞) * volume X.outputBox
  have hA (t : ℝ) (ht : t ∈ X.interval) : volume (X.freeSet t) ≤ CA :=
    measure_preimage_le_of_det_and_multiplicity volume (X.measurableFreeSet t ht)
      X.measurableOutputBox (X.outputBoxContains t ht) (X.outputSmooth t ht)
      X.lowerJacobian_pos (X.determinantBound t ht) X.multiplicity (X.multiplicityBound t ht)
  have hS := parameterized_shear_measure_le r X.S X.measurableS X.freeSet X.candidate
    X.measurableCandidate X.originalWindow hW X.interval X.measurableInterval C CA
    X.measurableFreeSet hA (fun p hp => ⟨(X.fullSliceBound p hp).1, (X.fullSliceBound p hp).2,
      X.pointsInCandidate p hp⟩) X.originalAdmissible hHaar
  have h : X.goodArea * volume X.phaseSet ≤ D * ((volume : Measure ℝ) X.interval * CA * X.candidateArea * C) := by
    calc
      _ ≤ volume X.good :=
        good_endpoint_lower X.phaseSet X.measurablePhaseSet X.good X.measurableGood X.goodArea X.goodArea_lower
      _ ≤ volume (haarIncidence .null r '' X.S) := measure_mono
        (pointFactor_coverage X.toCoefficientPointSheet)
      _ ≤ ∫⁻ p in X.S, coefficientWeight .null m (zeroNormal r p.1.1) :=
        haar_image_measure_le .null hm hk X.S X.measurableS X.regularGraph
      _ ≤ D * volume X.S := weight_integral_le .null hm hk X.S X.measurableS B hB hbounded X.regularGraph
      _ ≤ _ := by
        gcongr
        exact hS.trans (by gcongr; exact X.candidateArea_upper)
  have hdiv : volume X.phaseSet ≤
      D * ((volume : Measure ℝ) X.interval * CA * X.candidateArea * C) / X.goodArea :=
    (ENNReal.le_div_iff_mul_le (Or.inl X.goodArea_pos) (Or.inl X.goodArea_finite)).2
      ((mul_comm (volume X.phaseSet) X.goodArea).le.trans h)
  simpa [D, CA, shearPointFactorOutput, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv

theorem null_joint_density {k m : ℕ} (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (S : Set (Parameters (rowIndex .null hm hk))) (hs : MeasurableSet S)
    (hgraph : ∀ p ∈ S, RegularGraph .null m (zeroNormal _ p.1.1)) :
    ∃ R : ℕ → Set (Parameters (rowIndex .null hm hk)),
      (∀ n, MeasurableSet (R n)) ∧ Pairwise (Disjoint on R) ∧ (⋃ n, R n) = S ∧
      ∀ n, Measure.map (haarIncidence .null (rowIndex .null hm hk))
        ((volume.restrict (R n)).withDensity (fun p => coefficientWeight .null m (zeroNormal _ p.1.1))) =
        volume.restrict (haarIncidence .null (rowIndex .null hm hk) '' R n) :=
  haar_sheet_density .null hm hk S hs hgraph

private theorem power_factor {k : ℕ} {P c b A : ℝ} (hP : 2 ≤ P) :
    ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * (P ^ c) ^ 4) *
      ENNReal.ofReal (A * P ^ b) =
      ENNReal.ofReal ((4 * (k.factorial : ℝ) ^ 4 * A) * P ^ (4 * c + b)) := by
  have hp : 0 < P := by linarith
  have hpow : P ^ (4 * c) = (P ^ c) ^ 4 := by
    rw [show 4 * c = c * (4 : ℕ) by norm_num [mul_comm],
      Real.rpow_mul hp.le, Real.rpow_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hp, hpow]
  congr 1
  ring

/-- The full quantitative part of I2345–2396. The fixed-window Haar proof
uses the six accepted published semialgebraic inputs. The same constants work
for a fixed ordinary slice map and for a uniformly bounded family at fixed shear. -/
theorem complete_coefficient_point_volume
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) (k s D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 ≤ C₁ ∧
      (∀ (m : ℕ) (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
        (X : PointFactorInputs k m chart hm hk)
        (A : Finset (MvPolynomial (MonomialIndex k) ℝ)), A.card ≤ s →
        (∀ q ∈ A, q.totalDegree ≤ D) → PolynomialSignDetermined A X.originalWindow →
        ∀ P : ℝ, 2 ≤ P →
        (∀ p ∈ X.S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ P ^ c) →
        (∀ F ∈ X.originalWindow, coefficientEuclideanNorm F ≤ P ^ c) →
        (∀ F ∈ X.originalWindow,
          P ^ (-c) ≤ originalHaarPhysicalLeastSingularValue (activeSubgroup chart) F) →
        volume X.phaseSet ≤ ENNReal.ofReal (C₀ * P ^ C₁) * pointFactorOutput X) ∧
      (∀ (m : ℕ) (hm : 2 ≤ m) (hk : m + 1 ≤ k) (X : ShearPointFactorInputs k m hm hk)
        (A : Finset (MvPolynomial (MonomialIndex k) ℝ)), A.card ≤ s →
        (∀ q ∈ A, q.totalDegree ≤ D) → PolynomialSignDetermined A X.originalWindow →
        ∀ P : ℝ, 2 ≤ P →
        (∀ p ∈ X.S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ P ^ c) →
        (∀ F ∈ X.originalWindow, coefficientEuclideanNorm F ≤ P ^ c) →
        (∀ F ∈ X.originalWindow, P ^ (-c) ≤ originalHaarPhysicalLeastSingularValue .H3 F) →
        volume X.phaseSet ≤ ENNReal.ofReal (C₀ * P ^ C₁) *
          (volume : Measure ℝ) X.interval * shearPointFactorOutput X) := by
  obtain ⟨A₀, b, hA₀, hb, hHaar⟩ := exact_haar_window_bounds hCell hPath hHardt hQE hNash hPiece k s D c
  refine ⟨4 * (k.factorial : ℝ) ^ 4 * A₀, 4 * c + b, by positivity, by positivity, ?_, ?_⟩
  · intro m chart hm hk X A hAs hAd hAW P hP hS hnorm hpiv
    have hPn : 0 ≤ P ^ c := Real.rpow_nonneg (by linarith) _
    have hW := polynomialWindow_measurable A X.originalWindow hAW
    have hscale := power_factor (k := k) (c := c) (b := b) (A := A₀) hP
    have h := ordinary_point_factor X hW (P ^ c) hPn hS (ENNReal.ofReal (A₀ * P ^ b))
      (fun J g₀ => hHaar (activeSubgroup chart) A X.originalWindow hAs hAd hAW P hP hnorm hpiv
        J g₀ _ (by cases chart <;> simp [activeSubgroup]))
    rw [hscale] at h
    exact h
  · intro m hm hk X A hAs hAd hAW P hP hS hnorm hpiv
    have hPn : 0 ≤ P ^ c := Real.rpow_nonneg (by linarith) _
    have hW := polynomialWindow_measurable A X.originalWindow hAW
    have hscale := power_factor (k := k) (c := c) (b := b) (A := A₀) hP
    have h := shear_interval_point_factor X hW (P ^ c) hPn hS (ENNReal.ofReal (A₀ * P ^ b))
      (fun J g₀ => hHaar .H3 A X.originalWindow hAs hAd hAW P hP hnorm hpiv
        J g₀ false (by simp))
    rw [hscale] at h
    exact h

end PaperI.OrderMIncidence
