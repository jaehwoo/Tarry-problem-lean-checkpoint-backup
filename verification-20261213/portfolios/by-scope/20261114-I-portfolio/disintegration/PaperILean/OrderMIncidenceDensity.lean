import PaperILean.OrderMIncidence

/-! The two densities in the literal order-m parent coordinates. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers

def rowScaling (chart : Chart) (m : ℕ) : FrameSpace →L[ℝ] FrameSpace :=
  ContinuousLinearMap.pi (fun i => rawRowFactor chart m i • ContinuousLinearMap.proj i)

@[simp] theorem rowScaling_apply (chart : Chart) (m : ℕ) (v : FrameSpace) (i : Fin 4) :
    rowScaling chart m v i = rawRowFactor chart m i * v i := rfl

theorem det_rowScaling (chart : Chart) (m : ℕ) :
    (rowScaling chart m).det = (if chart = .null then 2 else 1) * ((m - 1).factorial : ℝ) ^ 4 := by
  let M := Matrix.diagonal (rawRowFactor chart m)
  have hm : LinearMap.toMatrix' (rowScaling chart m).toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change rawRowFactor chart m i * (if i = j then 1 else 0) = M i j
    by_cases h : i = j <;> simp [M, Matrix.diagonal_apply, h]
  change LinearMap.det (rowScaling chart m).toLinearMap = _
  rw [← LinearMap.det_toMatrix', hm, Matrix.det_diagonal, rawRowFactor_prod]

def rawTransverse {k : ℕ} (chart : Chart) (m : ℕ) (J : CoefficientSpace k) :
    FrameSpace → FrameSpace :=
  fun q => parentRows chart m (originalUpperCoefficientPullback J (body chart q))

theorem rawTransverse_eq {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (J : CoefficientSpace k) :
    rawTransverse chart m J =
      rowScaling chart m ∘ transverse chart (rowIndex chart hm hk) J := by
  funext q i
  rw [rawTransverse, parentRows_coeff chart hm hk, Function.comp_apply, rowScaling_apply,
    transverse, splitCoefficients_normal]

theorem det_rawTransverse {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (p : Parameters (rowIndex chart hm hk)) :
    (ordinaryJacobian (rawTransverse chart m (zeroNormal _ p.1.1)) 0).det =
      ((if chart = .null then 2 else 1) * ((m - 1).factorial : ℝ) ^ 4) *
        (fderiv ℝ (squareIncidence chart (rowIndex chart hm hk)) p).det := by
  let r := rowIndex chart hm hk
  let J := zeroNormal r p.1.1
  let D := fderiv ℝ (rawTransverse chart m J) 0
  have hmD : LinearMap.toMatrix' D.toLinearMap = ordinaryJacobian (rawTransverse chart m J) 0 := by
    ext i j
    rw [LinearMap.toMatrix'_apply, ordinaryJacobian]
    change D (fun j' => if j' = j then 1 else 0) i = D (Pi.single j 1) i
    have hs : (fun j' : Fin 4 => if j' = j then (1 : ℝ) else 0) = Pi.single j 1 := by
      funext j'
      simp [Pi.single_apply]
    rw [hs]
  have hd : D = (rowScaling chart m).comp (fderiv ℝ (transverse chart r J) 0) := by
    dsimp only [D]
    rw [rawTransverse_eq chart hm hk]
    exact ((rowScaling chart m).hasFDerivAt.comp 0
      ((smooth_transverse chart r J).differentiable (by simp) 0).hasFDerivAt).fderiv
  change (ordinaryJacobian (rawTransverse chart m J) 0).det = _
  rw [← hmD, LinearMap.det_toMatrix', hd]
  change LinearMap.det ((rowScaling chart m).toLinearMap ∘ₗ
    (fderiv ℝ (transverse chart r J) 0).toLinearMap) = _
  rw [LinearMap.det_comp]
  change (rowScaling chart m).det * (fderiv ℝ (transverse chart r J) 0).det = _
  rw [det_rowScaling, incidence_det_eq_transverse_det]

def curvature (chart : Chart) (c : Center → ℝ) : ℝ :=
  match chart with
  | .null => NullGraphTransverseJacobian.mixedGraphDerivative c
  | .gauss => PhysicalGaussPivot.graphYY c

def weight (chart : Chart) (m : ℕ) (κ r : ℝ) : ℝ :=
  let fac : ℝ := (m - 1).factorial
  match chart with
  | .null => (2 * fac ^ 4)⁻¹ * (2 * |κ| ^ 4 * |r|)
  | .gauss => (fac ^ 4)⁻¹ * (|κ| ^ 4 * |r| ^ 2)

private theorem pullback_origin (G : Poly) : pullback (0 : FrameSpace) 0 0 G = G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
      fin_cases i <;> simp [hP, frameVariables]

/-- The ordered graph pivot read directly from its actual polynomial root equation. -/
theorem graph_curvature_identity {k m : ℕ} (chart : Chart) (hm : 2 ≤ m)
    (J : CoefficientSpace k) (c : Center → ℝ)
    (hc : ContinuousAt c 0) (hc0 : c 0 = 0) (hDc : fderiv ℝ c 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 0, originalNormalPhase J (m - 1) ![c v, v 0, v 1] = 0)
    (hκ : originalNormalPhase J m 0 ≠ 0) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv 1
        (MvPolynomial.pderiv (if chart = .null then 2 else 1)
          (originalNormalPolynomial J (m - 1)))) =
      -originalNormalPhase J m 0 * curvature chart c := by
  have horder : m - 1 + 1 = m := by omega
  cases chart
  · simp only [curvature, if_pos]
    simpa only [horder] using
      NullGraphTransverseJacobian.graph_mixed_derivative J (m - 1) c hc hc0 hDc hroot
        (by rwa [horder])
  · have hx : MvPolynomial.eval 0
        (MvPolynomial.pderiv 0 (originalNormalPolynomial J (m - 1))) = originalNormalPhase J m 0 := by
      rw [← originalNormalPolynomial_succ, horder, ← originalNormalPhase_eq_eval]
    have h := PhysicalGaussPivot.graph_yy_derivative (originalNormalPolynomial J (m - 1))
      c hc hc0 hDc (by simpa only [originalNormalPhase_eq_eval] using hroot) (by rwa [hx])
    rw [hx] at h
    have hn : Chart.gauss ≠ Chart.null := by decide
    simpa only [curvature, hn, if_false] using h

theorem min_degree_of_graph {k m : ℕ} (chart : Chart) (hm : 2 ≤ m)
    (J : CoefficientSpace k) (c : Center → ℝ)
    (hc : ContinuousAt c 0) (hc0 : c 0 = 0) (hDc : fderiv ℝ c 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 0, originalNormalPhase J (m - 1) ![c v, v 0, v 1] = 0)
    (hκ : originalNormalPhase J m 0 ≠ 0) (hcurv : curvature chart c ≠ 0) : m + 1 ≤ k := by
  by_contra! h
  let G := originalNormalPolynomial J (m - 1)
  have hdegG : G.totalDegree ≤ 1 := (originalNormalPolynomial_totalDegree J (m - 1)).trans
    (by omega)
  let i : Fin 3 := if chart = .null then 2 else 1
  have hdegP : (MvPolynomial.pderiv i G).totalDegree ≤ 0 :=
    (totalDegree_polynomialPartial_le i G).trans (by omega)
  have hp : MvPolynomial.pderiv i G = MvPolynomial.C (MvPolynomial.constantCoeff
      (MvPolynomial.pderiv i G)) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdegP)
  have hnon := mul_ne_zero (neg_ne_zero.mpr hκ) hcurv
  apply hnon
  rw [← graph_curvature_identity chart hm J c hc hc0 hDc hroot hκ]
  change MvPolynomial.eval 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv i G)) = 0
  rw [hp, MvPolynomial.pderiv_C, map_zero]

private theorem null_signed {k m : ℕ} (hm : 2 ≤ m) (J : CoefficientSpace k)
    (hrows : parentRows .null m J = 0) (c : Center → ℝ)
    (hc : ContinuousAt c 0) (hc0 : c 0 = 0) (hDc : fderiv ℝ c 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 0, originalNormalPhase J (m - 1) ![c v, v 0, v 1] = 0)
    (hκ : originalNormalPhase J m 0 ≠ 0) (hB : curvature .null c ≠ 0) :
    (ordinaryJacobian (rawTransverse .null m J) 0).det =
      -2 * (originalNormalPhase J m 0) ^ 4 * curvature .null c := by
  let G := originalNormalPolynomial J (m - 1)
  have hmix := graph_curvature_identity .null hm J c hc hc0 hDc hroot hκ
  simp only [if_pos] at hmix
  have hx : MvPolynomial.eval 0 (MvPolynomial.pderiv 0 G) = originalNormalPhase J m 0 := by
    rw [← originalNormalPolynomial_succ, show m - 1 + 1 = m by omega,
      ← originalNormalPhase_eq_eval]
  have h0 : MvPolynomial.eval 0 G = 0 := congrFun hrows 0
  have hy : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 G) = 0 := congrFun hrows 1
  have hz : MvPolynomial.eval 0 (MvPolynomial.pderiv 2 G) = 0 := congrFun hrows 2
  have hzz : MvPolynomial.eval 0 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 G)) = 0 := by
    simpa [parentRows, G] using congrFun hrows 3
  have hmixed : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 G)) ≠ 0 := by
    change MvPolynomial.eval 0
      (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (originalNormalPolynomial J (m - 1)))) ≠ 0
    rw [hmix]
    exact mul_ne_zero (neg_ne_zero.mpr hκ) hB
  have hframe : (0 : FrameSpace) ∈ normalizedFrames G 0 0 := by
    change _ = 0 ∧ _ ≠ 0 ∧ _ = 0 ∧ _ = 0 ∧ ((_ = 0 ∧ _ ≠ 0) ∨ (_ = 0 ∧ _ ≠ 0))
    simp only [pullback_origin]
    exact ⟨h0, by rwa [hx], hy, hz, Or.inr ⟨hzz, hmixed⟩⟩
  unfold rawTransverse
  change (ordinaryJacobian (fun q =>
    parentRows .null m (originalUpperCoefficientPullback J (OrderMSlice.nullSubgroup q))) 0).det = _
  rw [null_parentRows_action, NullGraphRawConstraints.bracketedRawNullConstraints_eq J m hm,
    signed_jacobian_chartII G 0 0 0 hframe, pullback_origin, hx]
  change 2 * (originalNormalPhase J m 0) ^ 3 *
    MvPolynomial.eval 0 (MvPolynomial.pderiv 1
      (MvPolynomial.pderiv 2 (originalNormalPolynomial J (m - 1)))) = _
  rw [hmix]
  ring

private theorem gauss_signed {k m : ℕ} (hm : 2 ≤ m) (J : CoefficientSpace k)
    (hrows : parentRows .gauss m J = 0) (c : Center → ℝ)
    (hc : ContinuousAt c 0) (hc0 : c 0 = 0) (hDc : fderiv ℝ c 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 0, originalNormalPhase J (m - 1) ![c v, v 0, v 1] = 0)
    (hκ : originalNormalPhase J m 0 ≠ 0) (hr : curvature .gauss c ≠ 0) :
    (ordinaryJacobian (rawTransverse .gauss m J) 0).det =
      (originalNormalPhase J m 0) ^ 4 * curvature .gauss c ^ 2 := by
  have hc0rows : GaussHTransverseJacobian.bracketedRawHConstraints J m 0 = 0 := by
    rw [GaussHTransverseJacobian.bracketedRawHConstraints_eq_coefficient_action]
    have hz : GaussHTransverseJacobian.sourceCoordinates 0 = 0 := by
      ext i
      fin_cases i <;> rfl
    change GaussHTransverseJacobian.parentRows
      (originalUpperCoefficientPullback J (GaussHTransverseJacobian.sourceCoordinates 0)) m = 0
    rw [hz, NullFiberCoordinates.coefficient_zero]
    exact hrows
  change (ordinaryJacobian (fun q => GaussHTransverseJacobian.parentRows
    (originalUpperCoefficientPullback J (GaussHTransverseJacobian.sourceCoordinates q)) m) 0).det = _
  rw [← GaussHTransverseJacobian.bracketedRawHConstraints_eq_coefficient_action]
  exact (GaussHTransverseJacobian.gauss_h_transverse_jacobian_core J m hm c hc hc0 hDc hroot
    hκ hr hc0rows).2.2.2.1

theorem parentRows_zeroNormal {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (u : FreeCoordinates (rowIndex chart hm hk)) :
    parentRows chart m (zeroNormal _ u) = 0 := by
  let r := rowIndex chart hm hk
  have hsplit : splitCoefficients r (zeroNormal r u) = (u, 0) :=
    (splitCoefficients r).apply_symm_apply _
  funext i
  rw [parentRows_coeff chart hm hk,
    ← splitCoefficients_normal r (zeroNormal r u) i, hsplit]
  simp

theorem density_det {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (p : Parameters (rowIndex chart hm hk)) (c : Center → ℝ)
    (hc : ContinuousAt c 0) (hc0 : c 0 = 0) (hDc : fderiv ℝ c 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 0,
      originalNormalPhase (zeroNormal _ p.1.1) (m - 1) ![c v, v 0, v 1] = 0)
    (hκ : originalNormalPhase (zeroNormal _ p.1.1) m 0 ≠ 0)
    (hcurv : curvature chart c ≠ 0) :
    |(fderiv ℝ (squareIncidence chart (rowIndex chart hm hk)) p).det| =
      weight chart m (originalNormalPhase (zeroNormal _ p.1.1) m 0) (curvature chart c) := by
  have hd := det_rawTransverse chart hm hk p
  have hp : (0 : ℝ) < ((m - 1).factorial : ℝ) := by positivity
  have hz := parentRows_zeroNormal chart hm hk p.1.1
  cases chart
  · rw [null_signed hm _ hz c hc hc0 hDc hroot hκ hcurv] at hd
    have ha := congrArg abs hd
    simp only [if_pos, abs_mul, abs_pow, abs_of_pos hp] at ha
    simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
    unfold weight
    apply (eq_mul_inv_iff_mul_eq₀ (show (2 * ((m - 1).factorial : ℝ) ^ 4) ≠ 0 by positivity)).2
      ((mul_comm _ _).trans ha.symm) |>.trans (mul_comm _ _)
  · rw [gauss_signed hm _ hz c hc hc0 hDc hroot hκ hcurv] at hd
    have ha := congrArg abs hd
    have hn : Chart.gauss ≠ Chart.null := by decide
    simp only [hn, if_false, one_mul, abs_mul, abs_pow, abs_of_pos hp] at ha
    unfold weight
    apply (eq_mul_inv_iff_mul_eq₀ (show ((m - 1).factorial : ℝ) ^ 4 ≠ 0 by positivity)).2
      ((mul_comm _ _).trans ha.symm) |>.trans (mul_comm _ _)

def κAt {k : ℕ} (m : ℕ) (J : CoefficientSpace k) : ℝ :=
  originalNormalPhase J m 0

def rawCurvatureAt {k : ℕ} (chart : Chart) (m : ℕ) (J : CoefficientSpace k) : ℝ :=
  MvPolynomial.eval 0 (MvPolynomial.pderiv 1
    (MvPolynomial.pderiv (if chart = .null then 2 else 1) (originalNormalPolynomial J (m - 1))))

def curvatureAt {k : ℕ} (chart : Chart) (m : ℕ) (J : CoefficientSpace k) : ℝ :=
  -rawCurvatureAt chart m J / κAt m J

theorem curvatureAt_eq_graph {k m : ℕ} (chart : Chart) (hm : 2 ≤ m)
    (J : CoefficientSpace k) (c : Center → ℝ)
    (hc : ContinuousAt c 0) (hc0 : c 0 = 0) (hDc : fderiv ℝ c 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 0, originalNormalPhase J (m - 1) ![c v, v 0, v 1] = 0)
    (hκ : κAt m J ≠ 0) : curvatureAt chart m J = curvature chart c := by
  have h : rawCurvatureAt chart m J = -κAt m J * curvature chart c :=
    graph_curvature_identity chart hm J c hc hc0 hDc hroot hκ
  rw [curvatureAt, h]
  field_simp

def coefficientWeight {k : ℕ} (chart : Chart) (m : ℕ) (J : CoefficientSpace k) : ℝ≥0∞ :=
  ENNReal.ofReal (weight chart m (κAt m J) (curvatureAt chart m J))

theorem coefficientWeight_eq_det_of_graph {k m : ℕ} (chart : Chart) (hm : 2 ≤ m)
    (hk : m + 1 ≤ k) (p : Parameters (rowIndex chart hm hk)) (c : Center → ℝ)
    (hc : ContinuousAt c 0) (hc0 : c 0 = 0) (hDc : fderiv ℝ c 0 = 0)
    (hroot : ∀ᶠ v in 𝓝 0,
      originalNormalPhase (zeroNormal _ p.1.1) (m - 1) ![c v, v 0, v 1] = 0)
    (hκ : κAt m (zeroNormal _ p.1.1) ≠ 0) (hcurv : curvature chart c ≠ 0) :
    ENNReal.ofReal |(fderiv ℝ (squareIncidence chart (rowIndex chart hm hk)) p).det| =
      coefficientWeight chart m (zeroNormal _ p.1.1) := by
  rw [coefficientWeight, curvatureAt_eq_graph chart hm _ c hc hc0 hDc hroot hκ,
    density_det chart hm hk p c hc hc0 hDc hroot hκ hcurv]
  rfl

/-- Local equal-dimensional change of variables, in product Lebesgue on monomials and endpoints. -/
theorem incidence_measure_on {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (S : Set (Parameters (rowIndex chart hm hk))) (hs : MeasurableSet S)
    (hi : Set.InjOn (incidenceMap chart (rowIndex chart hm hk)) S)
    (hgraphs : ∀ p ∈ S, ∃ c : Center → ℝ,
      ContinuousAt c 0 ∧ c 0 = 0 ∧ fderiv ℝ c 0 = 0 ∧
      (∀ᶠ v in 𝓝 0, originalNormalPhase (zeroNormal _ p.1.1) (m - 1) ![c v, v 0, v 1] = 0) ∧
      κAt m (zeroNormal _ p.1.1) ≠ 0 ∧ curvature chart c ≠ 0) :
    Measure.map (incidenceMap chart (rowIndex chart hm hk))
      ((volume.restrict S).withDensity (fun p => coefficientWeight chart m (zeroNormal _ p.1.1))) =
      volume.restrict (incidenceMap chart (rowIndex chart hm hk) '' S) := by
  let r := rowIndex chart hm hk
  letI : (volume : Measure (FreeCoordinates r × FrameSpace)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure (Parameters r)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hd : ∀ᵐ p ∂(volume.restrict S),
      ENNReal.ofReal |(fderiv ℝ (squareIncidence chart r) p).det| =
        coefficientWeight chart m (zeroNormal _ p.1.1) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    obtain ⟨c, hc, hc0, hDc, hroot, hκ, hcurv⟩ := hgraphs p hp
    exact coefficientWeight_eq_det_of_graph chart hm hk p c hc hc0 hDc hroot hκ hcurv
  have hm := (smooth_squareIncidence chart r).continuous.measurable
  have hder p : HasFDerivAt (squareIncidence chart r)
      (fderiv ℝ (squareIncidence chart r) p) p :=
    ((smooth_squareIncidence chart r).differentiable (by simp) p).hasFDerivAt
  have hi' : Set.InjOn (squareIncidence chart r) S :=
    fun _ hx _ hy hxy => hi hx hy ((splitPhysical r).injective hxy)
  have he := map_withDensity_abs_det_fderiv_eq_addHaar volume hs
    (fun p _ => (hder p).hasFDerivWithinAt) hi' hm
  rw [withDensity_congr_ae hd] at he
  let E := splitPhysicalMeasurable r
  have hcomp : E.symm ∘ squareIncidence chart r = incidenceMap chart r :=
    funext fun p => E.symm_apply_apply (incidenceMap chart r p)
  have hpres := MeasurePreserving.symm E (measurePreserving_splitPhysical r)
  have hpre : E.symm ⁻¹' (incidenceMap chart r '' S) = squareIncidence chart r '' S := by
    rw [E.preimage_symm, Set.image_image]
    rfl
  have him : MeasurableSet (incidenceMap chart r '' S) := by
    have hs' : MeasurableSet (squareIncidence chart r '' S) :=
      measurable_image_of_fderivWithin hs (fun p _ => (hder p).hasFDerivWithinAt) hi'
    have hh : E.symm '' (squareIncidence chart r '' S) = incidenceMap chart r '' S := by
      rw [Set.image_image]
      exact congrArg (fun g : Parameters r → PhysicalCoordinates k => g '' S) hcomp
    rw [← hh]
    exact E.symm.measurableSet_image.mpr hs'
  have h := congrArg (Measure.map E.symm) he
  rw [Measure.map_map E.symm.measurable hm, hcomp] at h
  rw [← hpres.map_eq, Measure.restrict_map E.symm.measurable him, hpre]
  exact h

end PaperI.OrderMIncidence
