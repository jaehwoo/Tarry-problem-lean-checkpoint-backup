import WeightedEstimate
import PaperILean.FrameComparisonComposition
import PaperILean.CompleteJetTaylorTransport

/-! Paper II II272–292, with the actual cubic tensor at the base frame in the
generator estimate and the adaptive carriers in their original coordinates. -/

noncomputable section

/- Adapted from the 14 November 2026 comparison proof. Only Mat,
cubicRegularization, its positivity and normalizedCubic are needed from the
regularizer module. Selected estimates are public for the adaptive partition. -/
namespace PaperII.CubicLocalComparison

open PaperI Set Matrix
open scoped BigOperators Matrix Matrix.L2OpNorm ContDiff

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The regularization in II228, with the extra inverse factor (K^{-1}). -/
def cubicRegularization (CX C0 R K : ℝ) : ℝ :=
  K⁻¹ / (C0 * (sourceLogScale CX R)^2)

theorem cubicRegularization_pos (CX C0 R K : ℝ)
    (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) (hR : 2 ≤ R) (hK : 1 ≤ K) :
    0 < cubicRegularization CX C0 R K := by
  have hL := sourceLogScale_pos CX R hCX hR
  have hC : 0 < C0 := by linarith
  have hK' : 0 < K := by linarith
  unfold cubicRegularization
  positivity

def normalizedCubic (F : CoefficientSpace 3) (c : PhysicalSpace) (B : Mat) :
    SymmetricTensor 3 :=
  ⟨affineJetTensor F c B 3, affineJetTensor_mem_symmetricTensor F c B 3⟩

/-- Full ordered-entry norm of the actual cubic jet. -/
def cubicSize (F : CoefficientSpace 3) (c : PhysicalSpace) (B : Mat) : ℝ :=
  tensorHSNorm (normalizedCubic F c B).val

private theorem cubicSize_nonneg (F : CoefficientSpace 3) (c : PhysicalSpace) (B : Mat) :
    0 ≤ cubicSize F c B := tensorHSNorm_nonneg _

theorem cubic_size_eq_jet (F : CoefficientSpace 3) (c : PhysicalSpace) (B : Mat) :
    cubicSize F c B = jetTensorHSNorm F c B 3 := tensorHSNorm_affineJetTensor F c B 3

private theorem raw_cubic_constant (F : CoefficientSpace 3) (p q : PhysicalSpace) (B : Mat) :
    affineJetTensor F q B 3 = affineJetTensor F p B 3 := by
  ext v
  have h := phase_derivative_center_transport F 3 p (q-p) (fun i => B *ᵥ v i)
  rw [show p+(q-p) = q by abel] at h
  simpa only [affineJetTensor_apply, Nat.sub_self, zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Nat.add_zero, prependDirections] using h

private theorem cubic_size_pullback (F : CoefficientSpace 3) (c c' : PhysicalSpace) (B A : Mat) :
    cubicSize F c' (B*A) ≤ (9*‖A‖)^3 * cubicSize F c B := by
  have ha : ∀ i j, |A i j| ≤ ‖A‖ :=
    frame_entry_le_of_euclidean_bound A ‖A‖ (physicalEuclideanNorm_mulVec_le_opNorm A)
  change tensorHSNorm (affineJetTensor F c' (B*A) 3) ≤  _ * tensorHSNorm (affineJetTensor F c B 3)
  rw [raw_cubic_constant F c c' (B*A), affineJetTensor_mul_frame]
  exact tensorHSNorm_frame_bound _ A _ (norm_nonneg _) ha

private theorem min_degree_three_mixed_sum :
    Finset.Icc (2:ℕ) (3-1) = {2} := by decide

/-- At a horizontal actual critical path, only the quadratic jet changes
with the center. Its mixed term therefore carries the actual cubic size. -/
private theorem cubic_generator_bound (F : CoefficientSpace 3) (c : PhysicalSpace)
    (lam : ℝ) (hlam : 0 < lam) (B : PositiveFrame) (h : PhysicalSpace) (S : SymmetricMatrix 3)
    (hcrit : symmetricFrameEnergyHessian F c lam B S S =
      -4 * ∑ r ∈ Finset.Icc 2 (3-1), jetCenterFrameMixedTerm F c B.val h S.val r) :
    ‖S.val‖ ≤ 4*cubicSize F c B.val/Real.sqrt lam * physicalEuclideanNorm h := by
  let E := symmetricFrameEnergyHessian F c lam B S S
  let V := tensorSlotAction S.val (affineJetTensor F c B.val 2)
  let A := cubicSize F c B.val * physicalEuclideanNorm h
  have hA : 0 ≤ A := mul_nonneg (cubicSize_nonneg F c B.val) (physicalEuclideanNorm_nonneg h)
  have hnorm : tensorHSNorm V ≤ Real.sqrt E :=
    tensorSlotHSNorm_le_sqrt_hessian F c lam hlam.le B S (by decide : 2 ∈ Finset.Icc 2 3)
  have hcon :
      tensorHSNorm ((affineJetTensor F c B.val 3).curryLeft h) ≤ A :=
    by simpa only [A,cubicSize,normalizedCubic,mul_comm] using
      tensorHSNorm_curryLeft_le (affineJetTensor F c B.val 3) h
  have hmix : |tensorHSInner ((affineJetTensor F c B.val 3).curryLeft h) V| ≤
      A * Real.sqrt E :=
    (abs_tensorHSInner_le _ _).trans
      (mul_le_mul hcon hnorm (tensorHSNorm_nonneg _) hA)
  have he : E = -4 * tensorHSInner ((affineJetTensor F c B.val 3).curryLeft h) V := by
    rw [min_degree_three_mixed_sum, Finset.sum_singleton] at hcrit
    exact hcrit
  have hn := neg_le_abs (tensorHSInner ((affineJetTensor F c B.val 3).curryLeft h) V)
  have hupper : E ≤ 4*A*Real.sqrt E := by linarith only [he, hmix, hn]
  have hsum : 0 ≤ ∑ r ∈ Finset.Icc (2:ℕ) 3,
      (tensorHSNorm (tensorSlotAction S.val (affineJetTensor F c B.val r)))^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh := symmetricFrameEnergyHessian_ge F c lam hlam.le B S
  have hlower : 8*lam*(matrixFullHSNorm S.val)^2 ≤ E := by
    change _ ≤ symmetricFrameEnergyHessian F c lam B S S
    linarith only [hh, hsum]
  have hS := scalar_generator_bound hlam hA (matrixFullHSNorm_nonneg S.val) hlower hupper
  apply (matrix_opNorm_le_fullHS _).trans
  calc
    _ ≤ 4*A/Real.sqrt lam := hS
    _ = _ := by unfold A; ring

/-- Cubic bootstrap for a relative frame and its actual inverse. Both
derivatives contain one copy of the unknown relative frame and four powers
of the relative norm in the generator bound. -/
private theorem cubic_relative_bootstrap (A : ℝ → Mat) (q : ℝ) (hq : 0 ≤ q)
    (hsmall : q ≤ 1/8) (hinit : A 0 = 1)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (A t))
    (hgen : ∀ t ∈ Icc (0:ℝ) 1, ∃ S : Mat, HasDerivAt A (A t*S) t ∧
      ‖S‖ ≤ (q/8)*‖A t‖^3*‖(A t)⁻¹‖) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ 2 ∧ ‖(A t)⁻¹‖ ≤ 2 ∧ ‖A t-1‖ ≤ 4*q*t := by
  let f : ℝ → Mat × Mat := fun t => (A t,(A t)⁻¹)
  let f' : ℝ → Mat × Mat := fun t => (deriv A t,deriv (fun v => (A v)⁻¹) t)
  have hdiff : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    obtain ⟨S,hS,_⟩ := hgen t ht
    exact hS.differentiableAt.hasDerivAt.prodMk
      (hasDerivAt_inverse_horizontal hS (hu t ht)).differentiableAt.hasDerivAt
  have h1 : ‖f 0‖ ≤ 1 := by simp [f,hinit]
  have hb : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ 2 → ‖f' t‖ ≤ 4*q := by
    intro t ht hn
    obtain ⟨S,hS,hs⟩ := hgen t ht
    have hI := hasDerivAt_inverse_horizontal hS (hu t ht)
    have hN : ‖A t‖ ≤ 2 ∧ ‖(A t)⁻¹‖ ≤ 2 := by
      simpa only [f,Prod.norm_def,max_le_iff] using hn
    have hqp : 0 ≤ q/8 := by positivity
    have hs' : ‖S‖ ≤ 2*q := by
      refine hs.trans ?_
      calc
        _ ≤ (q/8)*(2:ℝ)^3*2 := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN.1 3) hqp)
          hN.2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    change max ‖deriv A t‖ ‖deriv (fun v => (A v)⁻¹) t‖ ≤ 4*q
    rw [hS.deriv,hI.deriv,neg_mul,norm_neg]
    apply max_le
    · exact (norm_mul_le _ _).trans
        ((mul_le_mul hN.1 hs' (norm_nonneg _) (by positivity)).trans_eq (by ring))
    · exact (norm_mul_le _ _).trans
        ((mul_le_mul hs' hN.2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  intro t ht
  obtain ⟨hN,hClose⟩ := norm_bootstrap_Icc f f' q hq hsmall h1 hdiff hb t ht
  have hN' : ‖A t‖ ≤ 7/4 ∧ ‖(A t)⁻¹‖ ≤ 7/4 := by
    simpa only [f, Prod.norm_def, max_le_iff] using hN
  have hC : ‖A t-1‖ ≤ 4*q*t ∧ ‖(A t)⁻¹-1‖ ≤ 4*q*t := by
    simpa only [f,hinit,inv_one,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] using hClose
  exact ⟨hN'.1.trans (by norm_num),hN'.2.trans (by norm_num),hC.1⟩

def localComparisonConstant : ℝ := 1/186624

/-- Part (i), in a free positive regularization and threshold. The physical
displacement, actual minimizers and relative inverse are the original data. -/
theorem cubic_minimizer_comparison (F : CoefficientSpace 3) (c c' : PhysicalSpace)
    (lam eta : ℝ) (hlam : 0 < lam) (heta : 0 < eta) (B₀ : PositiveFrame)
    (hmin : ∀ D : PositiveFrame, FrameEnergy F c lam B₀.val ≤ FrameEnergy F c lam D.val)
    (hsmall : physicalEuclideanNorm (B₀.val⁻¹ *ᵥ (c'-c)) ≤
      localComparisonConstant*Real.sqrt lam/(eta+cubicSize F c B₀.val)) :
    ∃ B' : PositiveFrame,
      (∀ D : PositiveFrame, FrameEnergy F c' lam B'.val ≤ FrameEnergy F c' lam D.val) ∧
      ‖B₀.val⁻¹*B'.val‖ ≤ 2 ∧ ‖(B₀.val⁻¹*B'.val)⁻¹‖ ≤ 2 ∧
      ‖B₀.val⁻¹*B'.val-1‖ ≤
        93312*cubicSize F c B₀.val/Real.sqrt lam * physicalEuclideanNorm (B₀.val⁻¹ *ᵥ (c'-c)) := by
  let u : PhysicalSpace := B₀.val⁻¹ *ᵥ (c'-c)
  let m := cubicSize F c B₀.val
  let q := 23328*m/Real.sqrt lam * physicalEuclideanNorm u
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hm : 0 ≤ m := cubicSize_nonneg _ _ _
  have hsum : 0 < eta+m := by positivity
  have hq : 0 ≤ q := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hm) hsqrt.le) (physicalEuclideanNorm_nonneg _)
  have hqsmall : q ≤ 1/8 := by
    calc
      q ≤ 23328*m/Real.sqrt lam * (localComparisonConstant*Real.sqrt lam/(eta+m)) :=
        mul_le_mul_of_nonneg_left hsmall (div_nonneg (mul_nonneg (by norm_num) hm) hsqrt.le)
      _ = (1/8:ℝ) * (m/(eta+m)) := by
        unfold localComparisonConstant
        field_simp; ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ((div_le_one hsum).mpr (by linarith))
          (show 0 ≤ (1:ℝ)/8 by norm_num)
  let cp : ℝ → PhysicalSpace := fun t => c+t • (c'-c)
  have hcp (t : ℝ) : HasDerivAt cp (c'-c) t := by
    simpa [cp] using ((hasDerivAt_id t).smul_const (c'-c)).const_add c
  have hc₀ : cp 0 = c := by simp [cp]
  have hc₁ : cp 1 = c' := by simp [cp]
  obtain ⟨a,b,ha,hb,_,B,hB₀,_,hB⟩ := exists_horizontal_minimizingFrame_with_criticality F cp
    isOpen_univ (subset_univ _) ((show ContDiff ℝ ∞ cp from
      contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn) lam hlam B₀
    (by simpa only [hc₀] using hmin)
  have hInside {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t ∈ Ioo a b :=
    ⟨lt_of_lt_of_le ha ht.1,lt_of_le_of_lt ht.2 hb⟩
  let A : ℝ → Mat := fun t => B₀.val⁻¹ * B t
  have hA₀ : A 0 = 1 := by
    rw [show A 0 = B₀.val⁻¹ * B 0 from rfl,hB₀]
    exact relativeFrame_initial B₀
  have hunit (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : IsUnit (A t) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [show A t = B₀.val⁻¹ * B t from rfl, Matrix.det_mul, Matrix.det_nonsing_inv]
    simpa only [Ring.inverse_eq_inv] using
      (isUnit_iff_ne_zero.mpr B₀.property.ne').inv.mul
      (isUnit_iff_ne_zero.mpr (hB t (hInside ht)).1.ne')
  have hBu : B₀.val *ᵥ u = c'-c := by
    rw [show u = B₀.val⁻¹ *ᵥ (c'-c) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr B₀.property.ne'),Matrix.one_mulVec]
  have hBA (t : ℝ) : B₀.val * A t = B t := by
    rw [show A t = B₀.val⁻¹ * B t from rfl, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr B₀.property.ne'),Matrix.one_mul]
  have hgen (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ S : Mat, HasDerivAt A (A t*S) t ∧ ‖S‖ ≤ (q/8)*‖A t‖^3*‖(A t)⁻¹‖ := by
    obtain ⟨hpos,_,S,hS,hcrit⟩ := hB t (hInside ht)
    refine ⟨S.val,hasDerivAt_relativeFrame B₀ hS,?_⟩
    have hv : (B t)⁻¹ *ᵥ deriv cp t = (A t)⁻¹ *ᵥ u := by
      rw [(hcp t).deriv,← hBu]
      exact relativeFrame_normalized_velocity B₀ ⟨B t,hpos⟩ u
    have hCt : 0 ≤ cubicSize F (cp t) (B t) := cubicSize_nonneg _ _ _
    have htens : cubicSize F (cp t) (B t) ≤ (9*‖A t‖)^3*m := by
      rw [← hBA t]
      exact cubic_size_pullback F c (cp t) B₀.val (A t)
    calc
      ‖S.val‖ ≤ 4*cubicSize F (cp t) (B t)/Real.sqrt lam *
          physicalEuclideanNorm ((B t)⁻¹ *ᵥ deriv cp t) :=
        cubic_generator_bound F (cp t) lam hlam ⟨B t,hpos⟩ _ S hcrit
      _ = 4*cubicSize F (cp t) (B t)/Real.sqrt lam * physicalEuclideanNorm ((A t)⁻¹ *ᵥ u) := by
        rw [hv]
      _ ≤ 4*((9*‖A t‖)^3*m)/Real.sqrt lam * (‖(A t)⁻¹‖ * physicalEuclideanNorm u) := by
        apply mul_le_mul _ (physicalEuclideanNorm_mulVec_le_opNorm _ _)
          (physicalEuclideanNorm_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htens (by norm_num)) hsqrt.le
      _ = _ := by unfold q; ring
  have hOne : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨hNorm,hInv,hClose⟩ := cubic_relative_bootstrap A q hq hqsmall hA₀ hunit hgen 1 hOne
  obtain ⟨hpos,hmin',_⟩ := hB 1 (hInside hOne)
  refine ⟨⟨B 1,hpos⟩,by simpa only [hc₁] using hmin',hNorm,hInv,?_⟩
  exact hClose.trans_eq (by unfold q m u; ring)


/-- The adaptive carrier radius in II286. -/
def adaptiveRadius (F : CoefficientSpace 3) (c : PhysicalSpace) (B : PositiveFrame)
    (cstar lam eta : ℝ) : ℝ :=
  cstar * Real.sqrt lam / (eta + cubicSize F c B.val)

private theorem adaptiveRadius_pos (F : CoefficientSpace 3) (c : PhysicalSpace) (B : PositiveFrame)
    {cstar lam eta : ℝ} (hstar : 0 < cstar) (hlam : 0 < lam) (heta : 0 < eta) :
    0 < adaptiveRadius F c B cstar lam eta := by
  have hS := cubicSize_nonneg F c B.val
  unfold adaptiveRadius
  positivity

private theorem frame_factor (B D : PositiveFrame) : B.val * (B.val⁻¹*D.val) = D.val := by
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr B.property.ne'),Matrix.one_mul]

private theorem cubic_sizes_comparable (F : CoefficientSpace 3) (c c' : PhysicalSpace)
    (B D : PositiveFrame) (h : ‖B.val⁻¹*D.val‖ ≤ 2) (hi : ‖(B.val⁻¹*D.val)⁻¹‖ ≤ 2) :
    cubicSize F c' D.val ≤ 5832 * cubicSize F c B.val ∧
    cubicSize F c B.val ≤ 5832 * cubicSize F c' D.val := by
  constructor
  · have hsize := cubic_size_pullback F c c' B.val (B.val⁻¹*D.val)
    rw [frame_factor B D] at hsize
    refine hsize.trans (mul_le_mul_of_nonneg_right ?_ (cubicSize_nonneg _ _ _))
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h (by norm_num)) 3).trans_eq
      (by norm_num)
  · have hi' : ‖D.val⁻¹*B.val‖ ≤ 2 := by rwa [← relativeFrame_inverse B D]
    have hsize := cubic_size_pullback F c' c D.val (D.val⁻¹*B.val)
    rw [frame_factor D B] at hsize
    refine hsize.trans (mul_le_mul_of_nonneg_right ?_ (cubicSize_nonneg _ _ _))
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi' (by norm_num)) 3).trans_eq
      (by norm_num)

theorem radius_comparison (F : CoefficientSpace 3) (c c' : PhysicalSpace)
    (B D : PositiveFrame) {cs lam eta : ℝ} (hcs : 0 < cs) (hlam : 0 < lam) (heta : 0 < eta)
    (h : ‖B.val⁻¹*D.val‖ ≤ 2) (hi : ‖(B.val⁻¹*D.val)⁻¹‖ ≤ 2) :
    adaptiveRadius F c' D cs lam eta ≤ 5832 * adaptiveRadius F c B cs lam eta ∧
    adaptiveRadius F c B cs lam eta ≤ 5832 * adaptiveRadius F c' D cs lam eta := by
  obtain ⟨h₂,h₁⟩ := cubic_sizes_comparable F c c' B D h hi
  let m := eta+cubicSize F c B.val
  let n := eta+cubicSize F c' D.val
  have hm : 0 < m := add_pos_of_pos_of_nonneg heta (cubicSize_nonneg _ _ _)
  have hn : 0 < n := add_pos_of_pos_of_nonneg heta (cubicSize_nonneg _ _ _)
  have hmn : m ≤ 5832*n := by dsimp [m,n]; linarith [heta.le]
  have hnm : n ≤ 5832*m := by dsimp [m,n]; linarith [heta.le]
  let a := cs*Real.sqrt lam
  have ha : 0 ≤ a := by positivity
  change a/n ≤ 5832*(a/m) ∧ a/m ≤ 5832*(a/n)
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hn hm).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hmn ha]
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hm hn).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hnm ha]

private theorem scale_matrix_inverse (B : PositiveFrame) (r : ℝ) (hr : r ≠ 0) :
    (r • B.val)⁻¹ = r⁻¹ • B.val⁻¹ := by
  let k : ℝˣ := Units.mk0 r hr
  exact Matrix.inv_smul' (A := B.val) k (isUnit_iff_ne_zero.mpr B.property.ne')

private theorem scaled_frame_norm (B D : PositiveFrame) (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) :
    ‖(r • B.val)⁻¹*(s • D.val)‖ = (s/r)*‖B.val⁻¹*D.val‖ := by
  rw [scale_matrix_inverse B r hr.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_eq_mul_inv,mul_comm r⁻¹ s]

/-- Compare the actual scaled-carrier matrices when fixed closed dilates
intersect. The conclusion includes touching boundaries, hence applies
to the open dilates used by the covering argument. -/
theorem adaptive_intersection (F : CoefficientSpace 3) (c c' : PhysicalSpace)
    (lam eta cs D : ℝ) (hlam : 0 < lam) (heta : 0 < eta) (hcs : 0 < cs) (hD : 1 ≤ D)
    (hDs : D*cs ≤ localComparisonConstant)
    (B B' : PositiveFrame)
    (hB : ∀ U : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam U.val)
    (hB' : ∀ U : PositiveFrame, FrameEnergy F c' lam B'.val ≤ FrameEnergy F c' lam U.val)
    (x : PhysicalSpace) (hx : x ∈ frameClosedBall c (D*adaptiveRadius F c B cs lam eta) B.val)
    (hx' : x ∈ frameClosedBall c' (D*adaptiveRadius F c' B' cs lam eta) B'.val) :
    let r := adaptiveRadius F c B cs lam eta
    let s := adaptiveRadius F c' B' cs lam eta
    ‖(r • B.val)⁻¹*(s • B'.val)‖ ≤ 4*(5832:ℝ)^2 ∧
    ‖(s • B'.val)⁻¹*(r • B.val)‖ ≤ 4*(5832:ℝ)^2 := by
  let r := adaptiveRadius F c B cs lam eta
  let s := adaptiveRadius F c' B' cs lam eta
  have hr : 0 < r := adaptiveRadius_pos F c B hcs hlam heta
  have hs : 0 < s := adaptiveRadius_pos F c' B' hcs hlam heta
  have hD₀ : 0 ≤ D := by linarith
  have hSmall (z : PhysicalSpace) (U : PositiveFrame) :
      D*adaptiveRadius F z U cs lam eta ≤
        localComparisonConstant*Real.sqrt lam/(eta+cubicSize F z U.val) := by
    unfold adaptiveRadius
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDs (Real.sqrt_nonneg _))
      (add_nonneg heta.le (cubicSize_nonneg _ _ _))
  have hL := frameClosedBall_normalized_displacement c (D*r) B hx
  have hR := frameClosedBall_normalized_displacement c' (D*s) B' hx'
  rw [abs_of_nonneg (mul_nonneg hD₀ hr.le)] at hL
  rw [abs_of_nonneg (mul_nonneg hD₀ hs.le)] at hR
  obtain ⟨U,hU,hL1,hL2,_⟩ := cubic_minimizer_comparison F c x lam eta hlam heta B hB
    (hL.trans (hSmall c B))
  obtain ⟨V,hV,hR1,hR2,_⟩ := cubic_minimizer_comparison F c' x lam eta hlam heta B' hB'
    (hR.trans (hSmall c' B'))
  have hGram := FrameEnergy_minimizers_same_gram F x lam hlam U V hU hV
  have hC := relativeFrame_comparison_of_same_gram B B' U V hGram 2 2 hL1 hR2
  have hC' := relativeFrame_comparison_of_same_gram B' B V U hGram.symm 2 2 hR1 hL2
  obtain ⟨O,hO,_,hVeq⟩ := (same_gram_iff_right_specialOrthogonal U V).mp hGram
  have hEqual : adaptiveRadius F x U cs lam eta = adaptiveRadius F x V cs lam eta := by
    unfold adaptiveRadius
    rw [hVeq,cubic_size_eq_jet,cubic_size_eq_jet,jetTensorHSNorm_right_orthogonal F x U.val O hO]
  have h1 := radius_comparison F c x B U hcs hlam heta hL1 hL2
  have h2 := radius_comparison F c' x B' V hcs hlam heta hR1 hR2
  have hrs : s ≤ (5832:ℝ)^2*r := by
    calc
      s ≤ 5832 * adaptiveRadius F x V cs lam eta := h2.2
      _ = 5832 * adaptiveRadius F x U cs lam eta := by rw [hEqual]
      _ ≤ 5832 * (5832*r) := mul_le_mul_of_nonneg_left h1.1 (by norm_num)
      _ = _ := by ring
  have hsr : r ≤ (5832:ℝ)^2*s := by
    calc
      r ≤ 5832 * adaptiveRadius F x U cs lam eta := h1.2
      _ = 5832 * adaptiveRadius F x V cs lam eta := by rw [hEqual]
      _ ≤ 5832 * (5832*s) := mul_le_mul_of_nonneg_left h2.1 (by norm_num)
      _ = _ := by ring
  change ‖(r • B.val)⁻¹*(s • B'.val)‖ ≤ _ ∧ ‖(s • B'.val)⁻¹*(r • B.val)‖ ≤ _
  rw [scaled_frame_norm B B' r s hr hs.le,scaled_frame_norm B' B s r hs hr.le]
  refine ⟨?_,?_⟩
  · exact (mul_le_mul ((div_le_iff₀ hr).2 hrs) hC (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  · exact (mul_le_mul ((div_le_iff₀ hs).2 hsr) hC' (norm_nonneg _) (by positivity)).trans_eq
      (by ring)


/-- The threshold η in II228. -/
def cubicThreshold (K : ℝ) : ℝ := K ^ (-(1/3):ℝ)

theorem cubicThreshold_pos (K : ℝ) (hK : 1 ≤ K) :
    0 < cubicThreshold K := by
  exact Real.rpow_pos_of_pos (by linarith) _

theorem sqrt_lambda_over_threshold (CX C0 R K : ℝ)
    (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) (hR : 2 ≤ R) (hK : 1 ≤ K) :
    Real.sqrt (cubicRegularization CX C0 R K)/cubicThreshold K ≤ K ^ (-(1/6):ℝ) := by
  have hK₀ : 0 < K := by linarith
  have hL := sourceLogScale_pos CX R hCX hR
  have hp : (4:ℝ) ≤ CX*R := by
    have hM := mul_le_mul hCX hR (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ CX)
    norm_num at hM
    exact hM
  have hL₁ : 3/4 ≤ sourceLogScale CX R := by
    have h₄ : (3:ℝ)/4 ≤ Real.log 4 := by
      norm_num at ⊢
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4)
      norm_num at h
      linarith
    exact h₄.trans (Real.log_le_log (by norm_num) hp)
  have hC₀ : 0 < C0 := by linarith
  have hDen : 1 < C0 * (sourceLogScale CX R)^2 := by
    have hLsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hL₁ 2
    have hh := mul_le_mul hC0 hLsq (by norm_num : (0:ℝ) ≤ (3/4)^2) hC₀.le
    exact (by norm_num : (1:ℝ) < 2*(3/4)^2).trans_le hh
  have hDen' : 1 < Real.sqrt (C0*(sourceLogScale CX R)^2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hDen
  have hN : Real.sqrt (K⁻¹) = cubicThreshold K * K ^ (-(1/6):ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one K,
      ← Real.rpow_mul hK₀.le, cubicThreshold, ← Real.rpow_add hK₀]
    congr 1
    norm_num
  have hη := cubicThreshold_pos K hK
  unfold cubicRegularization
  rw [Real.sqrt_div (by positivity), div_le_iff₀ hη,
    div_le_iff₀ (zero_lt_one.trans hDen'), hN]
  calc
    _ = K ^ (-(1/6):ℝ) * cubicThreshold K := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hDen'.le

private theorem scaled_sqrt_lambda_over_threshold (CX C0 R K C : ℝ)
    (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) (hR : 2 ≤ R) (hC : 1 ≤ C)
    (hK : (2*C)^6 ≤ K) :
    C*Real.sqrt (cubicRegularization CX C0 R K)/cubicThreshold K < 1 := by
  have hbase : 1 ≤ 2*C := by linarith
  have hpositive : 0 < 2*C := zero_lt_one.trans_le hbase
  have hK' : 1 ≤ K := (one_le_pow₀ hbase (n := 6)).trans hK
  have hpow : K ^ (-(1/6):ℝ) ≤ ((2*C)^6) ^ (-(1/6):ℝ) := by
    exact Real.rpow_le_rpow_of_nonpos (pow_pos hpositive _) hK (by norm_num)
  rw [← Real.rpow_natCast (2*C) 6, ← Real.rpow_mul hpositive.le] at hpow
  have hexp : ((6:ℕ):ℝ) * (-(1/6):ℝ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one] at hpow
  have hhalf : C*(2*C)⁻¹ = 1/2 := by field_simp; ring
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((sqrt_lambda_over_threshold CX C0 R K hCX hC0 hR hK').trans hpow)
    (zero_le_one.trans hC)).trans_lt (by rw [hhalf]; norm_num)

theorem source_radius_bounds (F : CoefficientSpace 3) (c : PhysicalSpace)
    (B : PositiveFrame) (cs eta lam M : ℝ)
    (hcs : 0 < cs) (heta : 0 < eta) (heta' : eta ≤ 1) (hC : cubicSize F c B.val ≤ M) :
    (cs/(1+M))*Real.sqrt lam ≤ adaptiveRadius F c B cs lam eta ∧
    adaptiveRadius F c B cs lam eta ≤ cs*Real.sqrt lam/eta := by
  have hC₀ := cubicSize_nonneg F c B.val
  have hden : 0 < eta+cubicSize F c B.val := add_pos_of_pos_of_nonneg heta hC₀
  have hbase : 0 ≤ cs*Real.sqrt lam := by positivity
  unfold adaptiveRadius
  refine ⟨?_,?_⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left hbase hden (add_le_add heta' hC)
  · exact div_le_div_of_nonneg_left hbase heta (le_add_of_nonneg_right hC₀)

/-- The logarithmic bound may depend on the fixed center set, and increasing
the source's fixed K₀ gives a dimension-only upper bound for the cubic jet. -/
theorem cubic_size_le_twenty_at_large_K (F : CoefficientSpace 3) (c : PhysicalSpace)
    (B : PositiveFrame) (CX C0 R K A : ℝ) (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0)
    (hR : 2 ≤ R) (hK : 1 ≤ K) (hA : 0 < A)
    (hlarge : 6*A/(C0*sourceLogScale CX 2) ≤ K)
    (hmin : ∀ U : PositiveFrame, FrameEnergy F c (cubicRegularization CX C0 R K) B.val ≤
      FrameEnergy F c (cubicRegularization CX C0 R K) U.val)
    (hlog : ∀ i : Fin 3,
      |Real.log ((frame_rightGram_posDef B).isHermitian.eigenvalues i)| ≤ A*sourceLogScale CX R) :
    cubicSize F c B.val ≤ 20 := by
  let lam := cubicRegularization CX C0 R K
  have hlam := cubicRegularization_pos CX C0 R K hCX hC0 hR hK
  have hKp : 0 < K := by linarith
  have htrace := sourceMatrix_abs_trace_log_le_of_eigenvalue_bounds _
    (frame_rightGram_posDef B) _ hlog
  have hw := minimizing_weightedJet_square_le_of_trace_log F c lam hlam.le B hmin _ htrace
  have hscale : lam * sourceLogScale CX R ≤ K⁻¹*(C0*sourceLogScale CX 2)⁻¹ := by
    have hid : lam = K⁻¹ * sourceRegularization CX C0 R := by
      change cubicRegularization CX C0 R K = _
      rw [cubicRegularization, sourceRegularization, div_eq_mul_inv]
    rw [hid, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sourceRegularization_scale_bound CX C0 hCX hC0 R hR)
      (inv_nonneg.mpr hKp.le)
  have hprod : 6*A*(K⁻¹*(C0*sourceLogScale CX 2)⁻¹) ≤ 1 := by
    calc
      _ = (6*A/(C0*sourceLogScale CX 2))/K := by ring
      _ ≤ _ := (div_le_one hKp).mpr hlarge
  have hsmall := (mul_le_mul_of_nonneg_left hscale (show 0 ≤ 6*A by positivity)).trans hprod
  have hw₄ := hw.trans (show _ ≤ (4:ℝ) by linarith only [hsmall])
  have hsum := jet_sum_le_of_weighted_square_bound F c B.val 4 (by norm_num) hw₄
  rw [cubic_size_eq_jet]
  exact (Finset.single_le_sum (fun i _ => jetTensorHSNorm_nonneg F c B.val i)
    (by decide : 3 ∈ Finset.Icc 2 3)).trans (hsum.trans_eq (by norm_num))

/-- Paper II II272–292. Both nearby representations and the intersecting
adaptive carriers concern the actual cubic minimizing ellipsoids. -/
theorem cubic_dependent_local_comparison (D : ℝ) (hD : 1 ≤ D)
    (cstar : ℝ) (hcs : 0 < cstar) (hcsSmall : cstar ≤ localComparisonConstant/D) :
    ∃ ccmp C : ℝ, 0 < ccmp ∧ 0 < C ∧
      ∀ (X : Set PhysicalSpace), Bornology.IsBounded X →
      ∀ (CX C0 : ℝ), 2 ≤ CX → 2 ≤ C0 → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∀ (R K : ℝ), 2 ≤ R → K₀ ≤ K → ∀ F : CoefficientSpace 3,
        coefficientEuclideanNorm F ≤ 2*R → ∀ c ∈ X, ∀ B : PositiveFrame,
        let lam := cubicRegularization CX C0 R K
        let η := cubicThreshold K
        let ρ := adaptiveRadius F c B cstar lam η
        (∀ U : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam U.val) →
        (∀ c' : PhysicalSpace, physicalEuclideanNorm (B.val⁻¹ *ᵥ (c'-c)) ≤
          ccmp*Real.sqrt lam/(η+cubicSize F c B.val) →
          ∃ B' : PositiveFrame,
            (∀ U : PositiveFrame, FrameEnergy F c' lam B'.val ≤ FrameEnergy F c' lam U.val) ∧
            ‖B.val⁻¹*B'.val‖ ≤ 2 ∧ ‖(B.val⁻¹*B'.val)⁻¹‖ ≤ 2 ∧
            ‖B.val⁻¹*B'.val-1‖ ≤
              C*cubicSize F c B.val/Real.sqrt lam * physicalEuclideanNorm (B.val⁻¹ *ᵥ (c'-c))) ∧
        (ccmp*Real.sqrt lam ≤ ρ ∧ ρ ≤ C*Real.sqrt lam/η ∧ C*Real.sqrt lam/η < 1) ∧
        (∀ c' ∈ X, ∀ B' : PositiveFrame,
          let ρ' := adaptiveRadius F c' B' cstar lam η
          (∀ U : PositiveFrame, FrameEnergy F c' lam B'.val ≤ FrameEnergy F c' lam U.val) →
          ∀ x ∈ frameClosedBall c (D*ρ) B.val, x ∈ frameClosedBall c' (D*ρ') B'.val →
            ‖(ρ • B.val)⁻¹*(ρ' • B'.val)‖ ≤ C ∧
            ‖(ρ' • B'.val)⁻¹*(ρ • B.val)‖ ≤ C) := by
  have hc : 0 < localComparisonConstant := by norm_num [localComparisonConstant]
  have hcs_bound : localComparisonConstant ≤ 1 := by norm_num [localComparisonConstant]
  have hD₀ : 0 < D := by linarith
  have hcs' : cstar ≤ 1 := hcsSmall.trans ((div_le_one hD₀).mpr (hcs_bound.trans hD))
  have hDs : D*cstar ≤ localComparisonConstant := by
    simpa only [mul_comm] using (le_div_iff₀ hD₀).mp hcsSmall
  let ccmp := min localComparisonConstant (cstar/(1+20))
  let C : ℝ := 4*(5832:ℝ)^2
  have hC : 1 ≤ C := by norm_num [C]
  have hClarge : (93312:ℝ) ≤ C := by norm_num [C]
  refine ⟨ccmp,C,lt_min hc (by positivity),zero_lt_one.trans_le hC,?_⟩
  intro X hX CX C0 hCX hC0
  obtain ⟨A,hA,hlog⟩ := minimizing_log_eigenvalues_bound 3 X hX CX hCX
  let K₀ := max ((2*C)^6) (6*A/(C0*sourceLogScale CX 2))
  have hsmallK : (2*C)^6 ≤ K₀ := le_max_left _ _
  have hlargeK : 6*A/(C0*sourceLogScale CX 2) ≤ K₀ := le_max_right _ _
  have hK₀ : 1 ≤ K₀ := (one_le_pow₀ (by linarith : 1 ≤ 2*C)).trans hsmallK
  refine ⟨K₀,hK₀,?_⟩
  intro R K hR hK' F hF c hcX B lam η ρ hmin
  have hK : 1 ≤ K := hK₀.trans hK'
  have hlam : 0 < lam := cubicRegularization_pos CX C0 R K hCX hC0 hR hK
  have hη : 0 < η := cubicThreshold_pos K hK
  have hη' : η ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num : -(1/3:ℝ) ≤ 0)
  have hCubic : cubicSize F c B.val ≤ 20 :=
    cubic_size_le_twenty_at_large_K F c B CX C0 R K A hCX hC0 hR hK hA (hlargeK.trans hK')
      hmin (hlog R hR F hF c hcX lam hlam.le B hmin)
  refine ⟨?_,?_,?_⟩
  · intro c' hclose
    have hcomp : ccmp*Real.sqrt lam/(η+cubicSize F c B.val) ≤
        localComparisonConstant*Real.sqrt lam/(η+cubicSize F c B.val) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
        (add_nonneg hη.le (cubicSize_nonneg _ _ _))
    obtain ⟨B',hmin',hFwd,hBack,hClose⟩ :=
      cubic_minimizer_comparison F c c' lam η hlam hη B hmin (hclose.trans hcomp)
    refine ⟨B',hmin',hFwd,hBack,hClose.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hClarge (cubicSize_nonneg _ _ _)) (Real.sqrt_nonneg _))
      (physicalEuclideanNorm_nonneg _)
  · obtain ⟨hlo,hup⟩ := source_radius_bounds F c B cstar η lam 20 hcs hη hη' hCubic
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans hlo,
      hup.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcs'.trans hC) (Real.sqrt_nonneg _)) hη.le),
      scaled_sqrt_lambda_over_threshold CX C0 R K C hCX hC0 hR hC (hsmallK.trans hK')⟩
  · intro c' _ B' ρ' hmin' x hx hx'
    exact adaptive_intersection F c c' lam η cstar D hlam hη hcs hD hDs B B' hmin hmin' x hx hx'

end PaperII.CubicLocalComparison
