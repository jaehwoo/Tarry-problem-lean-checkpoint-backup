import PaperILean.OriginalGaussRationalFrame
import PaperILean.CoefficientFrameBounds
import PaperILean.CommonNullOriginalScalarRoster
import PaperILean.GaussAtlasSeedSelection

/-! The bounded parent first derivatives in the original Gauss variables
come from the complete coefficient window at the actual moving frame. -/

noncomputable section
namespace PaperI.GaussWidths

open Set Filter Matrix
open scoped Topology ContDiff

def physAxis (i : Fin 3) : PhysicalSpace := Pi.single i 1
def tanY : OriginalGaussPlane := ![1,0]
def tanZ : OriginalGaussPlane := ![0,1]

def gaussBasePoint (Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane) : OriginalGaussPlane :=
  ![Y a,a 1]

/-- The parent value in the literal Gauss coordinates of the selected root. -/
def originalGaussScalar {k : ℕ} (F : CoefficientSpace k) (c Y : OriginalGaussPlane → ℝ)
    (n : ℕ) (a : OriginalGaussPlane) : ℝ :=
  originalNormalPhase F n (originalNormalLift c (gaussBasePoint Y a))

private theorem vector_two_repr (u : OriginalGaussPlane) : u = u 0 • tanY + u 1 • tanZ := by
  ext i
  fin_cases i <;> simp [tanY,tanZ]

private theorem evaluate_two (A : OriginalGaussPlane →L[ℝ] ℝ) (u : OriginalGaussPlane) :
    A u = u 0 * A tanY + u 1 * A tanZ := by
  conv_lhs => rw [vector_two_repr u]
  simp

private def baseLinear (Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane) :
    OriginalGaussPlane →L[ℝ] OriginalGaussPlane :=
  ContinuousLinearMap.pi ![fderiv ℝ Y a,ContinuousLinearMap.proj 1]

private theorem baseLinear_apply (Y : OriginalGaussPlane → ℝ) (a u : OriginalGaussPlane) :
    baseLinear Y a u = ![fderiv ℝ Y a u,u 1] := by
  ext i
  fin_cases i <;> rfl

private theorem gaussBase_hasFDerivAt (Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane)
    (hY : DifferentiableAt ℝ Y a) :
    HasFDerivAt (gaussBasePoint Y) (baseLinear Y a) a := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · exact hY.hasFDerivAt
  · exact (ContinuousLinearMap.proj 1 : OriginalGaussPlane →L[ℝ] ℝ).hasFDerivAt

theorem gauss_inverse_tangent_axes (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane)
    (hY : DifferentiableAt ℝ Y a) (hC : DifferentiableAt ℝ (originalGaussCy c) (gaussBasePoint Y a))
    (hInv : ∀ᶠ u in 𝓝 a, originalGaussCy c (gaussBasePoint Y u)=u 0)
    (hr : originalGaussR c (gaussBasePoint Y a)≠0) :
    baseLinear Y a tanY = ![(originalGaussR c (gaussBasePoint Y a))⁻¹,0] ∧
    baseLinear Y a tanZ = ![originalGaussShear c (gaussBasePoint Y a),1] := by
  let v := gaussBasePoint Y a
  have he : (fun u => originalGaussCy c (gaussBasePoint Y u)) =ᶠ[𝓝 a]
      (ContinuousLinearMap.proj 0 : OriginalGaussPlane →L[ℝ] ℝ) := hInv
  have hD := (hC.hasFDerivAt.comp a (gaussBase_hasFDerivAt Y a hY)).fderiv
  have hProj : fderiv ℝ (fun u => originalGaussCy c (gaussBasePoint Y u)) a =
      (ContinuousLinearMap.proj 0 : OriginalGaussPlane →L[ℝ] ℝ) := by
    rw [he.fderiv_eq, (ContinuousLinearMap.proj 0 : OriginalGaussPlane →L[ℝ] ℝ).fderiv]
  have haxis (u : OriginalGaussPlane) :
      (fderiv ℝ (originalGaussCy c) v) (baseLinear Y a u) = u 0 := by
    have hh := congrArg (fun A : OriginalGaussPlane →L[ℝ] ℝ => A u) (hD.symm.trans hProj)
    exact hh
  have hy := haxis tanY
  have hz := haxis tanZ
  rw [evaluate_two (fderiv ℝ (originalGaussCy c) v),baseLinear_apply] at hy hz
  change (fderiv ℝ Y a) tanY * originalGaussR c v + 0 * originalGaussS c v = 1 at hy
  change (fderiv ℝ Y a) tanZ * originalGaussR c v + 1 * originalGaussS c v = 0 at hz
  have h₁ : (fderiv ℝ Y a) tanY = (originalGaussR c v)⁻¹ :=
    by simpa only [one_div] using (eq_div_iff hr).2 (by linarith only [hy] : (fderiv ℝ Y a) tanY * originalGaussR c v = 1)
  have h₂ : (fderiv ℝ Y a) tanZ = originalGaussShear c v :=
    (eq_div_iff hr).2 (by linarith only [hz])
  rw [baseLinear_apply,baseLinear_apply,h₁,h₂]
  exact ⟨rfl,rfl⟩

private theorem phase_fderiv_upper {k : ℕ} (F : CoefficientSpace k) (g : Fin 6 → ℝ)
    (x u : PhysicalSpace) :
    fderiv ℝ (phase (originalUpperCoefficientPullback F g)) x u =
      fderiv ℝ (phase F) (originalUpperAffineEval g x) (originalUpperLinearMatrix g *ᵥ u) := by
  rw [originalUpperCoefficientPullback, fderiv_phase_affine_apply,
    ← originalUpperAffineEval_eq_affinePoint, (hasFDerivAt_phase F (originalUpperAffineEval g x)).fderiv]
  rfl

theorem gauss_parent_first_derivatives {k : ℕ} (F : CoefficientSpace k)
    (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane)
    (hY : DifferentiableAt ℝ Y a) (hC : ContDiffAt ℝ 2 c (gaussBasePoint Y a))
    (hInv : ∀ᶠ u in 𝓝 a, originalGaussCy c (gaussBasePoint Y u)=u 0)
    (hr : originalGaussR c (gaussBasePoint Y a)≠0) :
    let J := originalUpperCoefficientPullback F (originalGaussFrameField c Y a)
    let g := fderiv ℝ (originalGaussScalar F c Y 0) a
    g tanY = (originalGaussR c (gaussBasePoint Y a))⁻¹ * fderiv ℝ (phase J) 0 (physAxis 1) ∧
    g tanZ = fderiv ℝ (phase J) 0 (physAxis 2) := by
  intro J g
  let v := gaussBasePoint Y a
  let fr := originalGaussFrameField c Y a
  let gX := originalNormalLift c ∘ gaussBasePoint Y
  have hc := hC.differentiableAt (by norm_num : 1 ≤ (2 : WithTop ℕ∞))
  have hcy : DifferentiableAt ℝ (originalGaussCy c) v := by
    apply ((hC.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    exact differentiableAt_const _
  have hEnv : (fun u => originalGaussCy c (gaussBasePoint Y u)) =ᶠ[𝓝 a]
      (fun (u : OriginalGaussPlane) => u 0) := hInv
  have hca : originalGaussCy c v = a 0 := hEnv.eq_of_nhds
  have hX := (originalNormalLift_hasFDerivAt c v hc).comp a (gaussBase_hasFDerivAt Y a hY)
  have hcenter : originalUpperAffineEval fr 0 = gX a := by
    ext i
    fin_cases i <;>
      simp [fr,gX,originalUpperAffineEval,originalGaussFrameField,originalGaussNormalFrame,
        originalNormalLift,gaussBasePoint]
  have hPhi : originalGaussScalar F c Y 0 = (phase F) ∘ gX := by
    funext t
    change originalNormalPhase F 0 (gX t) = phase F (gX t)
    rw [originalNormalPhase_eq_eval]
    change MvPolynomial.eval (gX t) (coefficientPolynomial F) = phase F (gX t)
    exact eval_coefficientPolynomial _ _
  have hDiff : ∀ u : OriginalGaussPlane,
      g u = fderiv ℝ (phase F) (gX a) (originalNormalLiftLinear c v (baseLinear Y a u)) := by
    intro u
    change fderiv ℝ (originalGaussScalar F c Y 0) a u = _
    rw [hPhi, ((hasFDerivAt_phase F (gX a)).comp a hX).fderiv,
      (hasFDerivAt_phase F (gX a)).fderiv]
    rfl
  obtain ⟨hy,hz⟩ := gauss_inverse_tangent_axes c Y a hY hcy hInv hr
  let r := originalGaussR c v
  have hcY : fderiv ℝ c ![Y a,a 1] ![1,0] = a 0 := hca
  have hvY : originalNormalLiftLinear c v (baseLinear Y a tanY) =
      r⁻¹ • (originalUpperLinearMatrix fr *ᵥ physAxis 1) := by
    rw [hy,originalNormalLiftLinear_apply,evaluate_two]
    ext i
    fin_cases i <;>
      simp [r,fr,originalGaussFrameField,originalGaussNormalFrame,originalUpperLinearMatrix,physAxis,
        Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.single_apply,gaussBasePoint,v,tanY,hcY]
  have hvZ : originalNormalLiftLinear c v (baseLinear Y a tanZ) =
      originalUpperLinearMatrix fr *ᵥ physAxis 2 := by
    rw [hz,originalNormalLiftLinear_apply,evaluate_two]
    ext i
    fin_cases i <;>
      simp [fr,originalGaussFrameField,originalGaussNormalFrame,originalUpperLinearMatrix,physAxis,
        Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.single_apply,gaussBasePoint,v,originalGaussCz,tanY,tanZ,hcY,
        add_comm,mul_comm]
  constructor
  · rw [hDiff tanY,hvY,map_smul,phase_fderiv_upper,hcenter]
    rfl
  · rw [hDiff tanZ,hvZ,phase_fderiv_upper,hcenter]

theorem phase_axis_bound {k : ℕ} (hk : 1≤k) (F : CoefficientSpace k) (i : Fin 3) :
    |fderiv ℝ (phase F) 0 (physAxis i)| ≤ coefficientEuclideanNorm F := by
  let e : Fin 3 →₀ ℕ := Finsupp.single i 1
  have he : e∈nonconstantExponentSet k := by
    simpa [e,nonconstantExponentSet,Finsupp.sum_single_index] using hk
  let j := (monomialIndexEquiv k).symm ⟨e,he⟩
  have hj : monomialExponent j=e :=
    congrArg Subtype.val ((monomialIndexEquiv k).apply_symm_apply ⟨e,he⟩)
  rw [physAxis, ← phaseCoordinateGradient_eq_fderiv,phaseCoordinateGradient,
    MvPolynomial.eval_zero,MvPolynomial.constantCoeff_eq, coeff_polynomialPartial]
  simp only [Finsupp.zero_apply,zero_add,Nat.cast_one,one_mul]
  change |MvPolynomial.coeff e (coefficientPolynomial F)| ≤ _
  rw [← hj,coefficientPolynomial_coeff]
  exact abs_le_sqrt_sum_sq F j

theorem gauss_parent_derivative_bound {k : ℕ} (hk : 1≤k) (F : CoefficientSpace k)
    (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane)
    (hY : DifferentiableAt ℝ Y a) (hC : ContDiffAt ℝ 2 c (gaussBasePoint Y a))
    (hInv : ∀ᶠ u in 𝓝 a, originalGaussCy c (gaussBasePoint Y u)=u 0)
    (hr : originalGaussR c (gaussBasePoint Y a)≠0) {B K : ℝ}
    (hB : 0≤B)
    (hInvBound : |(originalGaussR c (gaussBasePoint Y a))⁻¹|≤K)
    (hF : coefficientEuclideanNorm (originalUpperCoefficientPullback F (originalGaussFrameField c Y a))≤B) :
    let g := fderiv ℝ (originalGaussScalar F c Y 0) a
    |g tanY|≤B*K ∧ |g tanZ|≤B := by
  obtain ⟨hy,hz⟩ := gauss_parent_first_derivatives F c Y a hY hC hInv hr
  dsimp only at hy hz ⊢
  rw [hy,hz,abs_mul,mul_comm]
  exact ⟨mul_le_mul ((phase_axis_bound hk _ 1).trans hF) hInvBound (abs_nonneg _) hB,
    (phase_axis_bound hk _ 2).trans hF⟩

theorem gauss_positive_scalar_bound {k : ℕ} (F : CoefficientSpace k)
    (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane) (i : Fin k)
    {B : ℝ} (hB : 0≤B)
    (hF : coefficientEuclideanNorm (originalUpperCoefficientPullback F (originalGaussFrameField c Y a))≤B) :
    |originalGaussScalar F c Y (i.val+1) a|≤CommonNullAssignment.nullOriginalNormalBudget k * B := by
  let c' : ℝ × ℝ → ℝ := fun u => c ![u.1,u.2]
  let q : ℝ × ℝ := (Y a,a 1)
  let fr := originalGaussFrameField c Y a
  exact CommonNullAssignment.nullNormalScalar_bound_of_refocused F c' i q fr
    (by simp [fr,q,c',originalGaussFrameField,originalGaussNormalFrame])
    (by simp [fr,q,originalGaussFrameField,originalGaussNormalFrame])
    (by simp [fr,q,originalGaussFrameField,originalGaussNormalFrame]) hB hF

/-- The same signed strip map exported by I1268, read with short index first. -/
def signedGaussStripReadout (dir : Fin 4) (Γ : ℝ → ℝ) (u : ℝ × ℝ) : OriginalGaussPlane :=
  signedPlanarDecode (planarDirectionI dir) (planarDirectionSign dir) ![u.2,Γ u.2+u.1]

def gaussStripShortAxis (dir : Fin 4) : OriginalGaussPlane :=
  fun i => if i=planarDirectionI dir then 0 else 1

def gaussStripLongVector (dir : Fin 4) (a : ℝ) : OriginalGaussPlane :=
  fun i => if i=planarDirectionI dir then planarDirectionSign dir else a

theorem signedGaussStrip_short_hasDerivAt (dir : Fin 4) (Γ : ℝ → ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun t => signedGaussStripReadout dir Γ (t,q.2)) (gaussStripShortAxis dir) q.1 := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i=planarDirectionI dir
  · simpa [signedGaussStripReadout,signedPlanarDecode,gaussStripShortAxis,hi] using
      hasDerivAt_const q.1 (planarDirectionSign dir*q.2)
  · simpa [signedGaussStripReadout,signedPlanarDecode,gaussStripShortAxis,hi] using
      (hasDerivAt_id q.1).const_add (Γ q.2)

theorem signedGaussStrip_long_hasDerivAt (dir : Fin 4) (Γ : ℝ → ℝ) (q : ℝ × ℝ) {a : ℝ}
    (hΓ : HasDerivAt Γ a q.2) :
    HasDerivAt (fun t => signedGaussStripReadout dir Γ (q.1,t)) (gaussStripLongVector dir a) q.2 := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i=planarDirectionI dir
  · simpa [signedGaussStripReadout,signedPlanarDecode,gaussStripLongVector,hi] using
      (hasDerivAt_id q.2).const_mul (planarDirectionSign dir)
  · simpa [signedGaussStripReadout,signedPlanarDecode,gaussStripLongVector,hi] using
      hΓ.add_const q.1

theorem signedGaussStrip_parent_derivatives (dir : Fin 4) (Γ : ℝ → ℝ) (q : ℝ × ℝ) {a R : ℝ}
    (hΓ : HasDerivAt Γ a q.2) (f : OriginalGaussPlane → ℝ)
    (hf : DifferentiableAt ℝ f (signedGaussStripReadout dir Γ q))
    (hY : |fderiv ℝ f (signedGaussStripReadout dir Γ q) tanY|≤R)
    (hZ : |fderiv ℝ f (signedGaussStripReadout dir Γ q) tanZ|≤R) :
    |Preparation.derivX (f ∘ signedGaussStripReadout dir Γ) q|≤R ∧
    |Preparation.derivY (f ∘ signedGaussStripReadout dir Γ) q|≤(1+|a|)*R := by
  let D := fderiv ℝ f (signedGaussStripReadout dir Γ q)
  have hx : Preparation.derivX (f ∘ signedGaussStripReadout dir Γ) q =
      D (gaussStripShortAxis dir) :=
    (hf.hasFDerivAt.comp_hasDerivAt q.1 (signedGaussStrip_short_hasDerivAt dir Γ q)).deriv
  have hy : Preparation.derivY (f ∘ signedGaussStripReadout dir Γ) q =
      D (gaussStripLongVector dir a) :=
    (hf.hasFDerivAt.comp_hasDerivAt q.2 (signedGaussStrip_long_hasDerivAt dir Γ q hΓ)).deriv
  rw [hx,hy]
  constructor
  · have hs : gaussStripShortAxis dir = tanY ∨ gaussStripShortAxis dir = tanZ := by
      by_cases hdir : planarDirectionI dir = 0
      · right
        ext i
        fin_cases i <;> simp [gaussStripShortAxis,tanZ,hdir]
      · left
        have hdir' : planarDirectionI dir = 1 := Fin.eq_one_of_ne_zero (planarDirectionI dir) hdir
        ext i
        fin_cases i <;> simp [gaussStripShortAxis,tanY,hdir']
    rcases hs with hs | hs
    · rw [hs]; exact hY
    · rw [hs]; exact hZ
  · rw [evaluate_two D]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hsign : |(gaussStripLongVector dir a) 0| + |(gaussStripLongVector dir a) 1| = 1+|a| := by
      fin_cases dir <;> simp [gaussStripLongVector,planarDirectionI,planarDirectionSign, add_comm]
    calc
      _ ≤ |(gaussStripLongVector dir a) 0| *R + |(gaussStripLongVector dir a) 1| *R :=
        add_le_add (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hZ (abs_nonneg _))
      _ = (1+|a|)*R := by rw [← add_mul,hsign]

end PaperI.GaussWidths
