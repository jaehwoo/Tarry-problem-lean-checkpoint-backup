import PaperILean.NormalJacobianStage
import PaperILean.PaperIIDerivativeReduction
import PaperILean.OriginalGaussFixedFrameArea
import PaperILean.TensorContractionBounds
import Mathlib.Tactic

/-! Actual inflection normalization in the two tangent charts, II3618–3630. -/
noncomputable section

open Matrix Set MvPolynomial
open scoped BigOperators
namespace PaperII.InflectionNormalization

open PaperI PaperI.NormalFibers
open PaperII.DerivativeReduction (coefficients cubicNormalModel quadraticGraph rootDefectBound)

private theorem stable_shear_positive {r s t D : ℝ} (hs : 0 < s)
    (hD : D = s^2-r*t) (hDp : 0 < D) :
    ∃ d, t+2*s*d+r*d^2=0 ∧ s+r*d=Real.sqrt D ∧
      |d| ≤ |t| / Real.sqrt D := by
  have hz : 0 < Real.sqrt D := Real.sqrt_pos.2 hDp
  let T := s+Real.sqrt D
  have hT : 0 < T := add_pos hs hz
  let d := -t/T
  have hroot : s+r*d=Real.sqrt D := by
    dsimp only [d]
    field_simp
    dsimp only [T]
    nlinarith only [hD,Real.sq_sqrt hDp.le]
  refine ⟨d, ?_, hroot, ?_⟩
  · have htd : T*d = -t := by dsimp [d]; field_simp; ring
    have hid : t + 2*s*d + r*d^2 = t + (s + (s+r*d))*d := by ring
    rw [hid,hroot]
    change t + T*d = 0
    rw [htd]
    ring
  · dsimp only [d]
    rw [abs_div, abs_neg, abs_of_pos hT]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hz (by dsimp [T]; linarith)

private theorem stable_shear {r s t D : ℝ} (hs : s ≠ 0)
    (hD : D = s^2-r*t) (hDp : 0 < D) :
    ∃ d, t+2*s*d+r*d^2=0 ∧ |s+r*d|=Real.sqrt D ∧
      |d| ≤ |t| / Real.sqrt D := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hn : 0 < -s := neg_pos.2 hneg
    obtain ⟨d, he, hr, hd⟩ := stable_shear_positive (r := r) (s := -s) (t := t) (D := D)
      hn (by rw [hD]; ring) hDp
    refine ⟨-d, by nlinarith only [he], ?_, by simpa only [abs_neg] using hd⟩
    rw [show s + r * -d = -(-s + r*d) by ring, abs_neg, hr, abs_of_pos (Real.sqrt_pos.2 hDp)]
  · obtain ⟨d,he,hr,hd⟩ := stable_shear_positive hpos hD hDp
    exact ⟨d,he,by rw [hr, abs_of_pos (Real.sqrt_pos.2 hDp)],hd⟩

/-- The source stable shear includes the case of a zero first pivot and
uses a lower bound on the full determinant, rather than division by it. -/
theorem two_chart_shear (P r s t : ℝ) (hP : 2 ≤ P)
    (ht : |t| ≤ P) (hs : |s| ≤ P) (hdet : P⁻¹ ≤ |r*t-s^2|) :
    ∃ d, |d| ≤ P^4 ∧
      (s+r*d=0 ∧ (P^3)⁻¹ ≤ |r| ∨
        t+2*s*d+r*d^2=0 ∧ (P^3)⁻¹ ≤ |s+r*d|) := by
  have hPp : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  let e := (P^3)⁻¹
  have hep : 0 < e := by dsimp [e]; positivity
  have he1 : e * P = (P^2)⁻¹ := by dsimp [e]; field_simp; ring
  have hehalf : e*P ≤ P⁻¹ / 2 := by
    rw [he1]
    apply (le_div_iff₀ two_pos).mpr
    calc
      (P^2)⁻¹ * 2 ≤ (P^2)⁻¹ * P := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = P⁻¹ := by field_simp; ring
  by_cases hr : e ≤ |r|
  · have hrp : 0 < |r| := hep.trans_le hr
    refine ⟨-s/r, ?_, Or.inl ⟨?_, hr⟩⟩
    · rw [abs_div, abs_neg]
      calc
        |s| / |r| ≤ P/e := div_le_div₀ hPp.le hs hep hr
        _ = P^4 := by dsimp [e]; field_simp; ring
    · have hrn := abs_pos.mp hrp
      field_simp
      ring
  · have hr' := lt_of_not_ge hr
    have hrt : |r*t| ≤ P⁻¹ / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hr'.le ht (abs_nonneg _) hep.le).trans hehalf
    let D := s^2-r*t
    have hDabs : |D| ≥ P⁻¹ := by simpa only [D, abs_sub_comm] using hdet
    have hDp : P⁻¹ ≤ D := by
      rcases le_or_gt 0 D with hd | hd
      · rwa [abs_of_nonneg hd] at hDabs
      · rw [abs_of_neg hd] at hDabs
        have hh := (abs_le.mp hrt).2
        have hpinv : 0 < P⁻¹ := by positivity
        dsimp only [D] at hDabs
        nlinarith only [hDabs, sq_nonneg s, hh, hpinv]
    have hDn : 0 < D := (inv_pos.mpr hPp).trans_le hDp
    have hsn : s ≠ 0 := by
      intro hzero
      have hrt' := (abs_le.mp hrt).1
      have hpinv : 0 < P⁻¹ := by positivity
      dsimp only [D] at hDp
      rw [hzero] at hDp
      nlinarith only [hDp, hrt', hpinv]
    obtain ⟨d, heq, hpiv, hd⟩ := stable_shear hsn rfl hDn
    have hesq : e^2 ≤ D := by
      calc
        e^2 = (P^6)⁻¹ := by dsimp [e]; field_simp; ring
        _ ≤ P⁻¹ := inv_anti₀ hPp (by
          calc
            P = P^1 := by ring
            _ ≤ P^6 := pow_le_pow_right₀ hP1 (by omega))
        _ ≤ D := hDp
    have helow := (Real.le_sqrt hep.le hDn.le).2 hesq
    refine ⟨d, hd.trans ((div_le_div₀ hPp.le ht hep helow).trans ?_), Or.inr ⟨heq, ?_⟩⟩
    · suffices P/e = P^4 by rw [this]
      dsimp [e]
      field_simp
      ring
    · rwa [hpiv]

/-- The fixed-center (U_0) correction in the inherited six affine coordinates. -/
def correction (w : FrameSpace) : Fin 6 → ℝ := ![w 1,w 2,w 0,w 3,0,0]

private theorem correction_readout (w : FrameSpace) (x : PhysicalSpace) :
    originalUpperAffineEval (correction w) x = framePoint w 0 0 x := by
  funext i
  fin_cases i <;> simp [correction, originalUpperAffineEval, framePoint]

/-- The actual homogeneous matrix of the upper affine frame. -/
def homogeneous (g : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,g 0,g 1,g 2; 0,1,g 3,g 4; 0,0,1,g 5; 0,0,0,1]

private theorem homogeneous_inverse (g : Fin 6 → ℝ) :
    (homogeneous g)⁻¹ = homogeneous (originalUpperAffineInv g) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [homogeneous, originalUpperAffineInv,
    Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

/-- The Hilbert–Schmidt norm in the original four homogeneous directions. -/
def homogeneousSize (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  coordinateL2Norm (fun ij : Fin 4 × Fin 4 => A ij.1 ij.2)

private theorem homogeneousSize_le (g : Fin 6 → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ i, |g i| ≤ B) : homogeneousSize (homogeneous g) ≤ 4*B := by
  have hb : 0 ≤ B := by linarith
  apply (sq_le_sq₀ (coordinateL2Norm_nonneg _) (by positivity)).mp
  rw [coordinateL2Norm_sq]
  have hh (ij : Fin 4 × Fin 4) : |homogeneous g ij.1 ij.2| ≤ B := by
    obtain ⟨i,j⟩ := ij
    fin_cases i <;> fin_cases j <;> simp only [homogeneous] <;>
      first | simpa using h 0 | simpa using h 1 | simpa using h 2
            | simpa using h 3 | simpa using h 4 | simpa using h 5
            | simpa using hB | simpa using hb
  calc
    _ ≤ ∑ _ : Fin 4 × Fin 4, B^2 := by
      apply Finset.sum_le_sum
      intro ij _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh ij) 2
    _ = _ := by simp; ring

/-- The actual entries of the tangential Hessian after removing the first
derivatives and before the final scalar shear. -/
def tangentFrame (c a b : ℝ) : FrameSpace := reconstruct c a b 0

def tangentYY (G : Poly) (c a b : ℝ) : ℝ :=
  MvPolynomial.eval 0 (pderiv 1 (pderiv 1 (pullback (tangentFrame c a b) 0 0 G)))

def tangentYZ (G : Poly) (c a b : ℝ) : ℝ :=
  MvPolynomial.eval 0 (pderiv 1 (pderiv 2 (pullback (tangentFrame c a b) 0 0 G)))

def tangentZZ (G : Poly) (c a b : ℝ) : ℝ :=
  MvPolynomial.eval 0 (pderiv 2 (pderiv 2 (pullback (tangentFrame c a b) 0 0 G)))

private theorem transformed_tangent (G : Poly) (c a b d : ℝ) :
    let w := reconstruct c a b d
    MvPolynomial.eval 0 (pderiv 1 (pderiv 1 (pullback w 0 0 G))) = tangentYY G c a b ∧
    MvPolynomial.eval 0 (pderiv 1 (pderiv 2 (pullback w 0 0 G))) =
      tangentYZ G c a b + tangentYY G c a b*d ∧
    MvPolynomial.eval 0 (pderiv 2 (pderiv 2 (pullback w 0 0 G))) =
      tangentZZ G c a b + 2*tangentYZ G c a b*d + tangentYY G c a b*d^2 := by
  dsimp only
  simp only [tangentYY, tangentYZ, tangentZZ, second_yy, second_yz, second_zz, tangentFrame]
  have h0 (z : ℝ) : (reconstruct c a b z) 0 = c := rfl
  have h1 (z : ℝ) : (reconstruct c a b z) 1 = a := rfl
  have h2 (z : ℝ) : (reconstruct c a b z) 2 = b + z*a := rfl
  have h3 (z : ℝ) : (reconstruct c a b z) 3 = z := rfl
  simp only [h0,h1,h2,h3,zero_mul,add_zero,mul_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add,true_and]
  constructor <;> ring

/-- The degree loss for the actual second normal derivative and the exact
normal derivative covariance used for both chart Jacobians. -/
def normalEquation (F : Poly) : Poly := pderiv 0 (pderiv 0 F)

theorem normalEquation_degree (F : Poly) (hF : F.totalDegree ≤ 6) :
    (normalEquation F).totalDegree ≤ 4 := by
  have h₁ := totalDegree_polynomialPartial_le 0 F
  have h₂ := totalDegree_polynomialPartial_le 0 (pderiv 0 F)
  unfold normalEquation
  omega

theorem normalEquation_covariance (F : Poly) (w : FrameSpace) (e f : ℝ) :
    pullback w e f (normalEquation F) = normalEquation (pullback w e f F) := by
  simp only [normalEquation, pullback_dx]

/-- Actual Fxx frames at each fixed tangential center, including the count
and the signed-chart normalization Jacobians in absolute value. -/
theorem inflection_frame_count_and_jacobians
    (F : Poly) (hF : F.totalDegree ≤ 6) (e f : ℝ) :
    let G := normalEquation F
    ((normalizedFrames G e f).Finite ∧ (normalizedFrames G e f).ncard ≤ 12) ∧
    ∀ w ∈ normalizedFrames G e f,
      DifferentiableAt ℝ (normalizationEquationsI G e f) w ∧
      DifferentiableAt ℝ (normalizationEquationsII G e f) w ∧
      |(ordinaryJacobian (normalizationEquationsI G e f) w).det| =
        |MvPolynomial.eval 0 (pderiv 0 (normalEquation (pullback w e f F)))|^3 *
          |MvPolynomial.eval 0 (pderiv 1 (pderiv 1 (normalEquation (pullback w e f F))))| ∧
      |(ordinaryJacobian (normalizationEquationsII G e f) w).det| =
        2 * |MvPolynomial.eval 0 (pderiv 0 (normalEquation (pullback w e f F)))|^3 *
          |MvPolynomial.eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w e f F))))| := by
  simpa only [normalEquation_covariance, show 3 * 4 = 12 by decide] using
    finite_normal_fibers_and_transverse_jacobians (normalEquation F) 4
      (normalEquation_degree F hF) e f

private theorem bound_coord (P c a b d : ℝ) (hP : 2 ≤ P)
    (hc : |c| ≤ P) (ha : |a| ≤ P) (hb : |b| ≤ P) (hd : |d| ≤ P^4) :
    let w := reconstruct c a b d
    (∀ i, |(correction w) i| ≤ 2*P^5) ∧
    (∀ i, |(originalUpperAffineInv (correction w)) i| ≤ 2*P^5) := by
  dsimp only
  have hP0 : 0 ≤ P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have h15 : P ≤ P^5 := by
    convert pow_le_pow_right₀ hP1 (show (1 : ℕ) ≤ 5 by decide) using 1
    ring
  have h45 : P^4 ≤ P^5 := pow_le_pow_right₀ hP1 (by decide)
  have h2P : P^5 ≤ 2*P^5 := by nlinarith only [pow_nonneg hP0 5]
  have hf : |b + d*a| ≤ 2*P^5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hm := mul_le_mul hd ha (abs_nonneg _) (pow_nonneg hP0 4)
    nlinarith only [hm, hb, h15]
  have hcf : correction (reconstruct c a b d) = ![a,b+d*a,c,d,0,0] := rfl
  have hci : originalUpperAffineInv (correction (reconstruct c a b d)) = ![-a,-b,-c,-d,0,0] := by
    rw [hcf]
    funext i
    fin_cases i <;> (simp [originalUpperAffineInv]; try ring)
  constructor
  · intro i
    rw [hcf]
    fin_cases i <;>
      first | exact ha.trans (h15.trans h2P) | exact hf
            | exact hc.trans (h15.trans h2P) | exact hd.trans (h45.trans h2P)
            | exact abs_zero.trans_le (by positivity)
  · intro i
    rw [hci]
    fin_cases i <;>
      first | exact (abs_neg a).trans_le (ha.trans (h15.trans h2P))
            | exact (abs_neg b).trans_le (hb.trans (h15.trans h2P))
            | exact (abs_neg c).trans_le (hc.trans (h15.trans h2P))
            | exact (abs_neg d).trans_le (hd.trans (h45.trans h2P))
            | exact abs_zero.trans_le (by positivity)

/-- The actual conditioned root and tangent Hessian produce the full frame
normalization at that root. -/
theorem normalize_conditioned_root (F : Poly) (P x : ℝ) (hP : 2 ≤ P)
    (hcx : |x| ≤ P) (hroot : valueAt (normalEquation F) 0 0 x = 0)
    (hmu : P⁻¹ ≤ |firstAt (normalEquation F) 0 0 0 x|)
    (a b : ℝ) (ha : a * firstAt (normalEquation F) 0 0 0 x +
      firstAt (normalEquation F) 0 0 1 x = 0)
    (hb : b * firstAt (normalEquation F) 0 0 0 x +
      firstAt (normalEquation F) 0 0 2 x = 0)
    (haB : |a| ≤ P) (hbB : |b| ≤ P)
    (hYZ : |tangentYZ (normalEquation F) x a b| ≤ P)
    (hZZ : |tangentZZ (normalEquation F) x a b| ≤ P)
    (hD : P⁻¹ ≤ |tangentYY (normalEquation F) x a b * tangentZZ (normalEquation F) x a b -
      (tangentYZ (normalEquation F) x a b)^2|) :
    ∃ w ∈ normalizedFrames (normalEquation F) 0 0,
      let k := correction w
      k 4 = 0 ∧ k 5 = 0 ∧
      homogeneousSize (homogeneous k) + homogeneousSize (homogeneous k)⁻¹ ≤ 16 * P^5 ∧
      P⁻¹ ≤ |eval 0 (pderiv 0 (normalEquation (pullback w 0 0 F)))| ∧
      ((eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 1 (normalEquation (pullback w 0 0 F))))|)
       ∨ (eval 0 (pderiv 2 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F))))|)) := by
  let G := normalEquation F
  let r := tangentYY G x a b
  let s := tangentYZ G x a b
  let t := tangentZZ G x a b
  obtain ⟨d, hd, hchart⟩ := two_chart_shear P r s t hP hZZ hYZ hD
  let w := reconstruct x a b d
  let k := correction w
  have hP0 : 0 < P := by linarith
  have hmul := transformed_tangent G x a b d
  dsimp only at hmul
  change eval 0 (pderiv 1 (pderiv 1 (pullback w 0 0 G))) = r ∧
      eval 0 (pderiv 1 (pderiv 2 (pullback w 0 0 G))) = s+r*d ∧
      eval 0 (pderiv 2 (pderiv 2 (pullback w 0 0 G))) = t+2*s*d+r*d^2 at hmul
  have h0 : eval 0 (pullback w 0 0 G) = 0 := by
    rw [eval_pullback_zero]
    exact hroot
  have hmu' :
      P⁻¹ ≤ |eval 0 (pderiv 0 (pullback w 0 0 G))| := by
    rw [first_x]
    exact hmu
  have hY : eval 0 (pderiv 1 (pullback w 0 0 G)) = 0 := by
    rw [first_y]
    exact ha
  have hZ : eval 0 (pderiv 2 (pullback w 0 0 G)) = 0 := by
    rw [first_z]
    change (b+d*a)*firstAt G 0 0 0 x + d*firstAt G 0 0 1 x + firstAt G 0 0 2 x = 0
    linear_combination hb + d*ha
  have hcharts : (eval 0 (pderiv 1 (pderiv 2 (pullback w 0 0 G))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 1 (pullback w 0 0 G)))|)
       ∨ (eval 0 (pderiv 2 (pderiv 2 (pullback w 0 0 G))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 2 (pullback w 0 0 G)))|) := by
    rw [hmul.1,hmul.2.1,hmul.2.2]
    exact hchart
  have hnorm : w ∈ normalizedFrames G 0 0 := by
    refine ⟨h0, abs_pos.mp ((inv_pos.mpr hP0).trans_le hmu'),hY,hZ,?_⟩
    have hpinv : 0 < (P^3)⁻¹ := by positivity
    rcases hcharts with h | h
    · exact Or.inl ⟨h.1,abs_pos.mp (hpinv.trans_le h.2)⟩
    · exact Or.inr ⟨h.1,abs_pos.mp (hpinv.trans_le h.2)⟩
  have hcoord := bound_coord P x a b d hP hcx haB hbB hd
  have hP1 : 1 ≤ P := by linarith
  have h2P : 1 ≤ 2 * P^5 := by nlinarith only [show 1 ≤ P^5 from one_le_pow₀ hP1]
  have hhom : homogeneousSize (homogeneous k) + homogeneousSize (homogeneous k)⁻¹ ≤ 16*P^5 := by
    rw [homogeneous_inverse]
    have h := add_le_add (homogeneousSize_le k _ h2P hcoord.1)
      (homogeneousSize_le (originalUpperAffineInv k) _ h2P hcoord.2)
    linarith only [h]
  refine ⟨w,hnorm,rfl,rfl, hhom, ?_, ?_⟩
  · simpa only [G,normalEquation_covariance] using hmu'
  · simpa only [G,normalEquation_covariance] using hcharts

private theorem abs_product_bound {a b A B : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) hA

private theorem abs_difference_bound {a b R : ℝ} (ha : |a-b| ≤ R) :
    |a| ≤ |b|+R := by
  calc
    |a| = |b+(a-b)| := by congr 1; ring
    _ ≤ |b|+|a-b| := abs_add_le b (a-b)
    _ ≤ _ := add_le_add_left ha _

private theorem abs_difference_lower {a b R : ℝ} (h : |a-b| ≤ R) :
    |b|-R ≤ |a| := by
  have h' : |b-a| ≤ R := by rwa [abs_sub_comm]
  have hh := abs_difference_bound h'
  linarith only [hh]

private theorem tangent_jet_error (G : Poly) (x a b r s t μ E B : ℝ)
    (hB0 : 0 ≤ B) (hab : |a| ≤ B) (hbb : |b| ≤ B)
    (hzero : ∀ i, |secondAt G 0 0 0 i x| ≤ E)
    (hYY : |secondAt G 0 0 1 1 x+μ*r| ≤ E)
    (hYZ : |secondAt G 0 0 1 2 x+μ*s| ≤ E)
    (hZZ : |secondAt G 0 0 2 2 x+μ*t| ≤ E) :
    let U := (B+1)^2*E
    |tangentYY G x a b+μ*r| ≤ U ∧ |tangentYZ G x a b+μ*s| ≤ U ∧
      |tangentZZ G x a b+μ*t| ≤ U := by
  let U := (B+1)^2*E
  have hterms (c d e : ℝ)
      (hc : |c| ≤ E) (hd : |d| ≤ E) (he : |e| ≤ E)
      (A₁ A₂ : ℝ) (hA₁ : |A₁| ≤ B) (hA₂ : |A₂| ≤ B) :
      |A₁*A₂*c+A₁*d+A₂*e| ≤ (B^2+2*B)*E := by
    have head := abs_product_bound (abs_product_bound hA₁ hA₂ hB0) hc (by positivity)
    have t₁ := abs_product_bound hA₁ hd hB0
    have t₂ := abs_product_bound hA₂ he hB0
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    nlinarith only [head,t₁,t₂]
  have hhYY : |tangentYY G x a b+μ*r| ≤ U := by
    rw [tangentYY, second_yy]
    change |a^2 * secondAt G 0 0 0 0 x + 2*a*secondAt G 0 0 0 1 x +
      secondAt G 0 0 1 1 x + μ*r| ≤ U
    have ht := hterms _ _ _ (hzero 0) (hzero 1) (hzero 1) a a hab hab
    have he : a^2 * secondAt G 0 0 0 0 x + 2*a*secondAt G 0 0 0 1 x +
      secondAt G 0 0 1 1 x + μ*r =
      (a*a*secondAt G 0 0 0 0 x+a*secondAt G 0 0 0 1 x+a*secondAt G 0 0 0 1 x) +
        (secondAt G 0 0 1 1 x+μ*r) := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ht hYY) |>.trans_eq ?_
    dsimp only [U]
    ring
  have hhYZ : |tangentYZ G x a b+μ*s| ≤ U := by
    rw [tangentYZ, second_yz]
    have h0 : tangentFrame x a b 0 = x := rfl
    have h1 : tangentFrame x a b 1 = a := rfl
    have h2 : tangentFrame x a b 2 = b := by simp [tangentFrame,reconstruct]
    have h3 : tangentFrame x a b 3 = 0 := rfl
    simp only [h0,h1,h2,h3]
    change |a*b*secondAt G 0 0 0 0 x + (a*0+b)*secondAt G 0 0 0 1 x +
      a*secondAt G 0 0 0 2 x + 0*secondAt G 0 0 1 1 x + secondAt G 0 0 1 2 x + μ*s| ≤ U
    have ht := hterms _ _ _ (hzero 0) (hzero 2) (hzero 1) a b hab hbb
    have he : a*b*secondAt G 0 0 0 0 x + (a*0+b)*secondAt G 0 0 0 1 x +
      a*secondAt G 0 0 0 2 x + 0*secondAt G 0 0 1 1 x + secondAt G 0 0 1 2 x + μ*s =
      (a*b*secondAt G 0 0 0 0 x+a*secondAt G 0 0 0 2 x+b*secondAt G 0 0 0 1 x) +
        (secondAt G 0 0 1 2 x+μ*s) := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ht hYZ) |>.trans_eq ?_
    dsimp only [U]
    ring
  have hhZZ : |tangentZZ G x a b+μ*t| ≤ U := by
    rw [tangentZZ, second_zz]
    have h0 : tangentFrame x a b 0 = x := rfl
    have h1 : tangentFrame x a b 1 = a := rfl
    have h2 : tangentFrame x a b 2 = b := by simp [tangentFrame,reconstruct]
    have h3 : tangentFrame x a b 3 = 0 := rfl
    simp only [h0,h1,h2,h3]
    change |b^2*secondAt G 0 0 0 0 x + 2*b*0*secondAt G 0 0 0 1 x +
      2*b*secondAt G 0 0 0 2 x + 0^2*secondAt G 0 0 1 1 x +
        2*0*secondAt G 0 0 1 2 x + secondAt G 0 0 2 2 x + μ*t| ≤ U
    have ht := hterms _ _ _ (hzero 0) (hzero 2) (hzero 2) b b hbb hbb
    have he : b^2*secondAt G 0 0 0 0 x + 2*b*0*secondAt G 0 0 0 1 x +
      2*b*secondAt G 0 0 0 2 x + 0^2*secondAt G 0 0 1 1 x +
        2*0*secondAt G 0 0 1 2 x + secondAt G 0 0 2 2 x + μ*t =
      (b*b*secondAt G 0 0 0 0 x+b*secondAt G 0 0 0 2 x+b*secondAt G 0 0 0 2 x) +
        (secondAt G 0 0 2 2 x+μ*t) := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ht hZZ) |>.trans_eq ?_
    dsimp only [U]
    ring
  exact ⟨hhYY,hhYZ,hhZZ⟩

private theorem tangent_det_stability (D μ r s t U x₁ x₂ x₃ : ℝ)
    (hD : 2 ≤ D) (hμ : D⁻¹ ≤ |μ|) (hμu : |μ| ≤ D)
    (hr : |r| ≤ D) (hs : |s| ≤ D) (ht : |t| ≤ D) (hdet : D⁻¹ ≤ |r*t-s^2|)
    (hU0 : 0 ≤ U) (hE' : U ≤ (20*D^5)⁻¹)
    (hhYY : |x₁+μ*r| ≤ U) (hhYZ : |x₂+μ*s| ≤ U) (hhZZ : |x₃+μ*t| ≤ U) :
    |x₁| ≤ 2*D^2 ∧ |x₂| ≤ 2*D^2 ∧ |x₃| ≤ 2*D^2 ∧ (2*D^3)⁻¹ ≤ |x₁*x₃-x₂^2| := by
  have hd0 : 0 < D := by linarith
  have hd1 : 1 ≤ D := by linarith
  have hU₁ : U ≤ 1 := hE'.trans (inv_le_one_of_one_le₀ (by
    have hh : 1 ≤ D^5 := one_le_pow₀ hd1
    linarith only [hh]))
  have hmodel (h : ℝ) (hh : |h| ≤ D) : |-μ*h| ≤ D^2 := by
    have hm := abs_product_bound hμu hh hd0.le
    convert hm using 1 <;> simp [neg_mul, pow_two]
  have hactual (a b : ℝ) (hb : |b| ≤ D^2) (he : |a-b| ≤ U) : |a| ≤ 2*D^2 := by
    have hh := abs_difference_bound he
    have hD2 : 1 ≤ D^2 := one_le_pow₀ hd1
    linarith only [hh,hb,hU₁,hD2]
  have hY' : |x₁ - (-μ*r)| ≤ U := by
    simpa only [neg_mul,sub_neg_eq_add] using hhYY
  have hM' : |x₂ - (-μ*s)| ≤ U := by
    simpa only [neg_mul,sub_neg_eq_add] using hhYZ
  have hZ' : |x₃ - (-μ*t)| ≤ U := by
    simpa only [neg_mul,sub_neg_eq_add] using hhZZ
  have hXa : |x₁| ≤ 2*D^2 := hactual _ _ (hmodel _ hr) hY'
  have hXb : |x₂| ≤ 2*D^2 := hactual _ _ (hmodel _ hs) hM'
  have hXc : |x₃| ≤ 2*D^2 := hactual _ _ (hmodel _ ht) hZ'
  have hPdiff {a b c d : ℝ} (hc : |c| ≤ D^2) (hb : |b| ≤ 2*D^2)
      (h1 : |a-c| ≤ U) (h2 : |b-d| ≤ U) :
      |a*b-c*d| ≤ (3*D^2)*U := by
    rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
    refine (abs_add_le _ _).trans ?_
    have h₁ := abs_product_bound h1 hb hU0
    have h₂ := abs_product_bound hc h2 (sq_nonneg D)
    nlinarith only [h₁,h₂]
  have hdeterror : |(x₁*x₃-x₂^2) - μ^2*(r*t-s^2)| ≤ (6*D^2)*U := by
    rw [show (x₁*x₃-x₂^2)-μ^2*(r*t-s^2) =
      (x₁*x₃-(-μ*r)*(-μ*t)) - (x₂*x₂-(-μ*s)*(-μ*s)) by ring]
    have h₁ := hPdiff (hmodel _ hr) hXc hY' hZ'
    have h₂ := hPdiff (hmodel _ hs) hXb hM' hM'
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂])
  have hdeterror' : (6*D^2)*U ≤ (2*D^3)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hE' (by positivity)).trans ?_
    have hnum : (6*D^2)*(20*D^5)⁻¹ = (3/10:ℝ)*(D^3)⁻¹ := by
      field_simp
      ring
    have hden : (2*D^3)⁻¹ = (1/2:ℝ)*(D^3)⁻¹ := by field_simp
    rw [hnum,hden]
    apply mul_le_mul_of_nonneg_right (by norm_num)
    positivity
  have hmodeldet : (D^3)⁻¹ ≤ |μ^2*(r*t-s^2)| := by
    rw [abs_mul, abs_pow]
    have hm := pow_le_pow_left₀ (inv_nonneg.mpr hd0.le) hμ 2
    have hh := mul_le_mul hm hdet (inv_nonneg.mpr hd0.le) (sq_nonneg _)
    convert hh using 1
    field_simp
    ring
  have hdetx : (2*D^3)⁻¹ ≤ |x₁*x₃-x₂^2| := by
    have hh := abs_difference_lower (hdeterror.trans hdeterror')
    have he : 2*(2*D^3)⁻¹ = (D^3)⁻¹ := by field_simp
    linarith only [hmodeldet,hh,he]
  exact ⟨hXa,hXb,hXc,hdetx⟩

private theorem tangent_error_small (D E : ℝ) (hD : 2 ≤ D) (hE : 0 ≤ E)
    (hsmall : E ≤ (1000*D^12)⁻¹) :
    (4*D^3+1)^2*E ≤ (20 * D^5)⁻¹ := by
  have hd0 : 0 < D := by linarith
  have hd1 : 1 ≤ D := by linarith
  let B := 4*D^3
  let U := (B+1)^2*E
  have hE' : U ≤ (20 * D^5)⁻¹ := by
    have hB' : (B+1)^2 ≤ 25*D^6 := by
      dsimp only [B]
      have hD3 : 1 ≤ D^3 := one_le_pow₀ hd1
      calc
        _ ≤ (5*D^3)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hD3]) 2
        _ = _ := by ring
    have h20 : 20*D^5 ≤ 40*D^6 := by
      have hh := pow_le_pow_right₀ hd1 (show (5 : ℕ) ≤ 6 by decide)
      linarith only [hh, pow_nonneg hd0.le 6]
    calc
      U ≤ (25*D^6) * (1000*D^12)⁻¹ := mul_le_mul hB' hsmall hE (by positivity)
      _ = (40*D^6)⁻¹ := by field_simp; ring
      _ ≤ _ := inv_anti₀ (by positivity) h20
  exact hE'

/-- A normal root near the exact model needs only the literal first and
second rows of Fxx to obtain a uniformly conditioned tangent Hessian. -/
theorem normalize_small_jet_error (F : Poly) (D x u v r s t μ E : ℝ)
    (hD : 2 ≤ D) (hx : |x| ≤ D) (hu : |u| ≤ D) (hv : |v| ≤ D)
    (hr : |r| ≤ D) (hs : |s| ≤ D) (ht : |t| ≤ D)
    (hdet : D⁻¹ ≤ |r*t-s^2|)
    (hμ : D⁻¹ ≤ |μ|) (hμu : |μ| ≤ D)
    (hE : 0 ≤ E) (hsmall : E ≤ (1000*D^12)⁻¹)
    (hroot : valueAt (normalEquation F) 0 0 x = 0)
    (hN : |firstAt (normalEquation F) 0 0 0 x-μ| ≤ E)
    (hY : |firstAt (normalEquation F) 0 0 1 x+μ*u| ≤ E)
    (hZ : |firstAt (normalEquation F) 0 0 2 x+μ*v| ≤ E)
    (hzero : ∀ i, |secondAt (normalEquation F) 0 0 0 i x| ≤ E)
    (hYY : |secondAt (normalEquation F) 0 0 1 1 x+μ*r| ≤ E)
    (hYZ : |secondAt (normalEquation F) 0 0 1 2 x+μ*s| ≤ E)
    (hZZ : |secondAt (normalEquation F) 0 0 2 2 x+μ*t| ≤ E) :
    let P := 4*D^3
    ∃ w ∈ normalizedFrames (normalEquation F) 0 0,
      let k := correction w
      k 4 = 0 ∧ k 5 = 0 ∧
      homogeneousSize (homogeneous k) + homogeneousSize (homogeneous k)⁻¹ ≤ 16 * P^5 ∧
      P⁻¹ ≤ |eval 0 (pderiv 0 (normalEquation (pullback w 0 0 F)))| ∧
      ((eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 1 (normalEquation (pullback w 0 0 F))))|)
       ∨ (eval 0 (pderiv 2 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F))))|)) := by
  let G := normalEquation F
  let z := firstAt G 0 0 0 x
  let a := -firstAt G 0 0 1 x / z
  let b := -firstAt G 0 0 2 x / z
  have hd0 : 0 < D := by linarith
  have hd1 : 1 ≤ D := by linarith
  have Dsq : D≤D^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hd0.le]
  have hED : E ≤ (2*D)⁻¹ := hsmall.trans (inv_anti₀ (by positivity)
    (by have h := pow_le_pow_right₀ hd1 (show (1:ℕ) ≤ 6 by decide); simp only [pow_one] at h; nlinarith))
  have hzlow : (2*D)⁻¹ ≤ |z| := by
    have h := abs_difference_lower hN
    have he : (2*D)⁻¹ * 2 = D⁻¹ := by field_simp
    linarith only [h,hμ,hED,he]
  have hz : z ≠ 0 := abs_pos.mp ((inv_pos.mpr (mul_pos two_pos hd0)).trans_le hzlow)
  have ha : a*z+firstAt G 0 0 1 x=0 := by dsimp only [a]; field_simp
  have hb : b*z+firstAt G 0 0 2 x=0 := by dsimp only [b]; field_simp
  have hE₁ : E ≤ 1 := hED.trans (inv_le_one_of_one_le₀ (by linarith))
  have hAB (j : Fin 3) (g : ℝ) (hg : |g| ≤ D)
      (h : |firstAt G 0 0 j x+μ*g| ≤ E) :
      |-firstAt G 0 0 j x / z| ≤ 4*D^3 := by
    have hB := abs_difference_bound (a := firstAt G 0 0 j x) (b := -(μ*g))
      (by simpa only [sub_neg_eq_add] using h)
    rw [abs_neg] at hB
    have hm := abs_product_bound hμu hg hd0.le
    rw [abs_div, abs_neg]
    refine (div_le_div₀ (by positivity : 0 ≤ 2*D^2) (by nlinarith only [hB,hm,hE₁,sq_nonneg D,hd1])
      (by positivity : 0 < (2*D)⁻¹) hzlow).trans_eq ?_
    field_simp
    ring
  have hab : |a| ≤ 4*D^3 := hAB 1 u hu hY
  have hbb : |b| ≤ 4*D^3 := hAB 2 v hv hZ
  let B := 4*D^3
  let U := (B+1)^2 * E
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨hYY',hYZ',hZZ'⟩ := tangent_jet_error G x a b r s t μ E B hB0 hab hbb
    hzero hYY hYZ hZZ
  obtain ⟨_,hXb,hXc,hdetx⟩ := tangent_det_stability D μ r s t U _ _ _ hD hμ hμu hr hs ht hdet
    hU0 (tangent_error_small D E hD hE hsmall) hYY' hYZ' hZZ'
  have hB2 : 2 ≤ B := by
    dsimp only [B]
    nlinarith only [show 1 ≤ D^3 from one_le_pow₀ hd1]
  have hD3 : D^2 ≤ D^3 := pow_le_pow_right₀ hd1 (by decide)
  have h2Db : 2*D ≤ B := by
    dsimp only [B]
    nlinarith only [Dsq,hD3,hd0]
  have h2D3b : 2*D^3 ≤ B := by dsimp only [B]; linarith only [pow_nonneg hd0.le 3]
  have h2D2b : 2*D^2 ≤ B := by
    dsimp only [B]
    nlinarith only [hD3, pow_nonneg hd0.le 3]
  exact normalize_conditioned_root F B x hB2
    (hx.trans (by linarith only [h2Db,hd0]))
    hroot
    ((inv_anti₀ (show 0 < 2*D by positivity) h2Db).trans hzlow)
    a b ha hb hab hbb (hXb.trans h2D2b) (hXc.trans h2D2b)
    ((inv_anti₀ (show 0 < 2*D^3 by positivity) h2D3b).trans hdetx)

private def modelPower (M : ℝ) : ℝ := 6*M^2

private def ex (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private theorem q_eq (q₀ u v r s t : ℝ) :
  quadraticGraph q₀ u v r s t = C q₀ + monomial (ex 0 1 0) u + monomial (ex 0 0 1) v +
    monomial (ex 0 2 0) (r/2) + monomial (ex 0 1 1) s + monomial (ex 0 0 2) (t/2) := rfl

private theorem compat_q_dy (q₀ u v r s t : ℝ) :
  pderiv 1 (quadraticGraph q₀ u v r s t) = C u + C r * X 1 + C s * X 2 := by
  have hu : ex 0 1 0 - Finsupp.single 1 1 = 0 := by ext i; fin_cases i <;> simp [ex]
  have hr : ex 0 2 0 - Finsupp.single 1 1 = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [ex]
  have hs : ex 0 1 1 - Finsupp.single 1 1 = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [ex]
  simp only [q_eq,map_add,pderiv_C,pderiv_monomial,hu,hr,hs]
  have hm (a b c : ℕ) : ex a b c 1 = b := by simp [ex]
  simp only [hm,Nat.cast_one,mul_one,Nat.cast_zero,mul_zero,map_zero,zero_add,add_zero,
    Nat.cast_ofNat,← C_apply]
  rw [show r / 2 * 2 = r by ring]
  exact congrArg₂ (fun (A B : Poly) => C u + A + B)
    (by rw [X,C_mul_monomial,mul_one]) (by rw [X,C_mul_monomial,mul_one])

private theorem compat_q_dz (q₀ u v r s t : ℝ) :
    pderiv 2 (quadraticGraph q₀ u v r s t) = C v + C s * X 1 + C t * X 2 := by
  have hu : ex 0 0 1 - Finsupp.single 2 1 = 0 := by ext i; fin_cases i <;> simp [ex]
  have ht : ex 0 0 2 - Finsupp.single 2 1 = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [ex]
  have hs : ex 0 1 1 - Finsupp.single 2 1 = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [ex]
  simp only [q_eq,map_add,pderiv_C,pderiv_monomial,hu,ht,hs]
  have hm (a b c : ℕ) : ex a b c 2 = c := by simp [ex]
  simp only [hm,Nat.cast_one,mul_one,Nat.cast_zero,mul_zero,map_zero,zero_add,add_zero,
    Nat.cast_ofNat,← C_apply]
  rw [show t / 2 * 2 = t by ring]
  exact congrArg₂ (fun (A B : Poly) => C v + A + B)
    (by rw [X,C_mul_monomial,mul_one]) (by rw [X,C_mul_monomial,mul_one])

private theorem model_actual_rows (a b c q₀ u v r s t l m x : ℝ) (ha : a ≠ 0) :
    let G := normalEquation (cubicNormalModel a b c q₀ u v r s t l m)
    firstAt G 0 0 0 x = 6*a ∧ firstAt G 0 0 1 x = -(6*a)*u ∧
    firstAt G 0 0 2 x = -(6*a)*v ∧
    (∀ i, secondAt G 0 0 0 i x = 0) ∧
    secondAt G 0 0 1 1 x = -(6*a)*r ∧
    secondAt G 0 0 1 2 x = -(6*a)*s ∧
    secondAt G 0 0 2 2 x = -(6*a)*t := by
  simp only
  let F₀ := cubicNormalModel a b c q₀ u v r s t l m
  let G := normalEquation F₀
  let Q := quadraticGraph (q₀-b/(3*a)) u v r s t
  have hmod : G = C (6*a)*(X 0-Q) :=
    PaperII.DerivativeReduction.model_second_normal_derivative _ _ _ _ _ _ _ _ _ _ _ ha
  have hg₀ : pderiv 0 G = C (6*a) :=
    PaperII.DerivativeReduction.model_normal_pivot _ _ _ _ _ _ _ _ _ _ _ ha
  have h1 : pderiv 1 Q = C u + C r * X 1 + C s * X 2 :=
    compat_q_dy _ _ _ _ _ _
  have h2 : pderiv 2 Q = C v + C s * X 1 + C t * X 2 :=
    compat_q_dz _ _ _ _ _ _
  have hg₁ : pderiv 1 G = -(C (6*a)*(C u + C r * X 1 + C s * X 2)) := by
    rw [hmod]
    simp only [pderiv_C_mul,map_sub,pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide),h1,
      zero_sub,mul_neg]
  have hg₂ : pderiv 2 G = -(C (6*a)*(C v + C s * X 1 + C t * X 2)) := by
    rw [hmod]
    simp only [pderiv_C_mul,map_sub,pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),h2,
      zero_sub,mul_neg]
  change firstAt G 0 0 0 x = 6*a ∧ firstAt G 0 0 1 x = -(6*a)*u ∧
    firstAt G 0 0 2 x = -(6*a)*v ∧
    (∀ i, secondAt G 0 0 0 i x = 0) ∧
    secondAt G 0 0 1 1 x = -(6*a)*r ∧
    secondAt G 0 0 1 2 x = -(6*a)*s ∧
    secondAt G 0 0 2 2 x = -(6*a)*t
  have hnormal (i : Fin 3) : secondAt G 0 0 0 i x = 0 := by
    rw [secondAt_commute G 0 0 x 0 i]
    simp [secondAt,hg₀,valueAt,pderiv_C]
  refine ⟨?_,?_,?_,hnormal,?_,?_,?_⟩
  · simp [firstAt,valueAt,hg₀]
  · simp [firstAt,valueAt,hg₁]
  · simp [firstAt,valueAt,hg₂]
  · simp [secondAt,valueAt,hg₁,pderiv_C_mul,
      pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  · simp [secondAt,valueAt,hg₂,pderiv_C_mul,
      pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  · simp [secondAt,valueAt,hg₂,pderiv_C_mul,
      pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide)]

private theorem first_sub_rows (F G : Poly) (x : ℝ) (i : Fin 3) :
    eval (![x,0,0] : PhysicalSpace) (pderiv i (pderiv 0 (pderiv 0 (F-G)))) =
      firstAt (normalEquation F) 0 0 i x - firstAt (normalEquation G) 0 0 i x := by
  simp [firstAt,valueAt,normalEquation,map_sub]

private theorem second_sub_rows (F G : Poly) (x : ℝ) (i j : Fin 3) :
    eval (![x,0,0] : PhysicalSpace) (pderiv i (pderiv j (pderiv 0 (pderiv 0 (F-G))))) =
      secondAt (normalEquation F) 0 0 i j x - secondAt (normalEquation G) 0 0 i j x := by
  simp [secondAt,valueAt,normalEquation,map_sub]

/-- Polynomial threshold chosen before the actual complete sextic phase. -/
def neighborhoodSize (M : ℝ) : ℝ :=
  ((1000*(modelPower M)^12) * rootDefectBound M)⁻¹

private theorem near_model_normalization
    (F : Poly) (a b c q₀ u v r s t l m M : ℝ) (hF : F.totalDegree ≤ 6) (hM : 2 ≤ M)
    (ha : 1/M ≤ |a|) (haM : |a| ≤ M) (hbM : |b| ≤ M) (hq₀ : |q₀| ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (hdet : 1/M ≤ |r*t-s^2|)
    (hclose : coefficientEuclideanNorm (coefficients 6 F -
      coefficients 6 (cubicNormalModel a b c q₀ u v r s t l m)) ≤ neighborhoodSize M) :
    let P := 4*(modelPower M)^3
    ∃ w ∈ normalizedFrames (normalEquation F) 0 0,
      let k := correction w
      k 4 = 0 ∧ k 5 = 0 ∧
      homogeneousSize (homogeneous k) + homogeneousSize (homogeneous k)⁻¹ ≤ 16 * P^5 ∧
      P⁻¹ ≤ |eval 0 (pderiv 0 (normalEquation (pullback w 0 0 F)))| ∧
      ((eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 1 (normalEquation (pullback w 0 0 F))))|)
       ∨ (eval 0 (pderiv 2 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F))))|)) := by
  let D := modelPower M
  let δ := neighborhoodSize M
  let E := rootDefectBound M * δ
  let F₀ := cubicNormalModel a b c q₀ u v r s t l m
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hM2 : M ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM1) hM0.le]
  have hD : 2 ≤ D := by
    dsimp only [D,modelPower]
    linarith only [hM,hM2]
  have hMD : M ≤ D := by
    dsimp only [D,modelPower]
    linarith only [hM,hM2]
  have hδ₀ : 0 ≤ δ := by dsimp [δ,neighborhoodSize,modelPower,rootDefectBound]; positivity
  have hE : E = (1000*D^12)⁻¹ := by
    dsimp only [δ,E,neighborhoodSize,D]
    have hh : rootDefectBound M ≠ 0 := by unfold rootDefectBound; positivity
    field_simp
    ring
  have hDM : M < 1000*D^12 := by
    have hd1 : 1 ≤ D := by linarith
    have hd12 := pow_le_pow_right₀ hd1 (show (1:ℕ) ≤ 12 by decide)
    rw [pow_one] at hd12
    nlinarith only [hMD,hd12,hD]
  have hsmall : E < 1/M := by
    rw [hE,one_div]
    exact inv_strictAnti₀ hM0 hDM
  have ha₀ : a ≠ 0 := abs_pos.mp ((by positivity : 0 < 1/M).trans_le ha)
  obtain ⟨x,_,hx,hroot,_,_,_,hj,hk⟩ := PaperII.DerivativeReduction.actual_root_persistence
    F a b c q₀ u v r s t l m M δ hF hM1 hδ₀ hsmall hclose ha haM hbM hq₀
  rw [show (3:ℝ)*M^2 = D/2 by dsimp [D,modelPower]; ring] at hx
  have hx' : |x| ≤ D := hx.trans (by linarith only [hD])
  have hroot' : valueAt (normalEquation F) 0 0 x = 0 := hroot
  have hID : D⁻¹ ≤ 1/M := by rw [one_div]; exact inv_anti₀ hM0 hMD
  have hdet' : D⁻¹ ≤ |r*t-s^2| := hID.trans hdet
  have hμ_lower : D⁻¹ ≤ |6*a| := by
    have hh : D⁻¹ ≤ |a| := hID.trans ha
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ))]
    linarith only [hh,abs_nonneg a]
  have hμ_upper : |6*a| ≤ D := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (6:ℝ))]
    dsimp only [D,modelPower]
    linarith only [haM,hM2]
  obtain ⟨hN₀,hY₀,hZ₀,hV₀,hYY₀,hYZ₀,hZZ₀⟩ := model_actual_rows a b c q₀ u v r s t l m x ha₀
  have hN := hj 0 0 0
  have hY := hj 1 0 0
  have hZ := hj 2 0 0
  have hYY := hk 1 1 0 0
  have hYZ := hk 1 2 0 0
  have hZZ := hk 2 2 0 0
  rw [first_sub_rows, hN₀] at hN
  rw [first_sub_rows, hY₀, neg_mul, sub_neg_eq_add] at hY
  rw [first_sub_rows, hZ₀, neg_mul, sub_neg_eq_add] at hZ
  rw [second_sub_rows,hYY₀,neg_mul,sub_neg_eq_add] at hYY
  rw [second_sub_rows,hYZ₀,neg_mul,sub_neg_eq_add] at hYZ
  rw [second_sub_rows,hZZ₀,neg_mul,sub_neg_eq_add] at hZZ
  have hz (i : Fin 3) : |secondAt (normalEquation F) 0 0 0 i x| ≤ E := by
    have h := hk 0 i 0 0
    rwa [second_sub_rows,hV₀ i,sub_zero] at h
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  exact normalize_small_jet_error F D x u v r s t (6*a) E hD hx'
    (hu.trans hMD) (hv.trans hMD) (hr.trans hMD) (hs.trans hMD) (ht.trans hMD)
    hdet' hμ_lower hμ_upper hE0 hE.le hroot' hN hY hZ hz hYY hYZ hZZ

private theorem neighborhood_exact_power (M : ℝ) (hM : 0 < M) :
    neighborhoodSize M = (1000 * 6^12 * 100000 * 3^6)⁻¹ * M⁻¹ ^ 36 := by
  unfold neighborhoodSize modelPower rootDefectBound
  field_simp
  ring

/-- II3618–3630. The correction is an actual right composition in U₀,
and the global twelve-frame count and exact transverse Jacobians apply to
all normalized frames at a fixed tangential center. -/
theorem inflection_normalization
    (F : Poly) (a b c q₀ u v r s t l m M : ℝ) (hF : F.totalDegree ≤ 6) (hM : 2 ≤ M)
    (ha : 1/M ≤ |a|) (haM : |a| ≤ M) (hbM : |b| ≤ M) (hq₀ : |q₀| ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (hdet : 1/M ≤ |r*t-s^2|)
    (hclose : coefficientEuclideanNorm (coefficients 6 F -
      coefficients 6 (cubicNormalModel a b c q₀ u v r s t l m)) ≤ neighborhoodSize M) :
    neighborhoodSize M = (1000 * 6^12 * 100000 * 3^6)⁻¹ * M⁻¹ ^ 36 ∧
    (let P := 4*(modelPower M)^3
     ∃ w ∈ normalizedFrames (normalEquation F) 0 0,
      let k := correction w
      k 4 = 0 ∧ k 5 = 0 ∧
      (∀ g x, originalUpperAffineEval (originalUpperAffineComp g k) x =
        originalUpperAffineEval g (framePoint w 0 0 x)) ∧
      homogeneousSize (homogeneous k) + homogeneousSize (homogeneous k)⁻¹ ≤ 16 * P^5 ∧
      eval 0 (normalEquation (pullback w 0 0 F)) = 0 ∧
      eval 0 (pderiv 1 (normalEquation (pullback w 0 0 F))) = 0 ∧
      eval 0 (pderiv 2 (normalEquation (pullback w 0 0 F))) = 0 ∧
      P⁻¹ ≤ |eval 0 (pderiv 0 (normalEquation (pullback w 0 0 F)))| ∧
      ((eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 1 (normalEquation (pullback w 0 0 F))))|)
       ∨ (eval 0 (pderiv 2 (pderiv 2 (normalEquation (pullback w 0 0 F)))) = 0 ∧
        (P^3)⁻¹ ≤ |eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w 0 0 F))))|))) ∧
    (∀ e f,
      let G := normalEquation F
      ((normalizedFrames G e f).Finite ∧ (normalizedFrames G e f).ncard ≤ 12) ∧
      ∀ w ∈ normalizedFrames G e f,
        DifferentiableAt ℝ (normalizationEquationsI G e f) w ∧
        DifferentiableAt ℝ (normalizationEquationsII G e f) w ∧
        |(ordinaryJacobian (normalizationEquationsI G e f) w).det| =
          |eval 0 (pderiv 0 (normalEquation (pullback w e f F)))|^3 *
            |eval 0 (pderiv 1 (pderiv 1 (normalEquation (pullback w e f F))))| ∧
        |(ordinaryJacobian (normalizationEquationsII G e f) w).det| =
          2 * |eval 0 (pderiv 0 (normalEquation (pullback w e f F)))|^3 *
            |eval 0 (pderiv 1 (pderiv 2 (normalEquation (pullback w e f F))))|) := by
  refine ⟨neighborhood_exact_power M (by linarith), ?_, inflection_frame_count_and_jacobians F hF⟩
  obtain ⟨w,hw,h₄,h₅,hm,hμ,hchart⟩ := near_model_normalization F a b c q₀ u v r s t l m M hF hM
    ha haM hbM hq₀ hu hv hr hs ht hdet hclose
  refine ⟨w,hw,h₄,h₅,?_,hm,?_,?_,?_,hμ,hchart⟩
  · intro g x
    rw [originalUpperAffineEval_comp,correction_readout]
  · simpa only [normalEquation_covariance] using hw.1
  · simpa only [normalEquation_covariance] using hw.2.2.1
  · simpa only [normalEquation_covariance] using hw.2.2.2.1

end PaperII.InflectionNormalization
