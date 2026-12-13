import PaperILean.PaperIIEndpointRanges
import PaperILean.AllDimAffinePullback
import PaperILean.OriginalGaussFixedFrameArea

/-! Paper II II4601–4616. The endpoint ranges start at the actual comparison
anchor. Seed and scalar preparation intersect in the same parameter
rectangle, and the common set is then transported to physical area. -/

noncomputable section

namespace PaperII.EndpointRangesWhole

open Set Filter MeasureTheory MvPolynomial
open PaperI PaperI.Preparation PaperI.GoodStrips
open PaperII.VOutputBand
open PaperII.EndpointRanges
open PaperII.OrdinaryScalarWidths
open scoped ENNReal Topology

/-- The relative horizontal coordinate while the original vertical parameter
is kept. The vertical subtraction is made in the relative frame itself. -/
private def anchorSeed (Γ : ℝ → ℝ) (p : Plane) (a : ℝ) (z : ℝ) : ℝ :=
  Γ z - p.1 - a * (z - p.2)

private def anchorUnshear (p : Plane) (a : ℝ) (q : Plane) : Plane :=
  (p.1 + a * (q.2 - p.2) + q.1, q.2)

private def anchorSlope (d : Plane → ℝ) (p q : Plane) : ℝ :=
  d (anchorUnshear p (d p) q) - d p

private theorem anchorUnshear_ribbon (Γ : ℝ → ℝ) (p : Plane) (a : ℝ) (q : Plane) :
    anchorUnshear p a (ribbonPoint (anchorSeed Γ p a) q) = ribbonPoint Γ q := by
  apply Prod.ext
  · dsimp [anchorUnshear, anchorSeed, ribbonPoint]
    ring
  · rfl

private theorem anchorSlope_ribbon (d : Plane → ℝ) (Γ : ℝ → ℝ) (p q : Plane) :
    anchorSlope d p (ribbonPoint (anchorSeed Γ p (d p)) q) = d (ribbonPoint Γ q) - d p := by
  simp only [anchorSlope, anchorUnshear_ribbon]

private theorem anchorSeed_deriv {Γ : ℝ → ℝ} {z : ℝ} (hΓ : DifferentiableAt ℝ Γ z)
    (p : Plane) (a : ℝ) : HasDerivAt (anchorSeed Γ p a) (deriv Γ z - a) z := by
  have hs := (((hasDerivAt_id z).sub_const p.2).const_mul a)
  simpa only [anchorSeed, mul_one] using (hΓ.hasDerivAt.sub_const p.1).sub hs

private theorem anchorSeed_higher {Γ : ℝ → ℝ} {L z : ℝ}
    (hz : z ∈ Ioo (-L) L) (hΓ : ∀ t ∈ Ioo (-L) L, DifferentiableAt ℝ Γ t)
    (p : Plane) (a : ℝ) (j : ℕ) (hj : 2 ≤ j) :
    iteratedDeriv j (anchorSeed Γ p a) z = iteratedDeriv j Γ z := by
  have h₀ : 0 < j - 1 := by omega
  have h₁ : j - 1 + 1 = j := by omega
  have he : deriv (anchorSeed Γ p a) =ᶠ[𝓝 z] (fun t => -a + deriv Γ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    rw [(anchorSeed_deriv (hΓ t ht) p a).deriv]
    ring
  have hstep (g : ℝ → ℝ) : iteratedDeriv j g = iteratedDeriv (j-1) (deriv g) := by
    rw [← iteratedDeriv_succ', h₁]
  rw [hstep, hstep, he.iteratedDeriv_eq, iteratedDeriv_const_add h₀]

private def shearLinear (a : ℝ) : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem shearLinear_apply (a : ℝ) (q : Plane) :
    shearLinear a q = (q.1 + a*q.2,q.2) := rfl

private theorem anchorUnshear_deriv (p q : Plane) (a : ℝ) :
    HasFDerivAt (anchorUnshear p a) (shearLinear a) q := by
  have h : anchorUnshear p a = fun r => ((p.1-a*p.2,0) : Plane) + shearLinear a r := by
    funext r
    apply Prod.ext
    · simp only [anchorUnshear, shearLinear_apply, Prod.fst_add]
      ring
    · simp [anchorUnshear, shearLinear_apply]
  rw [h]
  exact (shearLinear a).hasFDerivAt.const_add _

private theorem anchorSlope_deriv {d : Plane → ℝ} {p q : Plane}
    (hd : DifferentiableAt ℝ d (anchorUnshear p (d p) q)) :
    HasFDerivAt (anchorSlope d p)
      ((fderiv ℝ d (anchorUnshear p (d p) q)).comp (shearLinear (d p))) q := by
  exact (hd.hasFDerivAt.comp q (anchorUnshear_deriv p q (d p))).sub_const (d p)

private theorem anchorSlope_Y {d : Plane → ℝ} {p q : Plane}
    (hd : DifferentiableAt ℝ d (anchorUnshear p (d p) q)) :
    graphY (anchorSlope d p) q = graphY d (anchorUnshear p (d p) q) := by
  rw [graphY, graphPartial, (anchorSlope_deriv hd).fderiv, ContinuousLinearMap.comp_apply,
    shearLinear_apply, mul_zero, add_zero]
  rfl

private theorem anchorSlope_rate {d : Plane → ℝ} {p q : Plane}
    (hd : DifferentiableAt ℝ d (anchorUnshear p (d p) q)) :
    nullRate (anchorSlope d p) q = nullRate d (anchorUnshear p (d p) q) := by
  rw [nullRate, (anchorSlope_deriv hd).fderiv, ContinuousLinearMap.comp_apply,
    shearLinear_apply, anchorSlope, mul_one, sub_add_cancel]
  rfl

private theorem shiftedSlope_y {d : Plane → ℝ} {p : Plane} (a : ℝ)
    (hd : DifferentiableAt ℝ d p) :
    graphY (fun q => d q-a) p = graphY d p := by
  exact congrArg (fun g : Plane →L[ℝ] ℝ => g (1,0)) (hd.hasFDerivAt.sub_const a).fderiv

private theorem anchor_ribbon_ranges
    (Γ : ℝ → ℝ) (d : Plane → ℝ) (A L W : ℝ) (p : Plane) (τ₀ : ℝ)
    (hA : 1 ≤ A) (hW : 1 ≤ W) (hWL : W ≤ L)
    (hp : p.2 ∈ Ioo (-L) L) (ht : τ₀ ∈ Ioo (-W) W)
    (hΓ : ∀ z ∈ Ioo (-L) L, DifferentiableAt ℝ Γ z)
    (hd : ∀ q ∈ Rect (-L) L (-W) W, DifferentiableAt ℝ d (ribbonPoint Γ q))
    (hU : ∀ q ∈ Rect (-L) L (-W) W, |graphY d (ribbonPoint Γ q)| ≤ A)
    (hV : ∀ q ∈ Rect (-L) L (-W) W, |nullRate d (ribbonPoint Γ q)| ≤ A)
    (hE : ∀ q ∈ Rect (-L) L (-W) W, |ribbonDefect Γ d q| ≤ A*L)
    (hLen : |Γ p.2+τ₀-p.1| ≤ A*W)
    (hBridge : ∀ y ∈ Icc (min p.1 (Γ p.2+τ₀)) (max p.1 (Γ p.2+τ₀)),
      DifferentiableAt ℝ d (y,p.2) ∧ |graphY d (y,p.2)| ≤ A) :
    ∀ q ∈ Rect (-L) L (-W) W,
      |q.1| ≤ L ∧ |d (ribbonPoint Γ q)-d p| ≤ 8*A^2*L^2 ∧
      |anchorSeed Γ p (d p) q.1+q.2| ≤ 22*A^2*L^3 := by
  let H := anchorSeed Γ p (d p)
  let dR := anchorSlope d p
  have hLandingY : |H p.2 + τ₀| ≤ A * (1+W) := by
    have he : H p.2 + τ₀ = Γ p.2+τ₀-p.1 := by
      dsimp [H, anchorSeed]
      ring
    rw [he]
    exact hLen.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hStart : |(fun q : Plane => d q-d p) (p.1,p.2)| ≤ A := by
    simpa using (zero_le_one.trans hA : 0 ≤ A)
  have hLandingD := horizontal_bridge_slope (fun q : Plane => d q-d p) A W
    p.1 (Γ p.2+τ₀) p.2 (by linarith) hStart hLen
    (fun y hy => (hBridge y hy).1.sub_const (d p))
    (fun y hy => by rw [shiftedSlope_y _ (hBridge y hy).1]; exact (hBridge y hy).2)
  have hD₀ : |dR (ribbonPoint H (p.2,τ₀))| ≤ A^2*W+A := by
    change |anchorSlope d p (ribbonPoint (anchorSeed Γ p (d p)) (p.2,τ₀))| ≤ _
    rw [anchorSlope_ribbon]
    exact hLandingD
  have hReg (q : Plane) (hq : q ∈ Rect (-L) L (-W) W) :
      DifferentiableAt ℝ d (anchorUnshear p (d p) (ribbonPoint H q)) := by
    rw [show H = anchorSeed Γ p (d p) from rfl, anchorUnshear_ribbon]
    exact hd q hq
  have hDiffR (z : ℝ) (hz : z ∈ Ioo (-L) L) (t : ℝ) (ht' : t ∈ Ioo (-W) W) :
      DifferentiableAt ℝ dR (ribbonPoint H (z,t)) :=
    (anchorSlope_deriv (hReg (z,t) ⟨hz,ht'⟩)).differentiableAt
  have hUR (z : ℝ) (hz : z ∈ Ioo (-L) L) (t : ℝ) (ht' : t ∈ Ioo (-W) W) :
      |graphY dR (ribbonPoint H (z,t))| ≤ A := by
    rw [show dR = anchorSlope d p from rfl, anchorSlope_Y (hReg (z,t) ⟨hz,ht'⟩),
      show H = anchorSeed Γ p (d p) from rfl, anchorUnshear_ribbon]
    exact hU (z,t) ⟨hz,ht'⟩
  have hVR (z : ℝ) (hz : z ∈ Ioo (-L) L) (t : ℝ) (ht' : t ∈ Ioo (-W) W) :
      |nullRate dR (ribbonPoint H (z,t))| ≤ A := by
    rw [show dR = anchorSlope d p from rfl, anchorSlope_rate (hReg (z,t) ⟨hz,ht'⟩),
      show H = anchorSeed Γ p (d p) from rfl, anchorUnshear_ribbon]
    exact hV (z,t) ⟨hz,ht'⟩
  have hER (z : ℝ) (hz : z ∈ Ioo (-L) L) (t : ℝ) (ht' : t ∈ Ioo (-W) W) :
      |deriv H z - dR (ribbonPoint H (z,t))| ≤ A*L := by
    rw [show H = anchorSeed Γ p (d p) from rfl, (anchorSeed_deriv (hΓ z hz) p (d p)).deriv,
      show dR = anchorSlope d p from rfl, anchorSlope_ribbon, sub_sub_sub_cancel_right]
    exact hE (z,t) ⟨hz,ht'⟩
  have hRanges := reference_ribbon_ranges H dR L W A p.2 τ₀ (hW.trans hWL) (by linarith) hWL hA
    hp ht hD₀ hLandingY (fun z hz => (anchorSeed_deriv (hΓ z hz) p (d p)).differentiableAt)
    hDiffR hUR hVR hER
  intro q hq
  have h := hRanges q.1 hq.1 q.2 hq.2
  refine ⟨h.1,?_,h.2.2.1⟩
  have h' : |dR (ribbonPoint H q)| ≤ 8*A^2*L^2 := h.2.1
  simpa only [H, dR, anchorSlope_ribbon] using h'

/-- The tangent-normalized upper-affine frame with the selected null direction
as its third column. The order is the manuscript's `a,b,c,d,e,f`. -/
abbrev endpointFrame := PaperII.QuarticConnection.tangentFrame

/-- The original right-relative frame, expressed in the fixed frame. -/
def fixedEndpointFrame (fixed : Fin 6 → ℝ) (c d : Plane → ℝ) (p : Plane) :
    Fin 6 → ℝ :=
  originalUpperAffineComp (originalUpperAffineInv fixed) (endpointFrame c d p)

/-- The actual fixed-frame endpoint projection of the incidence calculation. -/
def fixedEndpointProjection (fixed : Fin 6 → ℝ) (c d : Plane → ℝ) (p : Plane) : Plane :=
  let g := fixedEndpointFrame fixed c d p
  (g 4 - g 3*g 5, g 5)

private theorem endpoint_relative_factorization (fixed : Fin 6 → ℝ)
    (c d : Plane → ℝ) (p q : Plane) :
    fixedEndpointFrame fixed c d q =
      originalUpperAffineComp (fixedEndpointFrame fixed c d p)
        (fixedEndpointFrame (endpointFrame c d p) c d q) := by
  let a := endpointFrame c d p
  let g := originalUpperAffineInv fixed
  let b := endpointFrame c d q
  change originalUpperAffineComp g b =
    originalUpperAffineComp (originalUpperAffineComp g a)
      (originalUpperAffineComp (originalUpperAffineInv a) b)
  rw [originalUpperAffineComp_assoc, ← originalUpperAffineComp_assoc a,
    (originalUpperAffineComp_inv a).2]
  have hz : originalUpperAffineComp 0 b = b := by
    ext i
    fin_cases i <;> simp [originalUpperAffineComp]
  rw [hz]

private theorem anchor_endpoint_readout (Γ : ℝ → ℝ) (c d : Plane → ℝ) (p q : Plane) :
    let g := fixedEndpointFrame (endpointFrame c d p) c d (ribbonPoint Γ q)
    g 3 = d (ribbonPoint Γ q) - d p ∧
      g 4 = anchorSeed Γ p (d p) q.1 + q.2 ∧
      g 5 = q.1-p.2 := by
  dsimp only
  constructor
  · simp [fixedEndpointFrame, originalUpperAffineComp, originalUpperAffineInv, endpointFrame, PaperII.QuarticConnection.tangentFrame]
    ring
  · constructor
    · simp [fixedEndpointFrame, originalUpperAffineComp, originalUpperAffineInv,
        endpointFrame, PaperII.QuarticConnection.tangentFrame, anchorSeed, ribbonPoint]
      ring
    · simp [fixedEndpointFrame, originalUpperAffineComp, originalUpperAffineInv,
        endpointFrame, PaperII.QuarticConnection.tangentFrame, ribbonPoint]
      ring

private theorem fixed_endpoint_ranges (Γ : ℝ → ℝ) (c d : Plane → ℝ) (fixed : Fin 6 → ℝ)
    (A L : ℝ) (hA : 1 ≤ A) (hL : 1 ≤ L) (p q : Plane)
    (hp : |p.2| ≤ L) (hq : |q.1| ≤ L)
    (hy : |anchorSeed Γ p (d p) q.1 + q.2| ≤ 22*A^2*L^3)
    (hd : |d (ribbonPoint Γ q) - d p| ≤ 8*A^2*L^2)
    (hcomparison : ∀ i, |fixedEndpointFrame fixed c d p i| ≤ A) :
    let g := fixedEndpointFrame fixed c d (ribbonPoint Γ q)
    |g 5| ≤ 2*A*(2*L) ∧ |g 4| ≤ 24*A^2*(2*L)^3 ∧ |g 3| ≤ 9*A^2*(2*L)^2 ∧
      |g 4 - g 3*g 5| ≤ 42*A^3*(2*L)^3 := by
  let k := fixedEndpointFrame fixed c d p
  let b := fixedEndpointFrame (endpointFrame c d p) c d (ribbonPoint Γ q)
  let g := fixedEndpointFrame fixed c d (ribbonPoint Γ q)
  have hb := anchor_endpoint_readout Γ c d p q
  change b 3 = _ ∧ b 4 = _ ∧ b 5 = _ at hb
  have hf : |b 5| ≤ 2*L := by
    rw [hb.2.2]
    exact (abs_sub _ _).trans (by linarith)
  have hy' : |b 4| ≤ 22*A^2*(2*L)^3 := by
    rw [hb.2.1]
    exact hy.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity))
  have hd' : |b 3| ≤ 8*A^2*(2*L)^2 := by
    rw [hb.1]
    exact hd.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity))
  have h := bounded_right_tangential_ranges A (2*L) (b 5) (b 4) (b 3) (k 5) (k 4) (k 3)
    hA (by linarith) hf hy' hd' (hcomparison 5) (hcomparison 4) (hcomparison 3)
  have hg : g = originalUpperAffineComp k b := endpoint_relative_factorization _ _ _ _ _
  have gf : g 5 = b 5 + k 5 := by rw [hg]; simp [originalUpperAffineComp,add_comm]
  have gy : g 4 = b 4 + k 4 + k 3 * b 5 := by rw [hg]; simp [originalUpperAffineComp,add_comm]
  have gd : g 3 = b 3 + k 3 := by rw [hg]; simp [originalUpperAffineComp,add_comm]
  change |g 5| ≤ _ ∧ |g 4| ≤ _ ∧ |g 3| ≤ _ ∧ |g 4-g 3*g 5| ≤ _
  rw [gf, gy, gd]
  exact h

/-- The affine substitution in the graph's value variable uses the same
fixed-format bounds as the original centerline. -/
private theorem anchor_centerline_format
    (Γ : ℝ → ℝ) (p : Plane) (a L : ℝ) (s D : ℕ)
    (G : Set (Fin 2 → ℝ)) (J : Finset (MvPolynomial (Fin 2) ℝ))
    (hc : J.card ≤ s) (hD : ∀ r ∈ J, r.totalDegree ≤ D) (hG : PolynomialSignDetermined J G)
    (hΓ : ∀ x ∈ Ioo (-L) L, ∀ y, ![x,y] ∈ G ↔ y = Γ x) :
    ∃ (H : Set (Fin 2 → ℝ)) (K : Finset (MvPolynomial (Fin 2) ℝ)),
      K.card ≤ s ∧ (∀ r ∈ K, r.totalDegree ≤ D) ∧ PolynomialSignDetermined K H ∧
        ∀ x ∈ Ioo (-L) L, ∀ y, ![x,y] ∈ H ↔ y = anchorSeed Γ p a x := by
  classical
  let b : Fin 2 → ℝ := ![0, p.1-a*p.2]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1,0; a,1]
  let pull := PaperI.AllDim.affinePolynomialMap b M
  let push := PaperI.AllDim.affinePoint b M
  let H := push ⁻¹' G
  let K := J.image pull
  refine ⟨H,K,Finset.card_image_le.trans hc,?_,?_,?_⟩
  · intro r hr
    obtain ⟨v,hv,hvr⟩ := Finset.mem_image.mp hr
    rw [← hvr]
    exact (PaperI.AllDim.affinePolynomialMap_degree b M v).trans (hD v hv)
  · intro x y h
    apply hG (push x) (push y)
    intro r hr
    simpa only [pull, push, PaperI.AllDim.eval_affinePolynomialMap] using
      h (pull r) (Finset.mem_image_of_mem pull hr)
  · intro x hx y
    have hp : push ![x,y] = ![x,y+p.1+a*(x-p.2)] := by
      ext i
      fin_cases i <;> simp [push, b, M, PaperI.AllDim.affinePoint, Fin.sum_univ_two] ; ring
    change push ![x,y] ∈ G ↔ _
    rw [hp, hΓ x hx]
    constructor <;> intro h
    · dsimp [anchorSeed]
      linarith
    · dsimp [anchorSeed] at h
      linarith

/-- The post-translation seed is the actual ribbon germ in the chosen
endpoint's null frame, with the original transverse level retained. -/
theorem recenteredSeed_frame_coordinates (Γ : ℝ → ℝ) (c d : Plane → ℝ) (q : Plane) (t : ℝ) :
    let p := ribbonPoint Γ q
    let x := originalUpperAffineEval (endpointFrame c d p)
      ![0, recenteredSeed Γ q.1 (d p) t, t]
    (x 1,x 2) = ribbonPoint Γ (q.1+t,q.2) := by
  dsimp only
  apply Prod.ext
  · simp [originalUpperAffineEval, endpointFrame, PaperII.QuarticConnection.tangentFrame, recenteredSeed, ribbonPoint]
    ring
  · simp [originalUpperAffineEval, endpointFrame, PaperII.QuarticConnection.tangentFrame, ribbonPoint]
    ring

private theorem absorb_polynomial_factor {P A K : ℝ} {a k C n : ℕ}
    (hP : 2 ≤ P) (hA : A = P^a) (hK : K ≤ (2:ℝ)^k)
    (hC : k + 4*a ≤ C) (hn : n ≤ 4) {b : ℝ} (hb : b ≤ K) :
    b*A^n ≤ P^C := by
  have hP₀ : 0 ≤ P := by linarith
  have hP₁ : 1 ≤ P := by linarith
  rw [hA, ← pow_mul]
  have hK' : b ≤ P^k := hb.trans (hK.trans (pow_le_pow_left₀ (by norm_num) hP k))
  have hn' : k + a*n ≤ C := by
    calc
      _ ≤ k + a*4 := Nat.add_le_add_left (Nat.mul_le_mul_left a hn) k
      _ ≤ C := by simpa only [mul_comm a 4] using hC
  exact ((mul_le_mul_of_nonneg_right hK' (pow_nonneg hP₀ _)).trans_eq (pow_add _ _ _).symm).trans
    (pow_le_pow_right₀ hP₁ hn')

private theorem widen_scalar_widths {P L W E : ℝ} {N a C : ℕ}
    (hP : 2 ≤ P) (hL : 1 ≤ L) (hW : 1 ≤ W) (hE : 0 ≤ E) (hC : a ≤ C)
    (φ lam : Plane → ℝ) (q : Plane)
    (hmix : ∀ i j, i+(j+1) ≤ N → |mixedJet φ i (j+1) q| ≤ P^a/(L^i*W^j))
    (hpure : ∀ i, i+1 ≤ N → |mixedJet φ (i+1) 0 q| ≤ P^a*L/L^i ∧
      |mixedJet φ (i+1) 0 q| ≤ P^a*(1+E)/L^i)
    (hnorm : ∀ i j, i+j ≤ N → |mixedJet lam i j q| ≤ P^a/(L^i*W^j)) :
    (∀ i j, i+(j+1) ≤ N → |mixedJet φ i (j+1) q| ≤ P^C/(L^i*W^j)) ∧
    (∀ i, i+1 ≤ N → |mixedJet φ (i+1) 0 q| ≤ P^C*L/L^i ∧
      |mixedJet φ (i+1) 0 q| ≤ P^C*(1+E)/L^i) ∧
    (∀ i j, i+j ≤ N → |mixedJet lam i j q| ≤ P^C/(L^i*W^j)) := by
  have hh : P^a ≤ P^C := pow_le_pow_right₀ (by linarith) hC
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact (hmix i j hij).trans (div_le_div_of_nonneg_right hh (by positivity))
  · intro i hi
    specialize hpure i hi
    exact ⟨hpure.1.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)),
      hpure.2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))⟩
  · intro i j hij
    exact (hnorm i j hij).trans (div_le_div_of_nonneg_right hh (by positivity))

/-- Paper II II4601–4616 with the fixed-frame coordinates read from the actual
relative upper-affine frame. The sole quantitative inputs are the source
format, admissible derivative bounds, and the bounded bridge/right comparison. -/
theorem endpoint_ranges_and_prepared_centerline_jets
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (sΓ DΓ sG dG N a : ℕ) :
    ∃ C : ℕ, ∀ (P L W : ℝ), 2 ≤ P → 1 ≤ W → W ≤ L →
    ∀ (F : MvPolynomial (Fin 3) ℝ), F.totalDegree ≤ 6 →
    ∀ (c d : Plane → ℝ) (Γ : ℝ → ℝ) (fixed : Fin 6 → ℝ) (p : Plane) (τ₀ : ℝ),
      let R := Rect (-L) L (-W) W
      let E := sSup ((fun q => |ribbonDefect Γ d q|) '' R)
      let φ := criticalScalar F c
      let lam := normalScalar F c
      (∀ z ∈ Ioo (-L) L, DifferentiableAt ℝ Γ z) →
      (∀ q ∈ R, DifferentiableAt ℝ c (ribbonPoint Γ q)) →
      (∀ q ∈ R, DifferentiableAt ℝ d (ribbonPoint Γ q)) →
      (∀ q ∈ R, MvPolynomial.eval (PaperII.QuarticConnection.graphLift c (ribbonPoint Γ q))
        (MvPolynomial.pderiv 0 F) = 0) →
      (∃ (G : Set (Fin 2 → ℝ)) (J : Finset (MvPolynomial (Fin 2) ℝ)),
        J.card ≤ sΓ ∧ (∀ r ∈ J, r.totalDegree ≤ DΓ) ∧ PolynomialSignDetermined J G ∧
        ∀ z ∈ Ioo (-L) L, ∀ y, ![z,y] ∈ G ↔ y = Γ z) →
      OriginalScalarFormat sG dG (φ ∘ ribbonPoint Γ) R →
      OriginalScalarFormat sG dG (lam ∘ ribbonPoint Γ) R →
      (∀ q ∈ R, |graphY φ (ribbonPoint Γ q)| ≤ P^a ∧
        |nullGradient φ d (ribbonPoint Γ q)| ≤ P^a ∧ |lam (ribbonPoint Γ q)| ≤ P^a) →
      (∀ q ∈ R, |graphY d (ribbonPoint Γ q)| ≤ P^a) →
      (∀ q ∈ R, |nullRate d (ribbonPoint Γ q)| ≤ P^a) →
      (∀ q ∈ R, |ribbonDefect Γ d q| ≤ P^a*L) →
      p.2 ∈ Ioo (-L) L → τ₀ ∈ Ioo (-W) W →
      |Γ p.2+τ₀-p.1| ≤ P^a*W →
      (∀ y ∈ Icc (min p.1 (Γ p.2+τ₀)) (max p.1 (Γ p.2+τ₀)),
        DifferentiableAt ℝ d (y,p.2) ∧ |graphY d (y,p.2)| ≤ P^a) →
      (∀ i, |fixedEndpointFrame fixed c d p i| ≤ P^a) →
      (∀ q ∈ R, let g := fixedEndpointFrame fixed c d (ribbonPoint Γ q)
        |g 5| ≤ P^C*L ∧ |g 3| ≤ P^C*L^2 ∧ |g 4| ≤ P^C*L^3 ∧ |g 4-g 3*g 5| ≤ P^C*L^3) ∧
      volume ((fixedEndpointProjection fixed c d ∘ ribbonPoint Γ) '' R) ≤
        ENNReal.ofReal (P^C*L^4) ∧
      (∃ V : Set Plane, MeasurableSet V ∧ V ⊆ R ∧
        MeasurableSet (ribbonPoint Γ '' V) ∧ ENNReal.ofReal (L*W/2) ≤ volume (ribbonPoint Γ '' V) ∧
        ∀ q ∈ V,
          (∀ j : ℕ, 2 ≤ j → j ≤ 12 → |iteratedDeriv j Γ q.1| ≤ P^C*L^3/L^j) ∧
          (∀ i j, i+(j+1) ≤ N →
            |mixedJet (φ ∘ ribbonPoint Γ) i (j+1) q| ≤ P^C/(L^i*W^j)) ∧
          (∀ i, i+1 ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*L/L^i ∧
            |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*(1+E)/L^i) ∧
          (∀ i j, i+j ≤ N → |mixedJet (lam ∘ ribbonPoint Γ) i j q| ≤ P^C/(L^i*W^j))) ∧
      (∀ q ∈ R, let seed := recenteredSeed Γ q.1 (d (ribbonPoint Γ q))
        deriv seed 0 = ribbonDefect Γ d q ∧ |deriv seed 0| ≤ P^C*L ∧
          ∀ j : ℕ, 2 ≤ j → iteratedDeriv j seed 0 = iteratedDeriv j Γ q.1) := by
  obtain ⟨C₀,hC₀,hPrepare⟩ := prepared_centerline_intersection hDD hCell hHardt hQE hNash sΓ DΓ
  obtain ⟨C₁,hWidths⟩ := ordinary_scalar_widths hDD hCell hHardt hQE hNash sG dG N a
  let K : ℝ := max 5376 (22*C₀)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  let C := max C₁ (k+4*a)
  refine ⟨C,?_⟩
  intro P L W hP hW hWL F hF c d Γ fixed p τ₀
  dsimp only
  intro hΓ hc hd hroot hformatΓ hformatφ hformatLam hscalar hU hV hE hp ht hLen hBridge hcomp
  let R := Rect (-L) L (-W) W
  let A := P^a
  let E := sSup ((fun q => |ribbonDefect Γ d q|) '' R)
  let φ := criticalScalar F c ∘ ribbonPoint Γ
  let lam := normalScalar F c ∘ ribbonPoint Γ
  have hA : 1 ≤ A := one_le_pow₀ (by linarith)
  have hL : 1 ≤ L := hW.trans hWL
  have hL₀ : 0 < L := by positivity
  have hW₀ : 0 < W := by positivity
  have hBig : (5376:ℝ) ≤ K := le_max_left _ _
  have hCoeff (b : ℝ) (n : ℕ) (hn : n ≤ 4) (hb : b ≤ K) : b*A^n ≤ P^C :=
    absorb_polynomial_factor hP rfl hk.le (le_max_right C₁ (k+4*a)) hn hb
  have hAbsZ {z : ℝ} (hz : z ∈ Ioo (-L) L) : |z| ≤ L := abs_le.mpr ⟨hz.1.le,hz.2.le⟩
  have hA1 : A ≤ P^C := by simpa using hCoeff 1 1 (by norm_num) ((by norm_num : (1:ℝ) ≤ 5376).trans hBig)
  have hRanges := anchor_ribbon_ranges Γ d A L W p τ₀ hA hW hWL hp ht hΓ hd hU hV hE hLen hBridge
  have hFixed (q : Plane) (hq : q ∈ R) :=
    fixed_endpoint_ranges Γ c d fixed A L hA hL p q (hAbsZ hp) (hRanges q hq).1
      (hRanges q hq).2.2 (hRanges q hq).2.1 hcomp
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq
    have hf := hCoeff 4 1 (by norm_num) ((by norm_num : (4:ℝ) ≤ 5376).trans hBig)
    have hd' := hCoeff 36 2 (by norm_num) ((by norm_num : (36:ℝ) ≤ 5376).trans hBig)
    have hy := hCoeff 192 2 (by norm_num) ((by norm_num : (192:ℝ) ≤ 5376).trans hBig)
    have hη := hCoeff 336 3 (by norm_num) ((by norm_num : (336:ℝ) ≤ 5376).trans hBig)
    obtain ⟨hf',hy',hd'',hη'⟩ := hFixed q hq
    refine ⟨?_,?_,?_,?_⟩
    · exact hf'.trans ((by ring : 2*A*(2*L) = (4*A^1)*L).le.trans
        (mul_le_mul_of_nonneg_right hf (by positivity)))
    · exact hd''.trans ((by ring : 9*A^2*(2*L)^2 = (36*A^2)*L^2).le.trans
        (mul_le_mul_of_nonneg_right hd' (by positivity)))
    · exact hy'.trans ((by ring : 24*A^2*(2*L)^3 = (192*A^2)*L^3).le.trans
        (mul_le_mul_of_nonneg_right hy (by positivity)))
    · exact hη'.trans ((by ring : 42*A^3*(2*L)^3 = (336*A^3)*L^3).le.trans
        (mul_le_mul_of_nonneg_right hη (by positivity)))
  · have hproj : volume ((fixedEndpointProjection fixed c d ∘ ribbonPoint Γ) '' R) ≤
        ENNReal.ofReal (336*A^4*(2*L)^4) := by
      apply fixed_frame_candidate_area hA (by linarith : 1 ≤ 2*L)
      rintro _ ⟨q,hq,rfl⟩
      have hf := hFixed q hq
      exact ⟨hf.2.2.2,hf.1⟩
    refine hproj.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show 336*A^4*(2*L)^4 = (5376*A^4)*L^4 by ring]
    exact mul_le_mul_of_nonneg_right (hCoeff 5376 4 le_rfl hBig) (by positivity)
  · have hΓR : ∀ q ∈ R, DifferentiableAt ℝ Γ q.1 := fun q hq => hΓ q.1 hq.1
    have hΓc : ContinuousOn Γ (Ioo (-L) L) := fun z hz => (hΓ z hz).continuousAt.continuousWithinAt
    obtain ⟨U,hUm,hUR,_,hUa,hUjets⟩ := hWidths P L W hP hW hWL F hF c d Γ
      hΓR hc hroot hformatφ hformatLam hscalar hE
    have hUarea : ENNReal.ofReal (L*W) ≤ volume U := by
      rw [← (ribbon_image_area Γ L W hΓc hUm hUR).2]
      exact hUa
    let H := anchorSeed Γ p (d p)
    obtain ⟨G,J,hJc,hJd,hG,hread⟩ := hformatΓ
    obtain ⟨G₀,J₀,hJ₀c,hJ₀d,hG₀,hread₀⟩ := anchor_centerline_format Γ p (d p) L sΓ DΓ G J
      hJc hJd hG hread
    have hHb : ∀ z ∈ Ioo (-L) L, |H z| ≤ 22*A^2*L^3 := by
      intro z hz
      have hzero : (0:ℝ) ∈ Ioo (-W) W := ⟨by linarith,hW₀⟩
      simpa only [H, add_zero] using (hRanges (z,0) ⟨hz,hzero⟩).2.2
    obtain ⟨V,hVm,hVU,hVa,hVjets⟩ := hPrepare H L W A hL hW hA
      G₀ J₀ hJ₀c hJ₀d hG₀ hread₀ hHb U hUm hUR hUarea
    have hVR : V ⊆ R := hVU.trans hUR
    obtain ⟨hVphys,hVeq⟩ := ribbon_image_area Γ L W hΓc hVm hVR
    refine ⟨V,hVm,hVR,hVphys,hVeq.symm ▸ hVa,?_⟩
    intro q hq
    have hqR := hVR hq
    have hqU := hVU hq
    have hE₀ : 0 ≤ E := by
      exact (abs_nonneg (ribbonDefect Γ d q)).trans
        (le_csSup ⟨P^a*L, by rintro _ ⟨x,hx,rfl⟩; exact hE x hx⟩ ⟨q,hqR,rfl⟩)
    have hwidth := hUjets q hqU
    refine ⟨?_,widen_scalar_widths hP hL hW hE₀ (le_max_left C₁ (k+4*a)) φ lam q
      hwidth.1 hwidth.2.1 hwidth.2.2⟩
    intro j hj₀ hj₁
    have hj := hVjets q hq j hj₀ hj₁
    rw [show H = anchorSeed Γ p (d p) from rfl, anchorSeed_higher hqR.1 hΓ p (d p) j hj₀] at hj
    refine hj.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [show C₀*(22*A^2*L^3) = (22*C₀*A^2)*L^3 by ring]
    exact mul_le_mul_of_nonneg_right (hCoeff (22*C₀) 2 (by norm_num) (le_max_right _ _)) (by positivity)
  · intro q hq
    have he := recenteredSeed_first (d₀ := d (ribbonPoint Γ q)) (hΓ q.1 hq.1)
    change deriv (recenteredSeed Γ q.1 (d (ribbonPoint Γ q))) 0 = ribbonDefect Γ d q at he
    refine ⟨he,?_,fun j hj => recenteredSeed_higher hq.1 hΓ hj⟩
    rw [he]
    exact (hE q hq).trans (mul_le_mul_of_nonneg_right hA1 (by positivity))

end PaperII.EndpointRangesWhole
