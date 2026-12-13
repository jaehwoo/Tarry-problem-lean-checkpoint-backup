import PaperILean.PaperIIVOutputBand
import PaperILean.PaperIIOrdinaryScalarWidths
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

open Set MeasureTheory
open scoped ENNReal Topology

noncomputable section
namespace PaperII.EndpointRanges

open PaperII.VOutputBand
open PaperI PaperI.Preparation PaperI.GoodStrips

private def ribbonPoint (Γ : ℝ → ℝ) (ξ τ : ℝ) : GraphPlane := (Γ ξ + τ, ξ)

private def nullDirectional (d : GraphPlane → ℝ) (p : GraphPlane) : ℝ :=
  fderiv ℝ d p (d p,1)

private theorem graph_horizontal {d : GraphPlane → ℝ} {y z τ : ℝ}
    (hd : DifferentiableAt ℝ d (y + τ,z)) :
    deriv (fun t => d (y+t,z)) τ = graphY d (y+τ,z) := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 τ := hasDerivAt_id τ
  have hp : HasDerivAt (fun t => (y+t,z)) ((1,0) : GraphPlane) τ :=
    (HasDerivAt.const_add y hid).prodMk (hasDerivAt_const τ z)
  exact (hd.hasFDerivAt.comp_hasDerivAt τ hp).deriv

private theorem graph_longitudinal {Γ : ℝ → ℝ} {d : GraphPlane → ℝ} {ξ τ : ℝ}
    (hΓ : DifferentiableAt ℝ Γ ξ) (hd : DifferentiableAt ℝ d (ribbonPoint Γ ξ τ)) :
    deriv (fun s => d (ribbonPoint Γ s τ)) ξ = nullDirectional d (ribbonPoint Γ ξ τ) +
      (deriv Γ ξ - d (ribbonPoint Γ ξ τ)) * graphY d (ribbonPoint Γ ξ τ) := by
  have hp : HasDerivAt (fun s => (Γ s + τ,s)) ((deriv Γ ξ, 1) : GraphPlane) ξ :=
    (HasDerivAt.add_const τ hΓ.hasDerivAt).prodMk (hasDerivAt_id ξ)
  change deriv (fun s => d (Γ s + τ,s)) ξ = _
  have hd' : DifferentiableAt ℝ d (Γ ξ + τ,ξ) := hd
  have hc := HasFDerivAt.comp_hasDerivAt_of_eq ξ hd'.hasFDerivAt hp rfl
  change deriv (d ∘ fun s => (Γ s + τ,s)) ξ = _
  rw [hc.deriv]
  let p := ribbonPoint Γ ξ τ
  change fderiv ℝ d p (deriv Γ ξ,1) = _
  have hv : ((deriv Γ ξ,1) : GraphPlane) = (d p,1) +
      (deriv Γ ξ - d p) • ((1,0) : GraphPlane) := by ext <;> simp
  rw [hv, map_add, map_smul, smul_eq_mul]
  rfl

private theorem abs_bound_from_deriv {f : ℝ → ℝ} {a b x y C : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hd : ∀ z ∈ Ioo a b, DifferentiableAt ℝ f z)
    (hC : ∀ z ∈ Ioo a b, |deriv f z| ≤ C) :
    |f y - f x| ≤ C * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le hd
      (fun z hz => by rw [Real.norm_eq_abs]; exact hC z hz) hx hy

private theorem abs_sub_bound {x y A : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A) : |x-y| ≤ 2*A := by
  exact (abs_sub x y).trans (by linarith)

private theorem abs_le_of_diff_le {x y M N : ℝ} (hx : |x-y| ≤ M) (hy : |y| ≤ N) : |x| ≤ M+N := by
  calc
    _ = |(x-y)+y| := by ring_nf
    _ ≤ |x-y| + |y| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

/-- The actual horizontal admissible bridge gives a slope bound for its
landing point, independently of bridge orientation and including zero length. -/
theorem horizontal_bridge_slope (d : GraphPlane → ℝ) (A W y₀ y₁ z : ℝ)
    (hA : 0 ≤ A) (hclose : |d (y₀,z)| ≤ A) (hlen : |y₁-y₀| ≤ A*W)
    (hd : ∀ y ∈ Icc (min y₀ y₁) (max y₀ y₁), DifferentiableAt ℝ d (y,z))
    (hY : ∀ y ∈ Icc (min y₀ y₁) (max y₀ y₁), |graphY d (y,z)| ≤ A) :
    |d (y₁,z)| ≤ A^2*W+A := by
  have hdiff (y : ℝ) (hy : y ∈ Icc (min y₀ y₁) (max y₀ y₁)) :
      DifferentiableAt ℝ (fun y => d (y,z)) y :=
    (hd y hy).comp y (differentiableAt_id.prodMk (differentiableAt_const z))
  have hder (y : ℝ) (hy : y ∈ Icc (min y₀ y₁) (max y₀ y₁)) :
      ‖deriv (fun y => d (y,z)) y‖ ≤ A := by
    have h := graph_horizontal (y := 0) (z := z) (τ := y) (by simpa only [zero_add] using hd y hy)
    have h' := (show deriv (fun y => d (y,z)) y = graphY d (y,z) by simpa only [zero_add] using h)
    rw [h',Real.norm_eq_abs]
    exact hY y hy
  have hb := (convex_Icc (min y₀ y₁) (max y₀ y₁)).norm_image_sub_le_of_norm_deriv_le
    hdiff hder ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hb
  exact abs_le_of_diff_le (hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hlen hA])) hclose

/-- Coordinate bounds relative to the actual horizontal landing standardization.
The initial sizes allow the preceding bounded comparison and horizontal bridge. -/
theorem reference_ribbon_ranges (Γ : ℝ → ℝ) (d : GraphPlane → ℝ) (L W A ξ₀ τ₀ : ℝ)
    (hL : 1 ≤ L) (_hW : 0 < W) (hWL : W ≤ L) (hA : 1 ≤ A)
    (hξ₀ : ξ₀ ∈ Ioo (-L) L) (hτ₀ : τ₀ ∈ Ioo (-W) W)
    (hinit : |d (ribbonPoint Γ ξ₀ τ₀)| ≤ A^2*W+A)
    (hinitY : |Γ ξ₀ + τ₀| ≤ A * (1+W))
    (hΓ : ∀ ξ ∈ Ioo (-L) L, DifferentiableAt ℝ Γ ξ)
    (hd : ∀ ξ ∈ Ioo (-L) L, ∀ τ ∈ Ioo (-W) W, DifferentiableAt ℝ d (ribbonPoint Γ ξ τ))
    (hU : ∀ ξ ∈ Ioo (-L) L, ∀ τ ∈ Ioo (-W) W, |graphY d (ribbonPoint Γ ξ τ)| ≤ A)
    (hV : ∀ ξ ∈ Ioo (-L) L, ∀ τ ∈ Ioo (-W) W, |nullDirectional d (ribbonPoint Γ ξ τ)| ≤ A)
    (hE : ∀ ξ ∈ Ioo (-L) L, ∀ τ ∈ Ioo (-W) W, |deriv Γ ξ - d (ribbonPoint Γ ξ τ)| ≤ A*L) :
    ∀ ξ ∈ Ioo (-L) L, ∀ τ ∈ Ioo (-W) W,
      |ξ| ≤ L ∧ |d (ribbonPoint Γ ξ τ)| ≤ 8*A^2*L^2 ∧
      |Γ ξ + τ| ≤ 22*A^2*L^3 ∧ |Γ ξ + τ - d (ribbonPoint Γ ξ τ)*ξ| ≤ 30*A^2*L^3 := by
  have hA0 : 0 ≤ A := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hlξ (x : ℝ) (hx : x ∈ Ioo (-L) L) : |x| ≤ L := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  have hlτ (x : ℝ) (hx : x ∈ Ioo (-W) W) : |x| ≤ W := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  have hslope_reference (ξ : ℝ) (hξ : ξ ∈ Ioo (-L) L) :
      |d (ribbonPoint Γ ξ τ₀)| ≤ 6*A^2*L^2 := by
    have hdiff : ∀ x ∈ Ioo (-L) L, DifferentiableAt ℝ (fun s => d (ribbonPoint Γ s τ₀)) x := by
      intro x hx
      have hp : DifferentiableAt ℝ (fun s => (Γ s + τ₀,s)) x :=
        ((hΓ x hx).add_const τ₀).prodMk differentiableAt_id
      have hd' : DifferentiableAt ℝ d ((fun s => (Γ s + τ₀,s)) x) := hd x hx τ₀ hτ₀
      exact DifferentiableAt.comp (f := fun s => (Γ s + τ₀,s)) x hd' hp
    have hder : ∀ x ∈ Ioo (-L) L, |deriv (fun s => d (ribbonPoint Γ s τ₀)) x| ≤ 2*A^2*L := by
      intro x hx
      rw [graph_longitudinal (hΓ x hx) (hd x hx τ₀ hτ₀)]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      have hmul := mul_le_mul (hE x hx τ₀ hτ₀) (hU x hx τ₀ hτ₀) (abs_nonneg _) (mul_nonneg hA0 hL0)
      have hAL : A ≤ A^2*L := by
        nlinarith [mul_le_mul_of_nonneg_left hA hA0,
          mul_le_mul_of_nonneg_left hL (sq_nonneg A)]
      linarith [hV x hx τ₀ hτ₀]
    have hsub := abs_bound_from_deriv hξ₀ hξ hdiff hder
    have hscale := mul_le_mul_of_nonneg_left (abs_sub_bound (hlξ ξ hξ) (hlξ ξ₀ hξ₀))
      (show 0 ≤ 2*A^2*L by positivity)
    have hw := mul_le_mul_of_nonneg_left hWL (sq_nonneg A)
    have hl := mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg A) hL0)
    have ha := mul_le_mul_of_nonneg_left hA hA0
    exact (abs_le_of_diff_le (hsub.trans hscale) hinit).trans (by nlinarith)
  have hslope (ξ : ℝ) (hξ : ξ ∈ Ioo (-L) L) (τ : ℝ) (hτ : τ ∈ Ioo (-W) W) :
      |d (ribbonPoint Γ ξ τ)| ≤ 8*A^2*L^2 := by
    have hdiff : ∀ t ∈ Ioo (-W) W, DifferentiableAt ℝ (fun t => d (ribbonPoint Γ ξ t)) t := by
      intro t ht
      apply (hd ξ hξ t ht).comp t
      exact (differentiableAt_id.const_add (Γ ξ)).prodMk (differentiableAt_const ξ)
    have hder : ∀ t ∈ Ioo (-W) W, |deriv (fun t => d (ribbonPoint Γ ξ t)) t| ≤ A := by
      intro t ht
      rw [show (fun t => d (ribbonPoint Γ ξ t)) = fun t => d (Γ ξ+t,ξ) from rfl,
        graph_horizontal (hd ξ hξ t ht)]
      exact hU ξ hξ t ht
    have hsub := abs_bound_from_deriv hτ₀ hτ hdiff hder
    have hscale := mul_le_mul_of_nonneg_left (abs_sub_bound (hlτ τ hτ) (hlτ τ₀ hτ₀)) hA0
    have hw := mul_le_mul_of_nonneg_left hWL hA0
    have hAl := mul_le_mul_of_nonneg_right hA (mul_nonneg hA0 hL0)
    have hL2 := mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg A) hL0)
    exact (abs_le_of_diff_le (hsub.trans hscale) (hslope_reference ξ hξ)).trans (by nlinarith)
  have hΓder (ξ : ℝ) (hξ : ξ ∈ Ioo (-L) L) : |deriv Γ ξ| ≤ 9*A^2*L^2 := by
    have hS := hslope ξ hξ τ₀ hτ₀
    have hAl := mul_le_mul_of_nonneg_right hA (mul_nonneg hA0 hL0)
    have hL2 := mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg A) hL0)
    exact (abs_le_of_diff_le (hE ξ hξ τ₀ hτ₀) hS).trans (by nlinarith)
  intro ξ hξ τ hτ
  have hcurve := abs_bound_from_deriv hξ₀ hξ hΓ hΓder
  have hstep : |Γ ξ - Γ ξ₀| ≤ 18*A^2*L^3 := hcurve.trans (by
    apply (mul_le_mul_of_nonneg_left (abs_sub_bound (hlξ ξ hξ) (hlξ ξ₀ hξ₀)) (by positivity)).trans
    ring_nf; exact le_rfl)
  have hTstep := abs_sub_bound (hlτ τ hτ) (hlτ τ₀ hτ₀)
  have hwrite : Γ ξ + τ = (Γ ξ - Γ ξ₀) + ((τ-τ₀)+(Γ ξ₀+τ₀)) := by ring
  have hy : |Γ ξ + τ| ≤ 22*A^2*L^3 := by
    rw [hwrite]
    have ht := (abs_add_le (τ-τ₀) (Γ ξ₀+τ₀)).trans (add_le_add hTstep hinitY)
    apply (abs_add_le _ _).trans (add_le_add hstep ht) |>.trans
    have hAL := mul_le_mul_of_nonneg_right hA (mul_nonneg hA0 hL0)
    have hL2 := mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg A) hL0)
    have hL3 := mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg A) (sq_nonneg L))
    have hAW := mul_le_mul_of_nonneg_left hWL hA0
    have hA1 := mul_le_mul_of_nonneg_left hL hA0
    have hLA := mul_le_mul_of_nonneg_right hA hL0
    nlinarith
  have hdval := hslope ξ hξ τ hτ
  refine ⟨hlξ ξ hξ, hdval, hy, ?_⟩
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hm := mul_le_mul hdval (hlξ ξ hξ) (abs_nonneg _) (show 0 ≤ 8*A^2*L^2 by positivity)
  nlinarith [hy]


/-- Tangential coordinates and actual graph slope after a bounded right
comparison. The parameter y₀ is its transverse translation, f₀ its longitudinal
translation, and a₀ its upper-triangular tangential shear. -/
theorem bounded_right_tangential_ranges
    (A L ξ y d f₀ y₀ a₀ : ℝ) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hξ : |ξ| ≤ L) (hy : |y| ≤ 22*A^2*L^3) (hd : |d| ≤ 8*A^2*L^2)
    (hf₀ : |f₀| ≤ A) (hy₀ : |y₀| ≤ A) (ha₀ : |a₀| ≤ A) :
    let f := ξ+f₀
    let y' := y+y₀+a₀*ξ
    let d' := d+a₀
    |f| ≤ 2*A*L ∧ |y'| ≤ 24*A^2*L^3 ∧ |d'| ≤ 9*A^2*L^2 ∧
      |y'-d'*f| ≤ 42*A^3*L^3 := by
  dsimp only
  have hA0 : 0 ≤ A := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hAL : A ≤ A*L := by nlinarith
  have hLA : L ≤ A*L := by nlinarith
  have hAA : A ≤ A^2 := by nlinarith
  have hAL2 : A^2 ≤ A^2*L^2 := by
    have hL2 : 1 ≤ L^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg A)]
  have h23 : A^2*L^2 ≤ A^2*L^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg A) (sq_nonneg L))]
  have h12 : A*L ≤ A^2*L^2 := by
    have hmul := mul_le_mul_of_nonneg_right hA (mul_nonneg hA0 hL0)
    have hLmul := mul_le_mul_of_nonneg_left hL (mul_nonneg (sq_nonneg A) hL0)
    nlinarith
  have hfg := (abs_add_le ξ f₀).trans (add_le_add hξ hf₀)
  have hf : |ξ+f₀| ≤ 2*A*L := hfg.trans (by linarith)
  have hds := (abs_add_le d a₀).trans (add_le_add hd ha₀)
  have hds' : |d+a₀| ≤ 9*A^2*L^2 := hds.trans (by nlinarith)
  have hm : |a₀*ξ| ≤ A*L := by
    rw [abs_mul]
    exact mul_le_mul ha₀ hξ (abs_nonneg _) hA0
  have hys := (abs_add_le (y+y₀) (a₀*ξ)).trans
    (add_le_add ((abs_add_le y y₀).trans (add_le_add hy hy₀)) hm)
  have hys' : |y+y₀+a₀*ξ| ≤ 24*A^2*L^3 := hys.trans (by nlinarith)
  refine ⟨hf,hys',hds',?_⟩
  have hmd : |(d+a₀)*(ξ+f₀)| ≤ 18*A^3*L^3 := by
    rw [abs_mul]
    exact (mul_le_mul hds' hf (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hp : A^2*L^3 ≤ A^3*L^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ A^2*L^3 by positivity)]
  exact ((abs_sub _ _).trans (add_le_add hys' hmd)).trans (by linarith)

theorem fixed_frame_candidate_area {A L : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) (E : Set (ℝ × ℝ))
    (hE : ∀ x ∈ E, |x.1| ≤ 42*A^3*L^3 ∧ |x.2| ≤ 2*A*L) :
    volume E ≤ ENNReal.ofReal (336*A^4*L^4) := by
  let A₁ := 42*A^3*L^3
  let A₂ := 2*A*L
  have hsub : E ⊆ Icc (-A₁) A₁ ×ˢ Icc (-A₂) A₂ := by
    intro x hx
    exact ⟨abs_le.mp (hE x hx).1,abs_le.mp (hE x hx).2⟩
  apply (measure_mono hsub).trans
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (show 0 ≤ A₁ - (-A₁) by
      have hA0 : 0 ≤ A := by linarith
      have hL0 : 0 ≤ L := by linarith
      have hp : 0 ≤ A₁ := by dsimp [A₁]; positivity
      linarith)]
  unfold A₁ A₂
  apply le_of_eq
  congr 1
  ring

/-- The actual new seed at a given endpoint, in the point's null shear. -/
def recenteredSeed (Γ : ℝ → ℝ) (ξ₀ d₀ : ℝ) : ℝ → ℝ :=
  fun ξ => Γ (ξ₀ + ξ) - Γ ξ₀ - d₀*ξ

theorem recenteredSeed_first {Γ : ℝ → ℝ} {ξ₀ d₀ : ℝ}
    (hΓ : DifferentiableAt ℝ Γ ξ₀) :
    deriv (recenteredSeed Γ ξ₀ d₀) 0 = deriv Γ ξ₀ - d₀ := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hshift : HasDerivAt (fun t : ℝ => ξ₀+t) 1 0 := HasDerivAt.const_add ξ₀ hid
  have ha : HasDerivAt (fun t => Γ (ξ₀+t)) (deriv Γ ξ₀) 0 := by
    rw [← mul_one (deriv Γ ξ₀)]
    exact HasDerivAt.comp_of_eq 0 hΓ.hasDerivAt hshift (add_zero ξ₀).symm
  have hb : HasDerivAt (fun t : ℝ => d₀*t) d₀ 0 := by
    simpa only [mul_one] using HasDerivAt.const_mul d₀ hid
  have h := HasDerivAt.sub (HasDerivAt.sub_const (Γ ξ₀) ha) hb
  exact h.deriv


/-- Intersect preparation on the full rectangle with a given area-`LW` set. -/
private theorem intersect_jet_good_set
    (L W : ℝ) (hL : 0 < L) (hW : 0 < W)
    (U : Set (ℝ × ℝ)) (hUm : MeasurableSet U)
    (hUR : U ⊆ Rect (-L) L (-W) W) (hUarea : ENNReal.ofReal (L*W) ≤ volume U)
    (G : Set (ℝ × ℝ)) (hGm : MeasurableSet G)
    (hGbad : volume (Rect (-L) L (-W) W \ G) ≤ ENNReal.ofReal (L*W/2)) :
    MeasurableSet (U ∩ G) ∧ ENNReal.ofReal (L*W/2) ≤ volume (U ∩ G) := by
  let V := U ∩ G
  have hVmeas : MeasurableSet V := hUm.inter hGm
  have hVsub : V ⊆ U := inter_subset_left
  refine ⟨hVmeas,?_⟩
  have hS : U \ V ⊆ Rect (-L) L (-W) W \ G := by
    intro q hq
    exact ⟨hUR hq.1,fun h => hq.2 ⟨hq.1,h⟩⟩
  have hbad : volume (U \ V) ≤ ENNReal.ofReal (L*W/2) := (measure_mono hS).trans hGbad
  have hpartition : volume (U \ V) + volume V = volume U := by
    have h := measure_diff_add_inter (μ := (volume : Measure (ℝ × ℝ))) U hVmeas
    rw [inter_eq_right.mpr hVsub] at h
    exact h
  have hvol : ENNReal.ofReal (L*W/2) + ENNReal.ofReal (L*W/2) ≤
      ENNReal.ofReal (L*W/2) + volume V := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ L * W / 2) (by positivity : 0 ≤ L * W / 2)]
    have hsum : L*W/2+L*W/2 = L*W := by ring
    rw [hsum]
    rw [← hpartition] at hUarea
    exact hUarea.trans (add_le_add_right hbad _)
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hvol

private def liftCenterlineCoordinates : Fin 2 → Fin 3 := ![0,2]

private theorem liftCenterlineCoordinates_vector (x t z : ℝ) :
    (![x,t,z] : Fin 3 → ℝ) ∘ liftCenterlineCoordinates = ![x,z] := by
  ext i
  fin_cases i <;> rfl

/-- The graph after adding a free transverse coordinate has the original
number and degree of defining polynomials. -/
private theorem lift_centerline_format
    (s d : ℕ) (G : Set (Fin 2 → ℝ)) (J : Finset (MvPolynomial (Fin 2) ℝ))
    (hJc : J.card ≤ s) (hJd : ∀ q ∈ J, q.totalDegree ≤ d)
    (hG : PolynomialSignDetermined J G) :
    ∃ H : Finset (MvPolynomial (Fin 3) ℝ), H.card ≤ s ∧
      (∀ q ∈ H, q.totalDegree ≤ d) ∧
      PolynomialSignDetermined H {p | p ∘ liftCenterlineCoordinates ∈ G} := by
  classical
  let H := J.image (MvPolynomial.rename liftCenterlineCoordinates)
  refine ⟨H,Finset.card_image_le.trans hJc,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hJd p hp)
  · intro p q hp
    apply hG
    intro f hf
    have he := hp _ (Finset.mem_image_of_mem _ hf)
    simpa only [MvPolynomial.eval_rename] using he

/-- Prepare the actual centerline itself on the rectangle. Its longitudinal
amplitude is proportional to `L³`, so the same estimates hold without a smooth
extension or separate sign description for its derivative. -/
theorem prepared_centerline_intersection
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (s d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Γ : ℝ → ℝ) (L W A : ℝ), 1 ≤ L → 1 ≤ W → 1 ≤ A →
    ∀ (G : Set (Fin 2 → ℝ)) (J : Finset (MvPolynomial (Fin 2) ℝ)),
      J.card ≤ s → (∀ p ∈ J, p.totalDegree ≤ d) → PolynomialSignDetermined J G →
      (∀ x ∈ Ioo (-L) L, ∀ z, ![x,z] ∈ G ↔ z = Γ x) →
      (∀ x ∈ Ioo (-L) L, |Γ x| ≤ 22*A^2*L^3) →
      ∀ (U : Set (ℝ × ℝ)), MeasurableSet U → U ⊆ Rect (-L) L (-W) W →
        ENNReal.ofReal (L*W) ≤ volume U →
      ∃ V : Set (ℝ × ℝ), MeasurableSet V ∧ V ⊆ U ∧
        ENNReal.ofReal (L*W/2) ≤ volume V ∧
        ∀ q ∈ V, ∀ j : ℕ, 2 ≤ j → j ≤ 12 →
          |iteratedDeriv j Γ q.1| ≤ C*(22*A^2*L^3)/L^j := by
  obtain ⟨D,hD,hprep⟩ := derivative_good_points_fixed_format hDD hCell hHardt hQE hNash
    (ι := Unit) 0 0 s d 12
  let C := D*(1/(1/8:ℝ))^(4*12)
  have hC : 1 ≤ C := by
    exact one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num))
  refine ⟨C,hC,?_⟩
  intro Γ L W A hL hW hA G J hJc hJd hG hgraph hΓ U hUm hUR hUarea
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < W := by linarith
  have hAs : 0 ≤ A := by linarith
  have hAmp : 0 ≤ 22*A^2*L^3 := by positivity
  obtain ⟨H,hHc,hHd,hH⟩ := lift_centerline_format s d G J hJc hJd hG
  let G' : Set (Fin 3 → ℝ) := {p | p ∘ liftCenterlineCoordinates ∈ G}
  let R := Rect (-L) L (-W) W
  have hsign : PolynomialSignDetermined (∅ : Finset (MvPolynomial (Fin 2) ℝ)) univ := by
    intro _ _ _; simp
  have hread (i : Unit) (q : ℝ × ℝ) (hq : q ∈ R) (w : ℝ) :
      ![q.1,q.2,w] ∈ G' ↔ w = Γ q.1 := by
    change (![q.1,q.2,w] : Fin 3 → ℝ) ∘ liftCenterlineCoordinates ∈ G ↔ _
    rw [liftCenterlineCoordinates_vector]
    exact hgraph q.1 hq.1 w
  obtain ⟨V,hVm,_hVR,hVbad,hVder⟩ := hprep univ ∅ (by simp) (by simp) hsign
    (fun _ => G') (fun _ => H) (fun _ => hHc) (fun _ => hHd) (fun _ => hH)
    (fun _ q => Γ q.1) (fun _ => 22*A^2*L^3) (-L) L (-W) W
    (by linarith) (by linarith) hread (fun _ => hAmp) (fun _ q hq => hΓ q.1 hq.2.1)
    (1/8) (by norm_num) (by norm_num)
  have hbad : volume (R \ V) ≤ ENNReal.ofReal (L*W/2) := by
    have he : (1/8:ℝ)*(L-(-L))*(W-(-W)) = L*W/2 := by ring
    rw [← he]
    simpa only [mem_univ,setOf_true,univ_inter] using hVbad
  obtain ⟨hUVm,hUVarea⟩ := intersect_jet_good_set L W hL0 hW0 U hUm hUR hUarea V hVm hbad
  refine ⟨U ∩ V,hUVm,inter_subset_left,hUVarea,?_⟩
  intro q hq j _hj₀ hj
  have h := hVder q hq.2 () j 0 (by simpa using hj)
  change |mixedJet (fun p : ℝ × ℝ => Γ p.1) j 0 q| ≤ _ at h
  rw [mixedJet_zero_right,horizontalJet_eq_iteratedDeriv,pow_zero,mul_one] at h
  refine h.trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hC) hAmp)
    (by positivity) (pow_le_pow_left₀ hL0.le (by linarith) _)

/-- At an interior point an affine subtraction only changes the first seed
derivative. The eventual equality uses ordinary differentiability of Γ
on the interval, with no higher differentiability premise. -/
theorem recenteredSeed_higher {Γ : ℝ → ℝ} {a b ξ₀ d₀ : ℝ} {j : ℕ}
    (hξ₀ : ξ₀ ∈ Ioo a b) (hΓ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ Γ x)
    (hj : 2 ≤ j) :
    iteratedDeriv j (recenteredSeed Γ ξ₀ d₀) 0 = iteratedDeriv j Γ ξ₀ := by
  have hn : 0 < j-1 := by omega
  have hjs : j-1+1 = j := by omega
  have hω : {t : ℝ | ξ₀+t ∈ Ioo a b} ∈ 𝓝 (0:ℝ) := by
    exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by simpa using hξ₀))
  have he : deriv (recenteredSeed Γ ξ₀ d₀) =ᶠ[𝓝 (0:ℝ)]
      fun t => -(d₀) + deriv Γ (ξ₀+t) := by
    filter_upwards [hω] with t ht
    have ha : HasDerivAt (fun x => Γ (ξ₀+x)) (deriv Γ (ξ₀+t)) t := by
      rw [← mul_one (deriv Γ (ξ₀+t))]
      exact HasDerivAt.comp t (hΓ (ξ₀+t) ht).hasDerivAt
        (HasDerivAt.const_add ξ₀ (hasDerivAt_id t))
    have hb : HasDerivAt (fun x : ℝ => d₀*x) d₀ t := by
      simpa only [mul_one] using HasDerivAt.const_mul d₀ (hasDerivAt_id t)
    have hh := ((ha.sub_const (Γ ξ₀)).sub hb).deriv
    rw [show deriv (recenteredSeed Γ ξ₀ d₀) t =
      deriv (fun x => Γ (ξ₀+x) - Γ ξ₀ - d₀*x) t from rfl,hh]
    ring
  have hs (f : ℝ → ℝ) : iteratedDeriv j f = iteratedDeriv (j-1) (deriv f) := by
    rw [← iteratedDeriv_succ',hjs]
  rw [hs,hs,he.iteratedDeriv_eq,iteratedDeriv_const_add hn,
    iteratedDeriv_comp_const_add]
  simp only [add_zero]

end PaperII.EndpointRanges
