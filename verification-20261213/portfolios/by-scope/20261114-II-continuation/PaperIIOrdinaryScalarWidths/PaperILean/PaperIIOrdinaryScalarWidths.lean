import PaperILean.GoodStripFixedFormat
import PaperILean.PaperIIVOutputBand
import PaperILean.PaperIIQuarticConnection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Prod

/-! II4584–4596. The three functions prepared on the actual rectangle are the
transverse derivative, the longitudinal derivative, and the normal scalar.
Their amplitudes are kept distinct through joint preparation. -/

noncomputable section

namespace PaperII.OrdinaryScalarWidths

open Set Filter MeasureTheory FirstOrder
open PaperI PaperI.Preparation PaperI.GoodStrips
open PaperII.VOutputBand
open scoped ContDiff ENNReal Topology

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev Plane := ℝ × ℝ

def ribbonPoint (Γ : ℝ → ℝ) (q : Plane) : Plane := (Γ q.1 + q.2, q.1)

def ribbonDefect (Γ : ℝ → ℝ) (d : Plane → ℝ) (q : Plane) : ℝ :=
  deriv Γ q.1 - d (ribbonPoint Γ q)

def nullGradient (φ d : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ φ p (d p, 1)

/-- The phase and normal scalar are evaluated on the original selected graph. -/
def criticalScalar (F : MvPolynomial (Fin 3) ℝ) (c : Plane → ℝ) (p : Plane) : ℝ :=
  MvPolynomial.eval (PaperII.QuarticConnection.graphLift c p) F

def normalScalar (F : MvPolynomial (Fin 3) ℝ) (c : Plane → ℝ) : Plane → ℝ :=
  criticalScalar (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 F)) c

private theorem linear_coordinates (A : Plane →L[ℝ] ℝ) (u v : ℝ) :
    A (u,v) = u * A (1,0) + v * A (0,1) := by
  have hv : ((u,v) : Plane) = u • ((1,0) : Plane) + v • ((0,1) : Plane) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem ribbon_derivY (φ : Plane → ℝ) (Γ : ℝ → ℝ) (q : Plane)
    (hφ : DifferentiableAt ℝ φ (ribbonPoint Γ q)) :
    derivY (φ ∘ ribbonPoint Γ) q = graphY φ (ribbonPoint Γ q) := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 q.2 := hasDerivAt_id q.2
  have hs : HasDerivAt (fun t => (Γ q.1 + t, q.1)) ((1,0) : Plane) q.2 :=
    (HasDerivAt.const_add (Γ q.1) hid).prodMk (hasDerivAt_const q.2 q.1)
  exact (hφ.hasFDerivAt.comp_hasDerivAt q.2 hs).deriv

private theorem ribbon_derivX (φ d : Plane → ℝ) (Γ : ℝ → ℝ) (q : Plane)
    (hφ : DifferentiableAt ℝ φ (ribbonPoint Γ q)) (hΓ : DifferentiableAt ℝ Γ q.1) :
    derivX (φ ∘ ribbonPoint Γ) q =
      nullGradient φ d (ribbonPoint Γ q) + ribbonDefect Γ d q * graphY φ (ribbonPoint Γ q) := by
  have hs : HasDerivAt (fun t => (Γ t + q.2, t)) ((deriv Γ q.1,1) : Plane) q.1 :=
    (HasDerivAt.add_const q.2 hΓ.hasDerivAt).prodMk (hasDerivAt_id q.1)
  change deriv (fun t => φ (Γ t + q.2,t)) q.1 = _
  have hφ' : DifferentiableAt ℝ φ (Γ q.1 + q.2,q.1) := hφ
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq q.1 hφ'.hasFDerivAt hs rfl
  change deriv (φ ∘ fun t => (Γ t + q.2,t)) q.1 = _
  rw [hcomp.deriv]
  change fderiv ℝ φ (ribbonPoint Γ q) (deriv Γ q.1,1) = _
  rw [ribbonDefect, nullGradient, graphY, graphPartial]
  rw [linear_coordinates (fderiv ℝ φ (ribbonPoint Γ q)) (deriv Γ q.1) 1,
    linear_coordinates (fderiv ℝ φ (ribbonPoint Γ q)) (d (ribbonPoint Γ q)) 1]
  ring

private def evaluateCLM (v : Plane) : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ v

private theorem derivX_read (f : Plane → ℝ) (q : Plane) (hf : DifferentiableAt ℝ f q) :
    derivX f q = fderiv ℝ f q (1,0) := by
  have h : HasDerivAt (fun x : ℝ => (x,q.2)) ((1,0) : Plane) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.1 h).deriv

private theorem derivY_read (f : Plane → ℝ) (q : Plane) (hf : DifferentiableAt ℝ f q) :
    derivY f q = fderiv ℝ f q (0,1) := by
  have h : HasDerivAt (fun y : ℝ => (q.1,y)) ((0,1) : Plane) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.2 h).deriv

private theorem derivX_eventuallyEq {f g : Plane → ℝ} {q : Plane}
    (h : f =ᶠ[𝓝 q] g) : derivX f q = derivX g q := by
  exact (h.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto).deriv_eq

private theorem derivY_eventuallyEq {f g : Plane → ℝ} {q : Plane}
    (h : f =ᶠ[𝓝 q] g) : derivY f q = derivY g q := by
  exact (h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto).deriv_eq

private theorem evalCLM_comp_at (f : Plane → ℝ) (q v : Plane)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) q) :
    HasFDerivAt (fun r => fderiv ℝ f r v)
      ((evaluateCLM v).comp (fderiv ℝ (fderiv ℝ f) q)) q :=
  (evaluateCLM v).hasFDerivAt.comp q hf.hasFDerivAt

private theorem second_partials_commute {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (q : Plane) (hq : q ∈ U) :
    derivX (derivY f) q = derivY (derivX f) q := by
  have hsm : ContDiffAt ℝ ∞ f q := hf.contDiffAt (hU.mem_nhds hq)
  have hff : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hsm.fderiv_right (m := 1) (by exact mod_cast (show (1 : WithTop ℕ∞) + 1 ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from by norm_cast))).differentiableAt le_rfl
  have hdiff (v : Plane) : HasFDerivAt (fun r => fderiv ℝ f r v)
      ((evaluateCLM v).comp (fderiv ℝ (fderiv ℝ f) q)) q := evalCLM_comp_at f q v hff
  have hY : derivY f =ᶠ[𝓝 q] fun r => fderiv ℝ f r (0,1) := by
    filter_upwards [hU.mem_nhds hq] with r hr
    exact derivY_read f r ((hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp))
  have hX : derivX f =ᶠ[𝓝 q] fun r => fderiv ℝ f r (1,0) := by
    filter_upwards [hU.mem_nhds hq] with r hr
    exact derivX_read f r ((hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp))
  rw [derivX_eventuallyEq hY, derivY_eventuallyEq hX,
    derivX_read _ q (hdiff (0,1)).differentiableAt, derivY_read _ q (hdiff (1,0)).differentiableAt,
    (hdiff (0,1)).fderiv, (hdiff (1,0)).fderiv]
  have hs : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  exact (hsm.isSymmSndFDerivAt hs).eq (1,0) (0,1)

private theorem horizontal_derivY_commute {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (a : ℕ) :
    EqOn (horizontalJet (derivY f) a) (derivY (horizontalJet f a)) U := by
  induction a with
  | zero => intro q hq; rfl
  | succ a ih =>
    intro q hq
    rw [horizontalJet_succ, horizontalJet_succ,
      derivX_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hq,ih⟩)]
    exact second_partials_commute hU (contDiffOn_horizontalJet hU hf a) q hq

private theorem mixedJet_congr_right {f g : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (he : EqOn f g U) (b : ℕ) : EqOn (derivY^[b] f) (derivY^[b] g) U := by
  induction b with
  | zero => exact he
  | succ b ih =>
    intro q hq
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact derivY_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hq,ih⟩)

private theorem mixedJet_prepare {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (a b : ℕ) :
    EqOn (mixedJet (derivY f) a b) (mixedJet f a (b+1)) U := by
  unfold mixedJet
  rw [Function.iterate_succ_apply]
  exact mixedJet_congr_right hU (horizontal_derivY_commute hU hf a) b

private theorem longitudinalJet_prepare (f : Plane → ℝ) (a : ℕ) :
    mixedJet (derivX f) a 0 = mixedJet f (a+1) 0 := by
  simp only [mixedJet_zero_right,horizontalJet]
  exact (Function.iterate_succ_apply derivX a f).symm

/-- Actual nonconstant degree-six scalar index lists, in (long, short) order. -/
def gridRows : Finset (ℕ × ℕ) :=
  ((Finset.range 7).product (Finset.range 7)).erase (0,0)

def weightedRows : Finset (ℕ × ℕ) :=
  ((((Finset.range 13).product (Finset.range 7)).filter (fun r => r.1 + 2*r.2 ≤ 12))).erase (0,0)

theorem sextic_scalar_row_counts :
    gridRows.card = 48 ∧ weightedRows.card = 48 ∧
    (gridRows.filter (·.2 = 0)).card = 6 ∧ (weightedRows.filter (·.2 = 0)).card = 12 ∧
    (gridRows.filter (·.2 ≠ 0)).card = 42 := by decide

private theorem ribbon_derivX_bound (φ d : Plane → ℝ) (Γ : ℝ → ℝ) (q : Plane)
    (hφ : DifferentiableAt ℝ φ (ribbonPoint Γ q)) (hΓ : DifferentiableAt ℝ Γ q.1)
    (A E : ℝ) (hY : |graphY φ (ribbonPoint Γ q)| ≤ A)
    (hZ : |nullGradient φ d (ribbonPoint Γ q)| ≤ A) (hE : |ribbonDefect Γ d q| ≤ E) :
    |derivX (φ ∘ ribbonPoint Γ) q| ≤ A * (1+E) := by
  have hA := (abs_nonneg _).trans hY
  rw [ribbon_derivX φ d Γ q hφ hΓ]
  calc
    _ ≤ |nullGradient φ d (ribbonPoint Γ q)| + |ribbonDefect Γ d q * graphY φ (ribbonPoint Γ q)| := abs_add_le _ _
    _ ≤ A + E * A := by
      rw [abs_mul]
      exact add_le_add hZ (mul_le_mul hE hY (abs_nonneg _) ((abs_nonneg _).trans hE))
    _ = _ := by ring

private theorem dominant_width_denominator (L W : ℝ) (hL : 0 < L) (hW : 0 < W) (i j : ℕ) :
    L^i * W^j ≤ ((L-(-L))^i) * ((W-(-W))^j) := by
  apply mul_le_mul (pow_le_pow_left₀ hL.le (by linarith) i)
    (pow_le_pow_left₀ hW.le (by linarith) j) (by positivity)
  exact pow_nonneg (by linarith) i

private theorem bound_with_scales (D A L W : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hL : 0 < L) (hW : 0 < W) (i j : ℕ) :
    D*A/((L-(-L))^i * (W-(-W))^j) ≤ D*A/(L^i*W^j) :=
  div_le_div_of_nonneg_left (mul_nonneg hD hA) (by positivity)
    (dominant_width_denominator L W hL hW i j)

private theorem rectangle_volume {L W : ℝ} (hL : 0 ≤ L) :
    volume (Rect (-L) L (-W) W) = ENNReal.ofReal ((L-(-L))*(W-(-W))) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (by linarith))]

private theorem good_area {L W : ℝ} (hL : 0 < L) (hW : 0 < W) {G V : Set Plane}
    (hG : MeasurableSet G) (hGV : G ⊆ Rect (-L) L (-W) W)
    (hGbad : volume (Rect (-L) L (-W) W \ G) ≤ ENNReal.ofReal ((1/2)*(L-(-L))*(W-(-W))))
    (hV : MeasurableSet V) (hVbad : volume (Rect (-L) L (-W) W \ V) = 0) :
    ENNReal.ofReal (L*W) ≤ volume (G ∩ V) := by
  let R := Rect (-L) L (-W) W
  have hnull : volume (G \ (G ∩ V)) = 0 := by
    apply measure_mono_null (t := R \ V) _ hVbad
    intro z hz
    exact ⟨hGV hz.1,fun h => hz.2 ⟨hz.1,h⟩⟩
  have hGmeas : volume G ≤ ENNReal.ofReal ((L-(-L))*(W-(-W))) :=
    (measure_mono hGV).trans_eq (rectangle_volume hL.le)
  have hbfinite : volume (R \ G) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGbad
  have hGfinite : volume G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGmeas
  have hset : (G \ (G ∩ V)) ∪ (G ∩ V) = G := by ext z; simp
  have hu : volume ((G \ (G ∩ V)) ∪ (G ∩ V)) = volume (G ∩ V) := by
    rw [measure_union disjoint_sdiff_left (hG.inter hV), hnull, zero_add]
  have hUvolume : volume (G ∩ V) = volume G := ((congrArg (volume : Set Plane → ℝ≥0∞) hset).symm.trans hu).symm
  rw [hUvolume]
  have hpartition : (R \ G) ∪ G = R := by
    ext z
    by_cases hz : z ∈ G
    · exact (iff_of_true (Or.inr hz) (hGV hz))
    · simp [hz]
  have hprod : 0 ≤ (L-(-L))*(W-(-W)) := mul_nonneg (by linarith) (by linarith)
  have hhalfprod : 0 ≤ (1/2)*(L-(-L))*(W-(-W)) := mul_nonneg (by linarith) (by linarith)
  have ht : (volume (R \ G)).toReal + (volume G).toReal = (L-(-L))*(W-(-W)) := by
    rw [← ENNReal.toReal_add hbfinite hGfinite, ← measure_union disjoint_sdiff_left hG,
      hpartition, rectangle_volume hL.le, ENNReal.toReal_ofReal hprod]
  have hbad : (volume (R \ G)).toReal ≤ (1/2)*(L-(-L))*(W-(-W)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hGbad
    rw [ENNReal.toReal_ofReal hhalfprod] at h
    exact h
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hGfinite).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  nlinarith only [ht,hbad,mul_nonneg hL.le hW.le]

/-- The actual three input scalars, in transverse, longitudinal, and normal order. -/
def preparationScalars (φ lam : Plane → ℝ) (Γ : ℝ → ℝ) : Fin 3 → Plane → ℝ :=
  ![derivY (φ ∘ ribbonPoint Γ), derivX (φ ∘ ribbonPoint Γ), lam ∘ ribbonPoint Γ]

private def preparationAmplitudes (A E : ℝ) : Fin 3 → ℝ := ![A,A*(1+E),A]

private theorem abs_defect_le_sSup (Γ : ℝ → ℝ) (d : Plane → ℝ) {R : Set Plane} {m : ℝ}
    (hb : ∀ q ∈ R, |ribbonDefect Γ d q| ≤ m) (q : Plane) (hq : q ∈ R) :
    |ribbonDefect Γ d q| ≤ sSup ((fun p => |ribbonDefect Γ d p|) '' R) :=
  le_csSup ⟨m, by rintro _ ⟨z,hz,rfl⟩; exact hb z hz⟩ ⟨q,hq,rfl⟩

private theorem sSup_defect_bounds (Γ : ℝ → ℝ) (d : Plane → ℝ) (L W m : ℝ)
    (hL : 0 < L) (hW : 0 < W)
    (hb : ∀ q ∈ Rect (-L) L (-W) W, |ribbonDefect Γ d q| ≤ m) :
    let E := sSup ((fun p => |ribbonDefect Γ d p|) '' Rect (-L) L (-W) W)
    0 ≤ E ∧ E ≤ m := by
  let R := Rect (-L) L (-W) W
  have hz : ((0,0) : Plane) ∈ R := by
    have hx : (0:ℝ) ∈ Ioo (-L) L := ⟨by linarith,hL⟩
    have hy : (0:ℝ) ∈ Ioo (-W) W := ⟨by linarith,hW⟩
    exact ⟨hx,hy⟩
  exact ⟨(abs_nonneg _).trans (abs_defect_le_sSup Γ d hb _ hz),
    csSup_le ⟨_,(0,0),hz,rfl⟩ (by rintro _ ⟨q,hq,rfl⟩; exact hb q hq)⟩

private theorem widths_auxiliary (D A E L W : ℝ) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hL : 0 < L) (hW : 0 < W)
    (φ lam : Plane → ℝ) (Γ : ℝ → ℝ) (N : ℕ) (q : Plane)
    (V : Set Plane) (hV : IsOpen V) (hq : q ∈ V) (hφ : ContDiffOn ℝ ∞ (φ ∘ ribbonPoint Γ) V)
    (hjet : ∀ a : Fin 3, ∀ i j, i+j ≤ N →
      |mixedJet (preparationScalars φ lam Γ a) i j q| ≤
        D * preparationAmplitudes A E a / ((L-(-L))^i * (W-(-W))^j)) :
    (∀ i j, i + (j+1) ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) i (j+1) q| ≤ D*A/(L^i*W^j)) ∧
    (∀ i, i+1 ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ D*A*(1+E)/L^i) ∧
    (∀ i j, i+j ≤ N → |mixedJet (lam ∘ ribbonPoint Γ) i j q| ≤ D*A/(L^i*W^j)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rw [← mixedJet_prepare hV hφ i j hq]
    have h := hjet 0 i j (by omega)
    exact h.trans (bound_with_scales D A L W hD hA hL hW i j)
  · intro i hi
    rw [← longitudinalJet_prepare]
    have h := hjet 1 i 0 (by omega)
    have hb := h.trans (bound_with_scales D (A*(1+E)) L W hD (by positivity) hL hW i 0)
    simpa only [pow_zero,mul_one,mul_assoc] using hb
  · intro i j hij
    have h := hjet 2 i j hij
    exact h.trans (bound_with_scales D A L W hD hA hL hW i j)

/-- Original rectangle derivative preparation, with definite amplitude and uniform
polynomial exponents chosen before the phase, ribbon, and shear. The fixed-format
hypotheses concern the actual composed scalar graphs. -/
theorem ordinary_scalar_widths_core
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (sG dG N a : ℕ) :
    ∃ C : ℕ, ∀ (P L W : ℝ), 2 ≤ P → 1 ≤ W → W ≤ L →
    ∀ (φ lam d : Plane → ℝ) (Γ : ℝ → ℝ),
      let R := Rect (-L) L (-W) W
      let E := sSup ((fun p => |ribbonDefect Γ d p|) '' R)
      (∀ p ∈ R, DifferentiableAt ℝ Γ p.1) →
      (∀ p ∈ R, DifferentiableAt ℝ φ (ribbonPoint Γ p)) →
      HasPolynomialSignDescription (scalarGraph (φ ∘ ribbonPoint Γ) R) →
      (∀ p ∈ R, |graphY φ (ribbonPoint Γ p)| ≤ P^a ∧
        |nullGradient φ d (ribbonPoint Γ p)| ≤ P^a ∧ |lam (ribbonPoint Γ p)| ≤ P^a) →
      (∀ p ∈ R, |ribbonDefect Γ d p| ≤ P^a*L) →
      ∀ (G : Fin 3 → Set (Fin 3 → ℝ)) (J : Fin 3 → Finset (MvPolynomial (Fin 3) ℝ)),
      (∀ i, (J i).card ≤ sG) → (∀ i f, f ∈ J i → f.totalDegree ≤ dG) →
      (∀ i, PolynomialSignDetermined (J i) (G i)) →
      (∀ i q, q ∈ R → ∀ z, ![q.1,q.2,z] ∈ G i ↔ z = preparationScalars φ lam Γ i q) →
      ∃ U : Set Plane, MeasurableSet U ∧ U ⊆ R ∧ ENNReal.ofReal (L*W) ≤ volume U ∧
        ∀ q ∈ U,
        (∀ i j, i + (j+1) ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) i (j+1) q| ≤ P^C/(L^i*W^j)) ∧
        (∀ i, i+1 ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*L/L^i ∧
          |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*(1+E)/L^i) ∧
        (∀ i j, i+j ≤ N → |mixedJet (lam ∘ ribbonPoint Γ) i j q| ≤ P^C/(L^i*W^j)) := by
  obtain ⟨D,hD,hpreparation⟩ := derivative_good_points_fixed_format hDD hCell hHardt hQE hNash
    (ι := Fin 3) 0 0 sG dG N
  let D₀ := D*(1/(1/2:ℝ))^(4*N)
  have hD₀ : 0 ≤ D₀ := mul_nonneg (zero_le_one.trans hD) (by positivity)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*D₀) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+a+a,?_⟩
  intro P L W hP hW hWL φ lam d Γ
  dsimp only
  intro hΓ hφ hφgraph hA hE G J hcard hdeg hsg hr
  let R := Rect (-L) L (-W) W
  let E := sSup ((fun p => |ribbonDefect Γ d p|) '' R)
  let A := P^a
  change ∃ U : Set Plane, _ ∧ U ⊆ R ∧ _ ∧ ∀ q ∈ U,
    (∀ i j, i+(j+1) ≤ N → _ ) ∧ (∀ i, i+1 ≤ N → _ ∧
      |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^(k+a+a)*(1+E)/L^i) ∧ _
  have hLpos : 0 < L := by linarith
  have hWpos : 0 < W := by linarith
  have hPzero : 0 ≤ P := by linarith
  have hPone : 1 ≤ P := by linarith
  have hAone : 1 ≤ A := one_le_pow₀ hPone
  have hAnon : 0 ≤ A := zero_le_one.trans hAone
  obtain ⟨hEnon,hEmax⟩ := sSup_defect_bounds Γ d L W (A*L) hLpos hWpos hE
  have hAmp (j : Fin 3) (q : Plane) (hq : q ∈ R) :
      |preparationScalars φ lam Γ j q| ≤ preparationAmplitudes A E j := by
    have hq' := hA q hq
    fin_cases j
    · change |derivY (φ ∘ ribbonPoint Γ) q| ≤ A
      rw [ribbon_derivY φ Γ q (hφ q hq)]
      exact hq'.1
    · exact ribbon_derivX_bound φ d Γ q (hφ q hq) (hΓ q hq) A E hq'.1 hq'.2.1
        (abs_defect_le_sSup Γ d hE q hq)
    · exact hq'.2.2
  have hsign : PolynomialSignDetermined (∅ : Finset (MvPolynomial (Fin 2) ℝ)) univ := by
    intro _ _ _; simp
  have hm (j : Fin 3) : 0 ≤ preparationAmplitudes A E j := by
    fin_cases j
    · exact hAnon
    · exact mul_nonneg hAnon (by positivity)
    · exact hAnon
  obtain ⟨U,hUm,hUR,hUV,hjet⟩ := hpreparation univ ∅ (by simp) (by simp) hsign G J hcard hdeg hsg
    (preparationScalars φ lam Γ) (preparationAmplitudes A E) (-L) L (-W) W
    (by linarith) (by linarith) hr hm (fun j q hq => hAmp j q hq.2) (1/2) (by norm_num) (by norm_num)
  simp only [mem_univ,setOf_true,univ_inter] at hUR hUV hjet
  obtain ⟨V,hVo,_,hVnull,hVan⟩ := exists_open_full_measure_smooth hNash _ R
    (isOpen_Ioo.prod isOpen_Ioo) hφgraph
  refine ⟨U ∩ V, hUm.inter hVo.measurableSet, inter_subset_left.trans hUR,
    good_area hLpos hWpos hUm hUR hUV hVo.measurableSet hVnull,?_⟩
  intro q hq
  obtain ⟨hmixed, hpure, hnormal⟩ := widths_auxiliary D₀ A E L W hD₀ hAnon hEnon hLpos hWpos
    φ lam Γ N q V hVo hq.2 (hVan.contDiffOn hVo.uniqueDiffOn) (hjet q hq.1)
  have hpow : 2*D₀ ≤ P^k := hk.le.trans (pow_le_pow_left₀ (by norm_num) hP k)
  have hD₀A : D₀*A ≤ P^(k+a+a) := by
    rw [pow_add,pow_add]
    have h1 : D₀*A ≤ (2*D₀)*A := mul_le_mul_of_nonneg_right (by linarith) hAnon
    have h2 := mul_le_mul_of_nonneg_right hpow hAnon
    exact h1.trans (h2.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hAone (mul_nonneg (pow_nonneg hPzero _) hAnon)))
  have hD₀AL : D₀*A*(1+E) ≤ P^(k+a+a)*L := by
    have h1 : 1+E ≤ 2*A*L := by
      have hAL : 1 ≤ A*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hAone) (sub_nonneg.mpr (hW.trans hWL))]
      linarith
    calc
      _ ≤ D₀*A*(2*A*L) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2*D₀)*A*A)*L := by ring
      _ ≤ _ := by
        rw [pow_add,pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow hAnon) hAnon) hLpos.le
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact (hmixed i j hij).trans (div_le_div_of_nonneg_right hD₀A (by positivity))
  · intro i hi
    exact ⟨(hpure i hi).trans (div_le_div_of_nonneg_right hD₀AL (by positivity)),
      (hpure i hi).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD₀A (by positivity)) (by positivity))⟩
  · intro i j hij
    exact (hnormal i j hij).trans (div_le_div_of_nonneg_right hD₀A (by positivity))

private def UnshearedExtension (Γ : ℝ → ℝ) (L : ℝ) : ℝ → ℝ :=
  (Ioo (-L) L).indicator Γ

private theorem extension_measurable (Γ : ℝ → ℝ) (L : ℝ)
    (hΓ : ContinuousOn Γ (Ioo (-L) L)) : Measurable (UnshearedExtension Γ L) := by
  classical
  have he : UnshearedExtension Γ L = (Ioo (-L) L).piecewise Γ (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ Ioo (-L) L
    · rw [UnshearedExtension,Set.indicator_of_mem hx,Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [UnshearedExtension,Set.indicator_of_not_mem hx,Set.piecewise_eq_of_not_mem _ _ _ hx]
  rw [he]
  exact hΓ.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo

private def shearEquiv (Γ : ℝ → ℝ) (hΓ : Measurable Γ) : Plane ≃ᵐ Plane where
  toFun q := (q.1,Γ q.1 + q.2)
  invFun q := (q.1,q.2 - Γ q.1)
  left_inv q := Prod.ext rfl (by change Γ q.1 + q.2 - Γ q.1 = q.2; ring)
  right_inv q := Prod.ext rfl (by change Γ q.1 + (q.2 - Γ q.1) = q.2; ring)
  measurable_toFun := measurable_fst.prodMk ((hΓ.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hΓ.comp measurable_fst))

private theorem shearEquiv_volume (Γ : ℝ → ℝ) (hΓ : Measurable Γ) :
    MeasurePreserving (shearEquiv Γ hΓ) volume volume := by
  refine ⟨(shearEquiv Γ hΓ).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearEquiv Γ hΓ).measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply ((shearEquiv Γ hΓ).measurable hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  exact (measurePreserving_add_left (volume : Measure ℝ) (Γ x)).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

/-- Lebesgue area in the physical ribbon equals ordinary rectangle area. -/
theorem ribbon_image_area (Γ : ℝ → ℝ) (L W : ℝ) (hΓ : ContinuousOn Γ (Ioo (-L) L))
    {U : Set Plane} (hU : MeasurableSet U) (hUR : U ⊆ Rect (-L) L (-W) W) :
    MeasurableSet (ribbonPoint Γ '' U) ∧ volume (ribbonPoint Γ '' U) = volume U := by
  let Ψ := (shearEquiv (UnshearedExtension Γ L) (extension_measurable Γ L hΓ)).trans
    (MeasurableEquiv.prodComm : Plane ≃ᵐ Plane)
  have hswap : MeasurePreserving (Prod.swap : Plane → Plane) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hΨ : MeasurePreserving Ψ volume volume :=
    hswap.comp (shearEquiv_volume _ _)
  have hEq : Ψ '' U = ribbonPoint Γ '' U := by
    apply Set.image_congr
    intro q hq
    have hx : q.1 ∈ Ioo (-L) L := (hUR hq).1
    change (UnshearedExtension Γ L q.1 + q.2,q.1) = (Γ q.1 + q.2,q.1)
    rw [UnshearedExtension,Set.indicator_of_mem hx]
  rw [← hEq]
  have hm := Ψ.measurableEmbedding.measurableSet_image.mpr hU
  refine ⟨hm,?_⟩
  rw [← hΨ.measure_preimage hm.nullMeasurableSet, Set.preimage_image_eq _ Ψ.injective]

private theorem seed_continuous (Γ : ℝ → ℝ) (L W : ℝ) (hW : 0 < W)
    (hΓ : ∀ q ∈ Rect (-L) L (-W) W, DifferentiableAt ℝ Γ q.1) :
    ContinuousOn Γ (Ioo (-L) L) := by
  intro t ht
  have hz : (0:ℝ) ∈ Ioo (-W) W := ⟨by linarith,hW⟩
  exact (hΓ (t,0) ⟨ht,hz⟩).continuousAt.continuousWithinAt

/-- The critical-value and normal-pivot width estimates of II4584–4596 on the
actual selected sextic sheet. The stronger area conclusion is literal planar
Lebesgue area of the corresponding measurable subset of the supplied ribbon. -/
private theorem ordinary_scalar_widths_from_preparation
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (sG dG N a : ℕ) :
    ∃ C : ℕ, ∀ (P L W : ℝ), 2 ≤ P → 1 ≤ W → W ≤ L →
    ∀ (F : MvPolynomial (Fin 3) ℝ), F.totalDegree ≤ 6 →
    ∀ (c d : Plane → ℝ) (Γ : ℝ → ℝ),
      let R := Rect (-L) L (-W) W
      let E := sSup ((fun p => |ribbonDefect Γ d p|) '' R)
      let φ := criticalScalar F c
      let lam := normalScalar F c
      (∀ p ∈ R, DifferentiableAt ℝ Γ p.1) →
      (∀ p ∈ R, DifferentiableAt ℝ c (ribbonPoint Γ p)) →
      (∀ p ∈ R, MvPolynomial.eval (PaperII.QuarticConnection.graphLift c (ribbonPoint Γ p))
        (MvPolynomial.pderiv 0 F) = 0) →
      HasPolynomialSignDescription (scalarGraph (φ ∘ ribbonPoint Γ) R) →
      (∀ p ∈ R, |graphY φ (ribbonPoint Γ p)| ≤ P^a ∧
        |nullGradient φ d (ribbonPoint Γ p)| ≤ P^a ∧ |lam (ribbonPoint Γ p)| ≤ P^a) →
      (∀ p ∈ R, |ribbonDefect Γ d p| ≤ P^a*L) →
      ∀ (G : Fin 3 → Set (Fin 3 → ℝ)) (J : Fin 3 → Finset (MvPolynomial (Fin 3) ℝ)),
      (∀ i, (J i).card ≤ sG) → (∀ i f, f ∈ J i → f.totalDegree ≤ dG) →
      (∀ i, PolynomialSignDetermined (J i) (G i)) →
      (∀ i q, q ∈ R → ∀ z, ![q.1,q.2,z] ∈ G i ↔ z = preparationScalars φ lam Γ i q) →
      ∃ U : Set Plane, MeasurableSet U ∧ U ⊆ R ∧ MeasurableSet (ribbonPoint Γ '' U) ∧
        ENNReal.ofReal (L*W) ≤ volume (ribbonPoint Γ '' U) ∧
        ∀ q ∈ U,
        (∀ i j, i + (j+1) ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) i (j+1) q| ≤ P^C/(L^i*W^j)) ∧
        (∀ i, i+1 ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*L/L^i ∧
          |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*(1+E)/L^i) ∧
        (∀ i j, i+j ≤ N → |mixedJet (lam ∘ ribbonPoint Γ) i j q| ≤ P^C/(L^i*W^j)) := by
  obtain ⟨C,hcore⟩ := ordinary_scalar_widths_core hDD hCell hHardt hQE hNash sG dG N a
  refine ⟨C,?_⟩
  intro P L W hP hW hWL F _hF c d Γ
  dsimp only
  intro hΓ hc _hroot hφgraph hbounds hE G J hcard hdeg hsign hread
  have hφ (q : Plane) (hq : q ∈ Rect (-L) L (-W) W) :
      DifferentiableAt ℝ (criticalScalar F c) (ribbonPoint Γ q) := by
    have hmono : DifferentiableAt ℝ (PaperII.QuarticConnection.graphLift c) (ribbonPoint Γ q) := by
      apply differentiableAt_pi.2
      intro i
      fin_cases i
      · exact hc q hq
      · exact differentiableAt_fst
      · exact differentiableAt_snd
    exact (hasFDerivAt_evalPolynomial F _).differentiableAt.comp _ hmono
  obtain ⟨U,hU,hUR,hA,hjets⟩ := hcore P L W hP hW hWL (criticalScalar F c) (normalScalar F c) d Γ
    hΓ hφ hφgraph hbounds hE G J hcard hdeg hsign hread
  obtain ⟨hm,he⟩ := ribbon_image_area Γ L W (seed_continuous Γ L W (by linarith) hΓ) hU hUR
  exact ⟨U,hU,hUR,hm,he.symm ▸ hA,hjets⟩

/-- Fixed source format for the two scalar graphs, prior to differentiating the
critical value. The ambient graph convention is the original one from Paper I. -/
def OriginalScalarFormat (s D : ℕ) (f : Plane → ℝ) (R : Set Plane) : Prop :=
  ∃ J : Finset (MvPolynomial (Fin 3) ℝ), J.card ≤ s ∧
    (∀ q ∈ J, q.totalDegree ≤ D) ∧ PolynomialSignDetermined J (scalarGraph f R)

private def derivedInputFamily (s D : ℕ) (tablePhi tableLam : SignTable s) (i : Fin 3) :
    Set (ScalarParameters (Fin 3) s D ⊕ Fin 3 → ℝ) :=
  ![partialGraph false (universalPolynomialBooleanSet (Fin 3) s D tablePhi),
    partialGraph true (universalPolynomialBooleanSet (Fin 3) s D tablePhi),
    universalPolynomialBooleanSet (Fin 3) s D tableLam] i

private theorem derivedInputFamily_definable (s D : ℕ) (tablePhi tableLam : SignTable s) (i : Fin 3) :
    (univ : Set ℝ).Definable Language.ring (derivedInputFamily s D tablePhi tableLam i) := by
  have h (b : SignTable s) := hasPolynomialSignDescription_definable
    (universalPolynomialBooleanSet_hasPolynomialSignDescription (Fin 3) s D b)
  fin_cases i
  · exact partialGraph_definable false (h tablePhi)
  · exact partialGraph_definable true (h tablePhi)
  · exact h tableLam

private def scalarGraphFamily (s d : ℕ) (b : SignTable s) :
    Set (ScalarParameters (Fin 3) s d ⊕ Fin 3 → ℝ) := universalPolynomialBooleanSet (Fin 3) s d b

private theorem preparation_format (hQE : PublishedRealSemialgebraicity) (s d : ℕ) :
    ∃ s' d' : ℕ, ∀ (φ lam : Plane → ℝ) (Γ : ℝ → ℝ) (R : Set Plane), IsOpen R →
      OriginalScalarFormat s d (φ ∘ ribbonPoint Γ) R →
      OriginalScalarFormat s d (lam ∘ ribbonPoint Γ) R →
      ∃ (G : Fin 3 → Set (Fin 3 → ℝ)) (J : Fin 3 → Finset (MvPolynomial (Fin 3) ℝ)),
        (∀ i, (J i).card ≤ s') ∧ (∀ i f, f ∈ J i → f.totalDegree ≤ d') ∧
        (∀ i, PolynomialSignDetermined (J i) (G i)) ∧
        (∀ i q, q ∈ R → ∀ z, ![q.1,q.2,z] ∈ G i ↔ z = preparationScalars φ lam Γ i q) := by
  classical
  let Δ := SignTable s × SignTable s × Fin 3
  let Family (t : Δ) := derivedInputFamily s d t.1 t.2.1 t.2.2
  choose A hA using fun t => hQE.finite_sign_description (Family t)
    (derivedInputFamily_definable s d t.1 t.2.1 t.2.2)
  let s' := Finset.univ.sup (fun t : Δ => (A t).card)
  let d' := Finset.univ.sup (fun t : Δ => (A t).sup (fun f => f.totalDegree))
  have hcard (t : Δ) : (A t).card ≤ s' := Finset.le_sup (f := fun t : Δ => (A t).card) (Finset.mem_univ t)
  have hdegree (t : Δ) (f : MvPolynomial (ScalarParameters (Fin 3) s d ⊕ Fin 3) ℝ) (hf : f ∈ A t) :
      f.totalDegree ≤ d' :=
    (Finset.le_sup (f := fun f : MvPolynomial (ScalarParameters (Fin 3) s d ⊕ Fin 3) ℝ => f.totalDegree) hf).trans
      (Finset.le_sup (f := fun t : Δ => (A t).sup fun f => f.totalDegree) (Finset.mem_univ t))
  refine ⟨s',d',?_⟩
  intro φ lam Γ R hR hφ hlam
  obtain ⟨Jφ,cφ,dφ,sφ⟩ := hφ
  obtain ⟨Jlam,clam,dlam,slam⟩ := hlam
  obtain ⟨bφ,pφ,hpφ⟩ := signFormat_universal s d _ Jφ cφ dφ sφ
  obtain ⟨blam,plam,hplam⟩ := signFormat_universal s d _ Jlam clam dlam slam
  let t (i : Fin 3) : Δ := (bφ, blam, i)
  let p (i : Fin 3) : ScalarParameters (Fin 3) s d → ℝ := ![pφ,pφ,plam] i
  have hrφ : RealizesOn (scalarGraphFamily s d bφ) pφ (φ ∘ ribbonPoint Γ) R := by
    intro q hq z
    exact (hpφ ![q.1,q.2,z]).trans (by simp [scalarGraph,hq])
  have hrlam : RealizesOn (scalarGraphFamily s d blam) plam (lam ∘ ribbonPoint Γ) R := by
    intro q hq z
    exact (hplam ![q.1,q.2,z]).trans (by simp [scalarGraph,hq])
  have hreal (i : Fin 3) : RealizesOn (Family (t i)) (p i) (preparationScalars φ lam Γ i) R := by
    fin_cases i
    · exact partialGraph_realizesOn hR hrφ false
    · exact partialGraph_realizesOn hR hrφ true
    · exact hrlam
  refine ⟨fun i => projectionFiber (Family (t i)) (p i),
    fun i => specializePolynomialFamily (p i) (A (t i)),
    fun i => (specializePolynomialFamily_card_le (p i) (A (t i))).trans (hcard (t i)),
    fun i => specializePolynomialFamily_totalDegree_le (p i) _ _ (hdegree (t i)),
    fun i => polynomialSignDetermined_projectionFiber (p i) _ _ (hA (t i)),?_⟩
  exact fun i => hreal i

theorem ordinary_scalar_widths
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (sG dG N a : ℕ) :
    ∃ C : ℕ, ∀ (P L W : ℝ), 2 ≤ P → 1 ≤ W → W ≤ L →
    ∀ (F : MvPolynomial (Fin 3) ℝ), F.totalDegree ≤ 6 →
    ∀ (c d : Plane → ℝ) (Γ : ℝ → ℝ),
      let R := Rect (-L) L (-W) W
      let E := sSup ((fun p => |ribbonDefect Γ d p|) '' R)
      let φ := criticalScalar F c
      let lam := normalScalar F c
      (∀ p ∈ R, DifferentiableAt ℝ Γ p.1) →
      (∀ p ∈ R, DifferentiableAt ℝ c (ribbonPoint Γ p)) →
      (∀ p ∈ R, MvPolynomial.eval (PaperII.QuarticConnection.graphLift c (ribbonPoint Γ p))
        (MvPolynomial.pderiv 0 F) = 0) →
      OriginalScalarFormat sG dG (φ ∘ ribbonPoint Γ) R →
      OriginalScalarFormat sG dG (lam ∘ ribbonPoint Γ) R →
      (∀ p ∈ R, |graphY φ (ribbonPoint Γ p)| ≤ P^a ∧
        |nullGradient φ d (ribbonPoint Γ p)| ≤ P^a ∧ |lam (ribbonPoint Γ p)| ≤ P^a) →
      (∀ p ∈ R, |ribbonDefect Γ d p| ≤ P^a*L) →
      ∃ U : Set Plane, MeasurableSet U ∧ U ⊆ R ∧ MeasurableSet (ribbonPoint Γ '' U) ∧
        ENNReal.ofReal (L*W) ≤ volume (ribbonPoint Γ '' U) ∧
        ∀ q ∈ U,
        (∀ i j, i + (j+1) ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) i (j+1) q| ≤ P^C/(L^i*W^j)) ∧
        (∀ i, i+1 ≤ N → |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*L/L^i ∧
          |mixedJet (φ ∘ ribbonPoint Γ) (i+1) 0 q| ≤ P^C*(1+E)/L^i) ∧
        (∀ i j, i+j ≤ N → |mixedJet (lam ∘ ribbonPoint Γ) i j q| ≤ P^C/(L^i*W^j)) := by
  obtain ⟨s',d',hformat⟩ := preparation_format hQE sG dG
  obtain ⟨C,hcore⟩ := ordinary_scalar_widths_from_preparation hDD hCell hHardt hQE hNash s' d' N a
  refine ⟨C,?_⟩
  intro P L W hP hW hWL F hF c d Γ
  dsimp only
  intro hΓ hc hroot hφ hlam hbounds hdefect
  let R := Rect (-L) L (-W) W
  obtain ⟨G,J,hcard,hdeg,hsign,hread⟩ := hformat (criticalScalar F c) (normalScalar F c) Γ R
    (isOpen_Ioo.prod isOpen_Ioo) hφ hlam
  obtain ⟨Jφ,_,_,hJφ⟩ := hφ
  exact hcore P L W hP hW hWL F hF c d Γ hΓ hc hroot ⟨Jφ,hJφ⟩ hbounds hdefect
    G J hcard hdeg hsign hread

end PaperII.OrdinaryScalarWidths
