import DWidths
import DPrincipal
import DResidual

/-! I1510–1561 and II837–861. Select one of the nine comparisons
at the corrected anchor, retaining the actual displacement widths. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

private theorem recover_width {B H x y u : ℝ} (hH : 0 ≤ H)
    (hs : Span B H y u) (hd : H*|x-y| ≤ B) : H*|x| ≤ u+B := by
  have ha := abs_add_le (x-y) y
  rw [sub_add_cancel] at ha
  have h := mul_le_mul_of_nonneg_left ha hH
  rw [mul_add] at h
  linarith only [h,hs.lo,hd]

private theorem factor_four {B : ℝ} (hB : 8 ≤ B) : 4*B ≤ B^24 := by
  have h : 1 ≤ B := by linarith only [hB]
  exact (show 4*B ≤ B^2 by nlinarith only [hB]).trans (pow_le_pow_right₀ h (by decide))

private theorem end_width {B H x u D : ℝ} (hB : 8 ≤ B) (hd : |D| ≤ H)
    (hx : H*|x| ≤ u+B) : 2*|D*x| ≤ B^24*max 1 u := by
  have hm : 1 ≤ max 1 u := le_max_left _ _
  have hb : 1 ≤ B := by linarith only [hB]
  have hu : u ≤ B*max 1 u :=
    (le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans hm) hb)
  have hb' : B ≤ B*max 1 u := le_mul_of_one_le_right (zero_le_one.trans hb) hm
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_four hB) (zero_le_one.trans hm))
  linarith only [hu,hb',hx,mul_le_mul_of_nonneg_right hd (abs_nonneg x)]

theorem initial_ready {B H σ u w : ℝ} {a : Gp} {v : Fin 3 → ℝ}
    (hB : 8 ≤ B) (hH : B^24 ≤ H) (hs : σ*σ = 1) (hp : StoppedPoint B H a v)
    (hu : H*|a 0| ≤ u+B) (hw : H*|a 5| ≤ w+B) (r : Row) :
    InitialBox (B^24) H u w ((σ*stepSize B H r) • a) ∧ InitialGauge r (B^24) a := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hh : 0 ≤ H := (pow_nonneg (zero_le_one.trans hb) _).trans hH
  let D := σ*stepSize B H r
  have hd : |D| ≤ H := by
    obtain ⟨hpos,hmax⟩ := spacing_bounds hB hH r
    rw [show D = σ*stepSize B H r from rfl,abs_signed hs hpos.le]
    exact hmax.trans (div_le_self hh (one_le_pow₀ hb))
  have small (i : Fin 6) : 2*|a i| ≤ B^24 := by
    linarith only [hp.bound i,hB,factor_four hB]
  have central (i : Fin 6) : 2*|D*a i| ≤ B^24*H := by
    rw [abs_mul,mul_comm |D|,← mul_assoc]
    exact mul_le_mul (small i) hd (abs_nonneg _) (by positivity)
  exact ⟨⟨end_width hB hd hu,central 1,central 2,central 3,central 4,end_width hB hd hw⟩,
    fun _ => ⟨small 1,small 4⟩⟩

/-- Split on the significant shear, terminal or mixed rate.
The mixed branch uses the product threshold even when the first mixed
displacement is zero or below one. -/
theorem choose_ready {P B H σ u w u' w' : ℝ} {n : ℕ} {a : Gp} {v : Fin 3 → ℝ}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hpow : B = P^n) (hH : B^24 ≤ H) (hs : σ*σ = 1)
    (hp : StoppedPoint B H a v) (hu : Span B H (a 0) u) (hw : Span B H (a 5) w)
    (hu' : Span B H (v 0) u') (hw' : Span B H (v 1) w') :
    ∃ r u₀ w₀, Ready P B H σ n a v r u₀ w₀ ∧
      (if r.gauged then u₀=u' ∧ w₀=w' else u₀=u ∧ w₀=w) := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hh : 0 ≤ H := (pow_nonneg (zero_le_one.trans hb) _).trans hH
  have hc : 1 ≤ B^24 := one_le_pow₀ hb
  have ht : 1 ≤ B^20 := one_le_pow₀ hb
  have hT : B^20 ≤ B^24 := pow_le_pow_right₀ hb (by decide)
  have make {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hx' : x ≤ B^24*H) (hy' : y ≤ B^24*H)
      (h0 : H*|a 0| ≤ x+B) (h5 : H*|a 5| ≤ y+B) (r : Row)
      (hg : r.regime (B^24) H x y) (hp' : PrincipalInput B H a v r x y)
      (hr : ResidualInput B H a v r x y) : Ready P B H σ n a v r x y := by
    obtain ⟨hbox,hgauge⟩ := initial_ready hB hH hs hp h0 h5 r
    exact ⟨hx,hy,hx',hy',hg,hbox,hgauge,principal_ready hP hB hpow hH hs hp hg hp',
      residual_ready hB hH hs hp hr⟩
  obtain ⟨u0,ub,um⟩ := hu.bounds hB hH (hp.bound 0)
  obtain ⟨w0,wb,wm⟩ := hw.bounds hB hH (hp.bound 5)
  have build := make u0 w0 ub wb
    (hu.lo.trans (le_add_of_nonneg_right (zero_le_one.trans hb)))
    (hw.lo.trans (le_add_of_nonneg_right (zero_le_one.trans hb)))
  rcases hp.significant with ha | hz | hx
  · have hu₁ := (hu.large hB hH ha).1
    rcases Row.first_shear_split (w:=w) hc hT um with ⟨_,hr⟩ | ⟨hw₁,hr⟩
    · exact ⟨.shear,u,w,build .shear hr ha ha,by simp [Row.gauged]⟩
    · exact ⟨.shearQ,u,w,build .shearQ hr ⟨ha,hw,ht.trans hw₁.le⟩
        ⟨hu,hw,hu₁,hw₁.le⟩,by simp [Row.gauged]⟩
  · obtain ⟨hw₁,hw₂⟩ := hw.large hB hH hz
    rcases Row.terminal_split (u:=u) hc hT wm hw₂ with ⟨_,hr⟩ | ⟨hu₁,hr⟩
    · exact ⟨.terminal,u,w,build .terminal hr hz hz,by simp [Row.gauged]⟩
    · exact ⟨.terminalQ,u,w,build .terminalQ hr ⟨hu,ht.trans hu₁.le,hw,ht.trans hw₁⟩
        ⟨hu,hw,hu₁.le,hw₁⟩,by simp [Row.gauged]⟩
  · obtain ⟨u0',ub',_⟩ := hu'.bounds hB hH (hp.mixed 0)
    obtain ⟨w0',wb',_⟩ := hw'.bounds hB hH (hp.mixed 1)
    have build' := make u0' w0' ub' wb'
      (recover_width hh hu' hp.shear) (recover_width hh hw' hp.terminal)
    rcases Row.mixed_exhaustion (u:=u') (w:=w') (H:=H) hc hT ht hT ht hT with
      ⟨hu₁,hw₁,hr⟩ | ⟨hu₁,_,hr⟩ | ⟨_,huw,hr⟩ | ⟨_,huw,hr|hr⟩
    · exact ⟨.mixed,u',w',build' .mixed hr hx ⟨hx,hu',hw',hu₁,hw₁⟩,by simp [Row.gauged]⟩
    · exact ⟨.mixedL,u',w',build' .mixedL hr ⟨hu',ht.trans hu₁.le⟩ trivial,
        by simp [Row.gauged]⟩
    · exact ⟨.mixedR,u',w',build' .mixedR hr ⟨hx,hw'⟩ ⟨hx,hu',hw',huw⟩,
        by simp [Row.gauged]⟩
    · exact ⟨.mixedQ,u',w',build' .mixedQ hr ⟨hu',hw'⟩ ⟨hu',hw',huw.le⟩,
        by simp [Row.gauged]⟩
    · exact ⟨.mixedSmall,u',w',build' .mixedSmall hr ⟨hu',hw'⟩ ⟨hu',hw',huw.le⟩,
        by simp [Row.gauged]⟩

#print axioms initial_ready
#print axioms choose_ready
end PaperII.DChart
