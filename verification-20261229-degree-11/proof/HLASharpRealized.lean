import HLACut
import HLAYExtract
import HLTSignificant
import HLVSection
import HLRScale
import TRescale
import HLASum
import HLMarginCore
import HLATransport
import DTagScale
import HLAUnion

/-! II1592–1633, I1585–1589. The lower bound for the transformed
transverse component uses the correction of the actual receiving label. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LFChart (firstRate firstRate_small)
namespace PaperII.LAChart

theorem drift_at_anchor {K b : ℝ} {S : AugmentedState 11} {w j : Gp}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 11 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 11 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (ht : tyTests K b S) (ha : margin 11 K/4 ≤ |fittedRates 4 S 0|)
    (hw : coordinateL2Norm (otherBodyRates 0 w - fittedRates 0 S) ≤ b)
    (hj : |j 2| ≤ b) : b ≤ |aRate w j 4| := by
  obtain ⟨hA,hE,hF,hfit⟩ := first_ratios hK hb hb' hcut hstop hn h5 ht ha
  have h (i : Fin 5) :
      |weakest S ((0 : Fin 6).succAbove i) / weakest S 0 - otherBodyRates 0 w i| ≤ 2*b := by
    have hf := hfit i
    have hd : |otherBodyRates 0 w i - fittedRates 0 S i| ≤ b :=
      (SampleMinorVolume.abs_le_coordinateL2Norm
        (otherBodyRates 0 w - fittedRates 0 S) i).trans hw
    rw [abs_sub_comm] at hd
    exact (abs_sub_le _ (fittedRates 0 S i) _).trans ((add_le_add hf hd).trans (by linarith))
  exact first_drift (margin_pos _ hK) (margin_small _ hK) hb hcut hA
    (weakest_bound S 0) (weakest_bound S 1) hE hF (h 0) (h 3) (h 4) hj

variable {P δ τ β : ℝ} {T : Parameters 11} {Z : Agenda 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem original_significant
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 11) (hb : b.1 = .A) (l : (F b).Labels) (x : Input 11)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let w := aRate (slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
      (firstRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
    1 ≤ P^n * |w 4| := by
  subst s
  intro w
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.A,b.2) from Prod.ext hb rfl] at hel
  obtain ⟨hstop,hn',h5⟩ := hnrm _ hlegal.1.2.1 hlegal.1.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hslot,hfit⟩ := hres.anchor b l x hx e he
  have hest := hslot.2.2.2.2.1
  have hy := hslot.2.2.1
  have hj := firstRate_small hres.compare hest hK hP hr hjet _ hy 2
  specialize hfit hH
  let j := l.2.1.1
  let i := l.2.1.2.1
  let u := correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val
  let y := originalUpperAffineComp x.2 u j
  let R := slotRate ((F b).A l.1) j i x.1 y
  let R' := firstRate ((F b).A l.1) j i x.1 y
  change coordinateL2Norm (otherBodyRates b.1.index R - fittedRates b.1.index (current x)) ≤
    (P^v)⁻¹ at hfit
  rw [show b.1.index = 0 by rw [hb]; rfl] at hfit
  have hsmall := inv_anti₀ (show 0 < P^d by positivity) (pow_le_pow_right₀ hp hv)
  have hgood : (P^d)⁻¹ ≤ |w 4| := drift_at_anchor (w:=R) (j:=R') (one_le_pow₀ hp)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp)) hcut hstop hn' h5
    hel.1 hel.2.1 (hfit.trans hsmall) (hj.trans hsmall)
  have hle := (inv_anti₀ (show 0 < P^v by positivity) (pow_le_pow_right₀ hp hn)).trans
    (hsmall.trans hgood)
  rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at hle
  exact hle

#print axioms drift_at_anchor
#print axioms original_significant
end PaperII.LAChart
end


/-! I1591. The primitive equations of the transformed path. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart

def System (g : ℝ → Gp) (a : ℝ) (d e f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
    (originalUpperBodyVelocity (g t) ![a,0,0,d t,e t,f t]) (Set.Icc (0:ℝ) 4) t

variable {g : ℝ → Gp} {a : ℝ} {d e f : ℝ → ℝ}

def primitiveRate (g : ℝ → Gp) (a : ℝ) (d e f : ℝ → ℝ) (t : ℝ) : Gp :=
  ![a,g t 0*d t,g t 0*e t+g t 1*f t,d t,e t+g t 3*f t,f t]

theorem primitive_system (hg : System g a d e f) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    HasDerivWithinAt g (primitiveRate g a d e f t) (Set.Icc (0:ℝ) 4) t := by
  have he : primitiveRate g a d e f t =
      originalUpperBodyVelocity (g t) ![a,0,0,d t,e t,f t] := by
    ext i
    fin_cases i <;> simp [primitiveRate, originalUpperBodyVelocity]
  rw [he]
  exact hg t ht

theorem primitive_bound (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {p q : ℝ → ℝ} (hp : p 0 = 0) (hd : ∀ t, HasDerivAt p (q t) t)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - q t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - p t| ≤ 4*R := by
  let F := fun t => g t j - p t
  let v := fun t => primitiveRate g a d e f t j - q t
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt F (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (primitive_system hg t ht) j).sub
      (hd t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ R :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : F 0 = 0 := by simp [F,h0,hp]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

theorem rate_bound_zero (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  simpa only [sub_zero] using primitive_bound h0 hg j (p:=fun _ => 0) (q:=fun _ => 0)
    rfl (fun t => hasDerivAt_const t (0:ℝ)) hR (by simpa only [sub_zero] using hv)

theorem rate_bound_one (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - 1| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t| ≤ 4*R :=
  primitive_bound h0 hg j (p:=fun t => t) (q:=fun _ => 1) rfl hasDerivAt_id' hR hv

theorem rate_bound_linear (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^2/2| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
  norm_num

theorem rate_bound_quadratic (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - t^2/2| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^3/6| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t^2/2) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 3).div_const 6 using 1
  norm_num
  ring

theorem exact_a (h0 : g 0 = 0) (hg : System g a d e f) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = a*t := by
  have h := primitive_bound h0 hg 0 (p:=fun y => a*y) (q:=fun _ => a)
    (by simp) (fun y => by simpa using (hasDerivAt_id' y).const_mul a) (R:=0)
    le_rfl (fun _ _ => by simp [primitiveRate]) t ht
  simpa [sub_eq_zero] using h

#print axioms primitive_system
#print axioms primitive_bound
#print axioms rate_bound_zero
#print axioms rate_bound_one
#print axioms rate_bound_linear
#print axioms rate_bound_quadratic
#print axioms exact_a
end PaperII.LAChart
end

noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart

variable {g : ℝ → Gp} {d e f : ℝ → ℝ} {δ : ℝ}

theorem product_error {x y f X Y : ℝ} (hx : |x-y| ≤ X) (hy : |y| ≤ Y)
    (h : |f-1| ≤ δ) (h1 : δ ≤ 1) :
    |x*f-y| ≤ X*2+Y*δ := by
  have hf : |f| ≤ 2 := by linarith only [h,h1,abs_sub_abs_le_abs_sub f 1,abs_one (α:=ℝ)]
  rw [show x*f-y = (x-y)*f + y*(f-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hf (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hy h (abs_nonneg _) ((abs_nonneg _).trans hy))

theorem cubic_flow (hδ : 0 < δ) (h1 : δ ≤ 1) (hz : g 0 = 0) (hg : System g 1 d e f)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t-1| ≤ δ ∧ |e t| ≤ 2*δ ∧ |f t-1| ≤ δ)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = t ∧ |g t 1-t^2/2| ≤ 16*δ ∧ |g t 2-t^3/6| ≤ 192*δ ∧
    |g t 3-t| ≤ 4*δ ∧ |g t 4-t^2/2| ≤ 56*δ ∧ |g t 5-t| ≤ 4*δ := by
  have ha (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : g u 0 = u := by
    simpa only [one_mul] using exact_a hz hg u hu
  have hu4 (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : |u| ≤ 4 := by
    rw [abs_of_nonneg hu.1]; exact hu.2
  have hd := rate_bound_one hz hg 3 hδ.le (fun u hu => (hb u hu).1)
  have hf := rate_bound_one hz hg 5 hδ.le (fun u hu => (hb u hu).2.2)
  have hB := rate_bound_linear hz hg 1 (R:=4*δ) (by positivity) (by
    intro u hu
    change |g u 0*d u-u| ≤ _
    rw [ha u hu,← mul_sub_one,abs_mul]
    exact mul_le_mul (hu4 u hu) (hb u hu).1 (abs_nonneg _) (by norm_num))
  have hE := rate_bound_linear hz hg 4 (R:=2*δ+(4*δ*2+4*δ)) (by positivity) (by
    intro u hu
    change |e u + g u 3*f u-u| ≤ _
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (add_le_add (hb u hu).2.1
      (product_error (hd u hu) (hu4 u hu) (hb u hu).2.2 h1)))
  have hC := rate_bound_quadratic hz hg 2 (R:=4*(2*δ)+(4*(4*δ)*2+8*δ)) (by positivity) (by
    intro u hu
    change |g u 0*e u + g u 1*f u-u^2/2| ≤ _
    rw [ha u hu,add_sub_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h2 : |u^2/2| ≤ 8 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith only [hu.1,hu.2]
    exact add_le_add (mul_le_mul (hu4 u hu) (hb u hu).2.1 (abs_nonneg _) (by norm_num))
      (product_error (hB u hu) h2 (hb u hu).2.2 h1))
  exact ⟨ha t ht,(hB t ht).trans_eq (by ring),(hC t ht).trans_eq (by ring),
    hd t ht,(hE t ht).trans_eq (by ring),hf t ht⟩

#print axioms product_error
#print axioms cubic_flow
end PaperII.LAChart
end

noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart

variable {g : ℝ → Gp} {d e f : ℝ → ℝ} {δ : ℝ}

theorem parab_flow (hδ : 0 < δ) (hz : g 0 = 0) (hg : System g 2 d e f)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ 2*δ ∧ |e t-1| ≤ δ ∧ |f t| ≤ 2)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = 2*t ∧ |g t 1| ≤ 64*δ ∧ |g t 2-t^2| ≤ 544*δ ∧
    |g t 3| ≤ 8*δ ∧ |g t 4-t| ≤ 68*δ ∧ |g t 5| ≤ 8 := by
  have ha := exact_a hz hg
  have hA (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : |g u 0| ≤ 8 := by
    rw [ha u hu,abs_of_nonneg (by exact mul_nonneg (by norm_num) hu.1)]
    linarith only [hu.2]
  have hd := rate_bound_zero hz hg 3 (R:=2*δ) (by positivity) (fun u hu => (hb u hu).1)
  have hf := rate_bound_zero hz hg 5 (R:=2) (by norm_num) (fun u hu => (hb u hu).2.2)
  have hB := rate_bound_zero hz hg 1 (R:=8*(2*δ)) (by positivity) (by
    intro u hu
    change |g u 0*d u| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hA u hu) (hb u hu).1 (abs_nonneg _) (by norm_num))
  have hE := rate_bound_one hz hg 4 (R:=δ + 4*(2*δ)*2) (by positivity) (by
    intro u hu
    change |e u + g u 3*f u - 1| ≤ _
    rw [add_sub_right_comm]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb u hu).2.1
      (mul_le_mul (hd u hu) (hb u hu).2.2 (abs_nonneg _) (by positivity)))
  have hC := primitive_bound hz hg 2 (p:=fun u => u^2) (q:=fun u => 2*u)
    (by norm_num) (fun u => by convert (hasDerivAt_id' u).pow 2 using 1; norm_num)
    (R:=8*δ + (4*(8*(2*δ)))*2) (by positivity) (by
      intro u hu
      change |g u 0*e u + g u 1*f u - 2*u| ≤ _
      rw [← ha u hu,add_sub_right_comm,← mul_sub_one]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hA u hu) (hb u hu).2.1 (abs_nonneg _) (by norm_num))
        (mul_le_mul (hB u hu) (hb u hu).2.2 (abs_nonneg _) (by positivity)))
  exact ⟨ha t ht,(hB t ht).trans_eq (by ring),(hC t ht).trans_eq (by ring),
    (hd t ht).trans_eq (by ring),(hE t ht).trans_eq (by ring),(hf t ht).trans_eq (by norm_num)⟩
#print axioms parab_flow
end PaperII.LAChart
end


noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.LAChart

def Centre (c : Model) (δ a d e f : ℝ) : Prop :=
  (c = .Pa ∧ a = 2 ∧ |d| ≤ δ ∧ e = 1 ∧ |f| ≤ 1) ∨
  (c = .Ce ∧ a = 1 ∧ d = 1 ∧ |e| ≤ δ ∧ f = 1)

theorem node_mem (c : Model) (i : Fin c.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have hm : c.m ≤ 5 := by cases c <;> decide
  have hi : i.val ≤ 4 := by omega
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩

theorem normalize (c : Model) {a D E F δ ε : ℝ} {g : ℝ → Gp} {d e f : ℝ → ℝ}
    (he : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 < δ) (hsmall : δ ≤ ε^2/16384)
    (hz : g 0 = 0) (hg : System g a d e f) (hc : Centre c δ a D E F)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, Rel δ (d t) D ∧ Rel δ (e t) E ∧ Rel δ (f t) F) :
    Close c ε 8 (fun i => g i.val) := by
  have h2 : 544*δ ≤ ε := by nlinarith only [hsmall,h1,he,hδ]
  have hd : δ ≤ 1 := by linarith
  have hone {x : ℝ} (hx : Rel δ x 1) : |x-1| ≤ δ := by
    simpa only [DChart.Rel,abs_one,mul_one] using hx
  rcases hc with ⟨rfl,rfl,hD,rfl,hF⟩ | ⟨rfl,rfl,rfl,hE,rfl⟩
  · intro i
    obtain ⟨h0,hb',hc',hd',he',hf⟩ := parab_flow hδ hz hg (by
      intro t ht
      obtain ⟨x,y,z⟩ := hb t ht
      exact ⟨(x.bound hd).trans (by linarith only [hD]),hone y,
        (z.bound hd).trans (by linarith only [hF])⟩) _ (node_mem .Pa i)
    exact ⟨by simpa only [h0,sub_self,abs_zero] using he.le,
      hb'.trans (by linarith only [hsmall,hδ]),hc'.trans h2,
      hd'.trans (by linarith only [hsmall,hδ]),he'.trans (by linarith only [h2,hδ]),hf⟩
  · intro i j
    obtain ⟨h0,hb',hc',hd',he',hf⟩ := cubic_flow hδ hd hz hg (by
      intro t ht
      obtain ⟨x,y,z⟩ := hb t ht
      exact ⟨hone x,(y.bound hd).trans (by linarith only [hE]),hone z⟩) _ (node_mem .Ce i)
    fin_cases j <;> simp [modelStates,modelStatesQ,normalizedStateQ,h0] <;>
      linarith only [he,h2,hδ,hb',hc',hd',he',hf]

#print axioms node_mem
#print axioms normalize
end PaperII.LAChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.LAChart

open PaperII.FChart (fInverse)

def Ready (c : Model) (p : RefRates) (w B Δ : ℝ) :=
  ∃ x y z : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    Centre c B⁻¹ (w*y/x) (w*z/y*p.d) (w/y*p.e) (w/z*p.f) ∧ Δ*2^7800 ≤ |c.factor x y z|

theorem rescaled_velocity {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (w d e f : ℝ) :
    diagonalState (fInverse x y z) ![w,0,0,w*d,w*e,w*f] =
      ![w*y/x,0,0,w*z/y*d,w/y*e,w/z*f] := by
  ext i
  fin_cases i <;> simp [diagonalState,fInverse] <;> field_simp <;> ring

theorem rescaled_flow (c : Model) (g : ℝ → Gp) (d e f : ℝ → ℝ) (w : ℝ)
    {x y z ε B : ℝ} {p : RefRates} (he : 0 < ε) (h1 : ε ≤ 1)
    (hB : 0 < B) (hsmall : B⁻¹ ≤ ε^2/16384)
    (h0 : g 0 = 0)
    (hg : System g w (fun t => w*d t) (fun t => w*e t) (fun t => w*f t))
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : Centre c B⁻¹ (w*y/x) (w*z/y*p.d) (w/y*p.e) (w/z*p.f))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, Rel B⁻¹ (d t) p.d ∧ Rel B⁻¹ (e t) p.e ∧ Rel B⁻¹ (f t) p.f) :
    ∃ h : Fin c.m → Gp, Close c ε 8 h ∧ ∀ i, diagonalState ![x,y,z] (h i) = g i.val := by
  let G := fun t => diagonalState (fInverse x y z) (g t)
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  have hn (i : Fin 3) : fInverse x y z i ≠ 0 := inv_ne_zero (hs i)
  have hG : G 0 = 0 := by
    ext i
    fin_cases i <;> simp [G,h0,diagonalState]
  have hv : System G (w*y/x) (fun t => w*z/y*d t) (fun t => w/y*e t) (fun t => w/z*f t) := by
    intro t ht
    have hh := diagonal_deriv _ hn (hg t ht)
    rw [rescaled_velocity hx hy hz] at hh
    exact hh
  refine ⟨fun i => G i.val,normalize c he h1 (inv_pos.mpr hB) hsmall hG hv hc ?_,?_⟩
  · intro t ht
    obtain ⟨hd,he',hf⟩ := hb t ht
    exact ⟨hd.mul _,he'.mul _,hf.mul _⟩
  · exact fun i => diagonalState_inverse_reverse _ hs (g i.val)

#print axioms rescaled_velocity
#print axioms rescaled_flow
end PaperII.LAChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.LAChart

variable {H B w U W : ℝ} {p : RefRates}
theorem parab_gain (hB : 8 ≤ B) (hH : 0 < H) (he : 1 ≤ B*|p.e|)
    (hw : |w| = H/B^24) :
    H^1726/B^60000 * 2^7800 ≤ |w^2*p.e/2|^581 * |w*p.e|^564 := by
  have b : 1 ≤ B := by linarith
  have hbp := zero_lt_one.trans_le b
  have hp : (2:ℝ)^8381*(B^24)^1726*B^1145 ≤ B^60000 := by
    calc
      _ ≤ B^8381*(B^24)^1726*B^1145 := by gcongr; linarith
      _ = B^50950 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_div,abs_mul,abs_mul,abs_pow,hw,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  let R := ((H/B^24)^2*|p.e|/2)^581*(H/B^24*|p.e|)^564
  change _ ≤ R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ H^1726*2^7800*(B*|p.e|)^1145 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ he)
    _ = R*(2^8381*(B^24)^1726*B^1145) := by
      unfold R
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (pow_nonneg (by positivity) 581) (pow_nonneg (by positivity) 564))

theorem cubic_gain (hB : 8 ≤ B) (hH : 0 < H) (hU : 1 ≤ U) (hW : 1 ≤ W)
    (hu : U ≤ 2*p.u H) (hv : W ≤ 2*p.w H)
    (hw : |w| = H/B^5) :
    H^744*U^1017*W^750/B^60000 * 2^7800 ≤
      |w^3*p.d*p.f|^744*|w^2*p.d*p.f|^273/|w*p.f|^267 := by
  have b : 1 ≤ B := by linarith
  have hbp := zero_lt_one.trans_le b
  have hf : 0 < |p.f| := pos_of_mul_pos_right
    (show 0 < H*|p.f| by unfold RefRates.w at hv;linarith only [hv,hW]) hH.le
  have hp : (2:ℝ)^9567*(B^5)^2511 ≤ B^60000 := by
    calc
      _ ≤ B^9567*(B^5)^2511 := by gcongr;linarith
      _ = B^22122 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  simp only [abs_mul,abs_pow,hw]
  let R := ((H/B^5)^3*|p.d| * |p.f|)^744*((H/B^5)^2*|p.d| * |p.f|)^273/(H/B^5*|p.f|)^267
  change _ ≤ R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ H^744*(2*p.u H)^1017*(2*p.w H)^750*2^7800 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hU) hu 1017)
          (pow_nonneg hH.le 744)) (pow_le_pow_left₀ (zero_le_one.trans hW) hv 750)
          (pow_nonneg (zero_le_one.trans hW) 750)
          (mul_nonneg (pow_nonneg hH.le 744) (pow_nonneg (zero_le_one.trans (hU.trans hu)) 1017)))
        (pow_nonneg (by norm_num) 7800)
    _ = R*(2^9567*(B^5)^2511) := by unfold R RefRates.u RefRates.w;field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp
      (div_nonneg (mul_nonneg (pow_nonneg (by positivity) 744) (pow_nonneg (by positivity) 273))
        (pow_nonneg (by positivity) 267))
#print axioms parab_gain
#print axioms cubic_gain
end PaperII.LAChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.LAChart

variable {H B w U W : ℝ} {p : RefRates}

def large (H B : ℝ) (p : RefRates) := if p.U H * p.W H ≤ B^12*H then false else true

theorem bounded (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p) :
    p.U H ≤ B*H ∧ p.W H ≤ B*H := by
  have h : 1 ≤ B*H := one_le_mul_of_one_le_of_one_le (by linarith) hH
  rw [mul_comm] at h ⊢
  have b : 0 ≤ H := by linarith
  exact ⟨max_le h (mul_le_mul_of_nonneg_left hv.1 b),max_le h (mul_le_mul_of_nonneg_left hv.2.2.1 b)⟩

theorem parabolic_ready (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p)
    (hs : large H B p = false) (hw : |w| = H/B^24) :
    Ready .Pa p w B (H^1726/B^60000) := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have h : 0 < H := by linarith
  have he := hv.2.2.2
  have e : 0 < |p.e| := pos_of_mul_pos_right (zero_lt_one.trans_le he) b0.le
  have en := abs_pos.mp e
  have wn := abs_pos.mp (hw.symm ▸ (show 0 < H/B^24 by positivity) : 0 < |w|)
  have hW : 1 ≤ p.W H := le_max_left _ _
  have W0 := zero_lt_one.trans_le hW
  have hd : B * (p.W H * |p.d|) ≤ B^24 * |p.e| := by
    simp [large] at hs
    apply le_of_mul_le_mul_left _ (show 0 < B*H by positivity)
    calc
      _ = B^2 * (p.u H * p.W H) := by unfold RefRates.u; ring
      _ ≤ B^2 * (B^12*H) := by
        have hu : p.u H ≤ p.U H := le_max_right _ _
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu W0.le).trans hs) (by positivity)
      _ = B^14*H := by ring
      _ ≤ B^24*H := by exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
      _ ≤ B^24*H*(B*|p.e|) := le_mul_of_one_le_right (by positivity) he
      _ = _ := by ring
  have hx : w^2*p.e/2 ≠ 0 := by positivity
  have hy : w*p.e ≠ 0 := by positivity
  have hz : p.W H/B^24 ≠ 0 := by positivity
  refine ⟨_,_,_,hx,hy,hz,Or.inl ⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · field_simp; ring
  · rw [show w*(p.W H/B^24)/(w*p.e)*p.d = p.W H*p.d/(B^24*p.e) by field_simp; ring,
        abs_div,abs_mul,abs_mul,abs_of_pos W0,abs_of_pos (show 0 < B^24 by positivity),
        ← one_div,div_le_div_iff₀ (by positivity) b0,one_mul,mul_comm _ B]
    exact hd
  · field_simp
  · rw [abs_mul,abs_div,hw,abs_of_pos (show 0 < p.W H /B^24 by positivity),
        div_div_div_cancel_right₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ W0,one_mul]
    exact le_max_right _ _
  · rw [factorPa hx hy hz]
    exact parab_gain hB h he hw

#print axioms bounded
#print axioms parabolic_ready
end PaperII.LAChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.LAChart

variable {H B w U W : ℝ} {p : RefRates}

theorem cubic_ready (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p)
    (hs : large H B p = true) (hw : |w| = H/B^5)
    (hU : 1 ≤ U) (hW : 1 ≤ W) (hu : U ≤ 2*p.U H) (hv' : W ≤ 2*p.W H) :
    Ready .Ce p w B (H^744*U^1017*W^750/B^60000) := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have h : 0 < H := by linarith
  have wn := abs_pos.mp (hw.symm ▸ (show 0 < H/B^5 by positivity) : 0 < |w|)
  obtain ⟨h1,h2⟩ := bounded hB hH hv
  simp [large] at hs
  have hle : B*H ≤ B^12*H := mul_le_mul_of_nonneg_right (le_self_pow₀ b (by decide)) h.le
  have a : 1 ≤ p.u H := by
    by_contra! q
    rw [RefRates.U,max_eq_left q.le,one_mul] at hs
    exact (not_le_of_gt hs) (h2.trans hle)
  have c : 1 ≤ p.w H := by
    by_contra! q
    rw [RefRates.W,max_eq_left q.le,mul_one] at hs
    exact (not_le_of_gt hs) (h1.trans hle)
  rw [RefRates.U,max_eq_right a] at hs hu
  rw [RefRates.W,max_eq_right c] at hs hv'
  have d := pos_of_mul_pos_right (zero_lt_one.trans_le a : 0 < H*|p.d|) h.le
  have f := pos_of_mul_pos_right (zero_lt_one.trans_le c : 0 < H*|p.f|) h.le
  have dn := abs_pos.mp d
  have fn := abs_pos.mp f
  have he : |p.e| *B*(B^5) ≤ H*|p.d| * |p.f| := by
    apply le_of_mul_le_mul_right _ h
    calc
      _ ≤ B*B*B^5*H := by have he' := hv.2.1;gcongr
      _ = B^7*H := by ring
      _ ≤ B^12*H := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
      _ ≤ p.u H*p.w H := hs.le
      _ = _ := by unfold RefRates.u RefRates.w; ring
  have hx : w^3*p.d*p.f ≠ 0 := by positivity
  have hy : w^2*p.d*p.f ≠ 0 := by positivity
  have hz : w*p.f ≠ 0 := by positivity
  refine ⟨_,_,_,hx,hy,hz,Or.inr ⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [show w/(w^2*p.d*p.f)*p.e = p.e/(w*p.d*p.f) by field_simp; ring,
        abs_div,abs_mul,abs_mul,hw,← one_div,div_le_div_iff₀ (by positivity) b0,one_mul,
        div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact he
  · field_simp
  · rw [factorCe hx hy hz]
    exact cubic_gain hB h hU hW hu hv' hw

#print axioms cubic_ready
end PaperII.LAChart
end


noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart

theorem physical_box {g : ℝ → Gp} {a H U W B : ℝ} {d e f : ℝ → ℝ}
    (hz : g 0 = 0) (hg : System g a d e f) (hB : 8 ≤ B) (hH : 1 ≤ H)
    (hu : 1 ≤ U) (hw : 1 ≤ W) (ha : |a| ≤ H)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ 4*U ∧ |e t| ≤ 2*B*H ∧ |f t| ≤ 4*W)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    Box H U W (B^6) (a*t) (g t) := by
  have h := zero_lt_one.trans_le hH
  have u := zero_lt_one.trans_le hu
  have w := zero_lt_one.trans_le hw
  let M := max H (U*W)
  have hm : H ≤ M := le_max_left _ _
  have hM := h.trans_le hm
  have hp : U*W ≤ M := le_max_right _ _
  have hA := rate_bound_zero hz hg 0 h.le (fun _ _ => ha)
  have hd := rate_bound_zero hz hg 3 (R:=4*U) (by positivity) (fun s hs => (hb s hs).1)
  have hf := rate_bound_zero hz hg 5 (R:=4*W) (by positivity) (fun s hs => (hb s hs).2.2)
  have hD := rate_bound_zero hz hg 1 (R:=4*H*(4*U)) (by positivity) (by
    intro s hs
    change |g s 0*d s| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hA s hs) (hb s hs).1 (abs_nonneg _) (by positivity))
  have hC := rate_bound_zero hz hg 2 (R:=4*H*(2*B*H)+4*(4*H*(4*U))*(4*W))
    (by positivity) (by
      intro s hs
      change |g s 0*e s+g s 1*f s| ≤ _
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hA s hs) (hb s hs).2.1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hD s hs) (hb s hs).2.2 (abs_nonneg _) (by positivity)))
  have hE := rate_bound_zero hz hg 4 (R:=2*B*H+4*(4*U)*(4*W)) (by positivity) (by
    intro s hs
    change |e s + g s 3*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb s hs).2.1
      (mul_le_mul (hd s hs) (hb s hs).2.2 (abs_nonneg _) (by positivity)))
  have h6 : 32*B+1024 ≤ B^6 := by
    have h5 : (8:ℝ)^5 ≤ B^5 := by gcongr
    rw [pow_succ]
    nlinarith only [hB,mul_le_mul_of_nonneg_right h5 (show 0 ≤ B by linarith)]
  have b6 : 64 ≤ B^6 := by linarith only [h6,hB]
  refine ⟨(hA t ht).trans ?_,(hD t ht).trans ?_,(hC t ht).trans ?_,
    (hd t ht).trans ?_,(hE t ht).trans ?_,(hf t ht).trans ?_,exact_a hz hg t ht⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [b6]) h.le
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right b6 (mul_nonneg h.le u.le))
  · change _ ≤ B^6*(H*M)
    apply le_trans _ (mul_le_mul_of_nonneg_right h6 (mul_nonneg h.le hM.le))
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ H*B by positivity),
      mul_le_mul_of_nonneg_left hp h.le]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [b6]) u.le
  · change _ ≤ B^6*M
    have h' : 8*B+256 ≤ B^6 := by linarith only [h6,hB]
    apply le_trans _ (mul_le_mul_of_nonneg_right h' hM.le)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ B by linarith),hp]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [b6]) w.le

#print axioms physical_box
end PaperII.LAChart
end

/-! Fixed signed a-levels, preserving the original coefficient label at node zero. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.LAChart

open PaperII.LVChart (at_zero)
def grid (c : Model) (f : ℝ → Gp) (s : ℝ) : Tuple (c.m-1) :=
  Fin.cases 0 (fun i => f (s*((i.val:ℝ)+1)))

theorem original_nodes {Z : CoefficientSpace 11} {f : ℝ → Gp} {K H σ s : ℝ}
    (h : ATrace K H Z σ f) (c : Model) (hs : 0 < s) (hroom : s*4 ≤ H/2) :
    PaperI.OriginalNets.Window K Z (grid c f s) ∧ (grid c f s 0 = 0) ∧
      ∀ i : Fin (c.m-1), grid c f s i.succ 0 = σ*s*((i.val:ℝ)+1) := by
  have ht (i : Fin (c.m-1)) : s*((i.val:ℝ)+1) ∈ Set.Icc 0 (H/2) := by
    have hm : c.m ≤ 5 := by cases c <;> decide
    have hi : (i.val:ℝ)+1 ≤ 4 := by exact_mod_cast (show i.val+1 ≤ 4 by omega)
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left hi hs.le).trans hroom⟩
  refine ⟨?_,rfl,?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · change ∀ α, |originalUpperCoefficientPullback Z 0 α| ≤ 2*K
      rw [at_zero]
      exact h.fixed
    · exact fun j => h.window _ (ht j)
  · intro i
    rw [mul_assoc]
    exact h.level _ (ht i)


theorem convert_path (c : Model) (k n : ℕ)
    {H K P B s σ Δ U W : ℝ} {p : RefRates} {J : CoefficientSpace 11}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hH : 1 ≤ H) (hn : B = P^n)
    (hk : B⁻¹ ≤ ((P^k)⁻¹)^2/16384) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hU : p.U H ≤ 2*U) (hW : p.W H ≤ 2*W)
    (hs : 0 < s) (hroom : s*4 ≤ H/2) (hst : 8*s*B^2 ≤ B⁻¹*H)
    (hp : PathInput H K B p σ J) (hv : Valid B p) (hready : Ready c p (σ*s) B Δ) :
    ∃ (l : Gp) (h : Tuple (c.m-1)), PaperI.OriginalNets.Window K J h ∧ Signed c k n P Δ h ∧
      ‖l‖ ≤ B^6 ∧ ‖h 0‖ ≤ B^6 ∧ ∀ i : Fin (c.m-1), ∃ x y : Gp,
        Box H U W (B^6) (σ*s*((i.val:ℝ)+1)) x ∧ ‖y‖ ≤ B^6 ∧
        h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y := by
  obtain ⟨f,hf,hpath⟩ := hp
  obtain ⟨g,d,e,r,l,h0,hl,hg⟩ := hpath s hs hroom hst
  obtain ⟨x,y,z,hx,hy,hz,hc,hfac⟩ := hready
  have b : 1 ≤ B := by linarith
  have h6 := le_self_pow₀ b (by decide : 6 ≠ 0)
  have hε : 0 < (P^k)⁻¹ := by positivity
  have hε1 := inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ P by linarith) (n:=k))
  have hder : System g (σ*s) (fun t => σ*s*d t) (fun t => σ*s*e t) (fun t => σ*s*r t) :=
    fun t ht => (hg t ht).1
  obtain ⟨v,hclose,heq⟩ := rescaled_flow c g d e r (σ*s) hε hε1
    (zero_lt_one.trans_le b) hk h0 hder hx hy hz hc (by
      intro t ht
      obtain ⟨_,h1,h2,h3,_⟩ := hg t ht
      exact ⟨h1,h2,h3⟩)
  have ha : |σ*s| ≤ H := by
    have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,hf.sign,Real.sqrt_one]
    rw [abs_mul,hσ,one_mul,abs_of_pos hs]
    linarith
  have hbox := physical_box h0 hder hB hH hu hw ha (by
    intro t ht
    obtain ⟨_,hd,he,hr,_⟩ := hg t ht
    have aux {a b' : ℝ} (h : Rel B⁻¹ a b') : |σ*s*a| ≤ H*(2*|b'|) := by
      rw [abs_mul];exact mul_le_mul ha (h.bound (inv_le_one_of_one_le₀ b))
        (abs_nonneg _) (zero_le_one.trans hH)
    have h₁ : H*|p.d| ≤ 2*U := (le_max_right _ _).trans hU
    have h₂ : H*|p.f| ≤ 2*W := (le_max_right _ _).trans hW
    exact ⟨(aux hd).trans (by linarith only [h₁]),
      (aux he).trans (by linarith only [mul_le_mul_of_nonneg_left hv.2.1 (zero_le_one.trans hH)]),
      (aux hr).trans (by linarith only [h₂])⟩)
  have hnode (i : Fin (c.m-1)) : (i.val:ℝ)+1 ∈ Set.Icc (0:ℝ) 4 := by
    have hm : c.m ≤ 5 := by cases c <;> decide
    exact ⟨by positivity,by exact_mod_cast (show i.val+1 ≤ 4 by omega)⟩
  obtain ⟨hwindow,hzero,_⟩ := original_nodes hf c hs hroom
  refine ⟨l,grid c f s,hwindow,?_,hl.trans h6,by rw [hzero,norm_zero]; positivity,?_⟩
  · refine ⟨x,y,z,8,v,l,hx,hy,hz,by norm_num,hclose,hfac,?_⟩
    intro i
    have hc (j : Fin (c.m-1+1)) : (Fin.cast (arity c) j).val = j.val := rfl
    simp only [signedNodes,asTuple,heq,hc]
    refine Fin.cases ?_ ?_ i
    · refine Or.inr ⟨l,?_,hl.trans hn.le⟩
      rw [hzero]
      change originalUpperAffineComp l (g ((0:ℕ):ℝ)) = _
      rw [Nat.cast_zero,h0]
      funext j
      fin_cases j <;> simp [originalUpperAffineComp]
    · intro j
      obtain ⟨_,_,_,_,_,u,hu,hu'⟩ := hg _ (hnode j)
      refine Or.inl ⟨u,?_,hu.trans hn.le⟩
      simp only [grid,Fin.cases_succ,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      exact hu'
  · intro i
    obtain ⟨_,_,_,_,_,u,hu,hu'⟩ := hg _ (hnode i)
    exact ⟨_,u,hbox _ (hnode i),hu.trans h6,hu'⟩

#print axioms original_nodes
#print axioms convert_path
end PaperII.LAChart
end


noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart

variable {B H σ : ℝ}

theorem signed_spacing {L : ℝ} (h5 : B^5 ≤ L) (hB : 8 ≤ B) (hH : B ≤ H) (hs : σ*σ = 1) :
    0 < L ∧ 0 < H/L ∧ H/L*4 ≤ H/2 ∧ 8*(H/L)*B^2 ≤ B⁻¹*H ∧ |σ*(H/L)| = H/L := by
  have b : 1 ≤ B := by linarith
  have h : 0 < H := by linarith
  have b0 : 0 < B := by linarith
  have h8 := (hB.trans (le_self_pow₀ b (by decide : 5 ≠ 0))).trans h5
  have l0 : 0 < L := by linarith only [h8]
  have h8' : 8*B^3 ≤ L := by
    calc
      _ ≤ B*B^3 := by gcongr
      _ = B^4 := by ring
      _ ≤ _ := (pow_le_pow_right₀ b (by decide : 4 ≤ 5)).trans h5
  refine ⟨l0,div_pos h l0,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ l0 (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left h8 h.le]
  · rw [← mul_div_assoc,div_mul_eq_mul_div,inv_mul_eq_div,div_le_div_iff₀ l0 b0]
    nlinarith only [mul_le_mul_of_nonneg_left h8' h.le]
  · have he : |σ| = 1 := by
      rw [← sq] at hs
      rcases sq_eq_one_iff.mp hs with h'|h' <;> simp [h']
    rw [abs_mul,he,one_mul,abs_of_pos (div_pos h l0)]

#print axioms signed_spacing


theorem choose_exponents (k : Model → ℕ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ ∀ P : ℝ, 2 ≤ P → 8 ≤ P^n ∧
      ∀ c, (P^n)⁻¹ ≤ ((P^(k c))⁻¹)^2/16384 := by
  let m := Finset.univ.sup k
  let n := max n₀ (m*2+14)
  have hn : m*2+14 ≤ n := le_max_right _ _
  refine ⟨n,le_max_left _ _,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  constructor
  · calc
      (8:ℝ) = 2^3 := by norm_num
      _ ≤ P^3 := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ P^n := pow_le_pow_right₀ h1 (by omega)
  intro c
  have hk : k c ≤ m := Finset.le_sup (f:=k) (Finset.mem_univ c)
  have h : (P^(k c))^2*16384 ≤ P^n := by
    calc
      _ ≤ (P^(k c))^2*P^14 := mul_le_mul_of_nonneg_left
        ((by norm_num : (16384:ℝ) ≤ 2^14).trans (pow_le_pow_left₀ (by norm_num) hP _))
        (sq_nonneg _)
      _ ≤ P^n := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h1 (by omega)
  rw [inv_pow,div_eq_mul_inv,← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h

theorem absorb_a (E : ℝ) (n : ℕ) :
    ∃ s : ℕ, ∀ P : ℝ, 2 ≤ P →
      16 * (P^E*((P^n)^60000)^6) * ((P^n)^12)^13 ≤ P^s := by
  obtain ⟨e,he⟩ := exists_nat_ge E
  refine ⟨4 + (e + n*60000*6) + n*12*13,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  have hE : P^E ≤ P^e := (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq
    (Real.rpow_natCast P e)
  have hc : (16:ℝ) ≤ P^4 := by
    exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hP _)
  rw [pow_add,pow_add,pow_add,pow_mul P (n*60000),pow_mul P n 60000,
    pow_mul P (n*12),pow_mul P n 12]
  gcongr

#print axioms choose_exponents
#print axioms absorb_a
end PaperII.LAChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart

open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)

def Realized (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 11) :=
  PathInput H K B p σ J ∧ σ*σ = 1 ∧ Valid B p

def band (H K B : ℝ) (g : RefRates) (σ : ℝ) : Set (CoefficientSpace 11) :=
  {J | ∃ p, Realized H K B p σ J ∧ large H B p = large H B g ∧
    index (p.U H) = index (g.U H) ∧ index (p.W H) = index (g.W H)}

variable {H K B P σ β : ℝ} {n : ℕ}

def Transfers (n : ℕ) (P β : ℝ) (k : Model → ℕ) :=
  ∀ (c : Model) (Δ : ℝ) (p : Tuple (c.m-1)), Signed c (k c) n P Δ p → Alternative 11 P Δ β p

theorem make_frames (c : Model) (k : Model → ℕ) (g : RefRates) (L G : ℝ)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hH : B ≤ H)
    (hs : σ*σ = 1) (hl : B^5 ≤ L)
    (hk : ∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384) (ht : Transfers n P β k)
    (hready : ∀ p, Valid B p → large H B p = large H B g →
      g.U H ≤ 2*p.U H → g.W H ≤ 2*p.W H → Ready c p (σ*(H/L)) B (G/B^60000)) :
    Frames (c.m-1) P K β (B^60000) G H (g.U H) (g.W H) (B^6) (band H K B g σ) := by
  obtain ⟨_,h1,h2,h3,_⟩ := signed_spacing hl hB hH hs
  refine ⟨fun i => σ*(H/L)*((i.val:ℝ)+1),?_⟩
  rintro J ⟨p,⟨hp,_,hv⟩,he,hu,hw⟩
  have u (r : RefRates) : 1 ≤ r.U H := le_max_left _ _
  have v (r : RefRates) : 1 ≤ r.W H := le_max_left _ _
  have ready := hready p hv he (twice (u g) (u p) hu.symm) (twice (v g) (v p) hw.symm)
  obtain ⟨l,h,hw',hd,hh⟩ := convert_path c (k c) n hP hB (by linarith : 1 ≤ H) hn (hk c)
    (u g) (v g) (twice (u p) (u g) hu) (twice (v p) (v g) hw) h1 h2 h3 hp hv ready
  exact ⟨l,h,hw',ht c _ _ hd,hh⟩

theorem band_frames (k : Model → ℕ) (g : RefRates)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hH : B ≤ H) (hs : σ*σ = 1)
    (hk : ∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384) (ht : Transfers n P β k) :
    Frames (if large H B g then 2 else 3) P K β (B^60000)
      (if large H B g then H^744*(g.U H)^1017*(g.W H)^750 else H^1726)
      H (g.U H) (g.W H) (B^6) (band H K B g σ) := by
  have h : 1 ≤ H := by linarith
  cases he : large H B g
  · have hl : B^5 ≤ B^24 := pow_le_pow_right₀ (by linarith) (by decide)
    refine make_frames .Pa k g (B^24) (H^1726) hP hB hn hH hs hl hk ht ?_
    intro p hv hq _ _
    exact parabolic_ready hB h hv (hq.trans he) (signed_spacing hl hB hH hs).2.2.2.2
  · refine make_frames .Ce k g (B^5) (H^744*(g.U H)^1017*(g.W H)^750)
      hP hB hn hH hs le_rfl hk ht ?_
    intro p hv hq hu hw
    exact cubic_ready hB h hv (hq.trans he) (signed_spacing le_rfl hB hH hs).2.2.2.2
      (le_max_left _ _) (le_max_left _ _) hu hw

#print axioms make_frames
#print axioms band_frames
end PaperII.LAChart
end

/-! II1592–1633. Select all exponents before the level and the family.
A single representative supplies the scale in each occupied band. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart

theorem regime {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H) (g : RefRates) :
    if large H B g then H ≤ g.U H * g.W H else g.U H * g.W H ≤ B^12*H := by
  split
  next he =>
    simp [large] at he
    exact (le_mul_of_one_le_left (by linarith : 0 ≤ H) (one_le_pow₀ hB)).trans he.le
  next he => simpa [large] using he

theorem sharp_realized (hTable : PaperII.LRChart.CorrectTable) (f n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ∀ {P H : ℝ} {Y : Set (CoefficientSpace 11)},
      2 ≤ P → P^n ≤ H → (∀ J ∈ Y, ∃ p σ, Realized H (P^f) (P^n) p σ J) →
      coefficientMeasure 11 Y ≤ ENNReal.ofReal (P^s * H^(-(1139:ℝ))) := by
  obtain ⟨k,hk⟩ := all_margins hTable
  obtain ⟨n,hn,hn'⟩ := choose_exponents k n₀
  obtain ⟨t,ht⟩ := signed_transport hTable n
  obtain ⟨E,_,he⟩ := volume_union f t (n*6)
  obtain ⟨s,hs⟩ := absorb_a E n
  refine ⟨n,s,hn,?_⟩
  intro P H Y hP hH hY
  obtain ⟨hB,hk'⟩ := hn' P hP
  have hb : 1 ≤ P^n := by linarith
  have h0 := zero_lt_one.trans_le (hb.trans hH)
  have h := hb.trans hH
  have hK : (P^f : ℝ) ≤ P^(f:ℝ) := by rw [Real.rpow_natCast]
  have ht' : Transfers n P t k := fun c Δ p =>
    ht P t hP le_rfl c (k c) Δ p (hk c)
  obtain ⟨m,g,σ,hr,hcard,hcov⟩ := finite_grouping Y (Realized H (P^f) (P^n))
    (large H (P^n)) (fun p => p.U H) (fun p => p.W H) hY
    (fun _ _ _ hz => ⟨hz.2.1,bounded hB h hz.2.2⟩)
  have h6 := hB.trans (le_self_pow₀ hb (by decide : 6 ≠ 0))
  have hc : ((P^n)^6)^80 ≤ (P^n)^60000 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb (by decide)
  refine (he (Y:=Y) Finset.univ (fun i => large H (P^n) (g i)) (fun i => (g i).U H)
    (fun i => (g i).W H) (fun i => band H (P^f) (P^n) (g i) (σ i))
    hP (by positivity) hK h6 (pow_mul P n 6).symm.le hc h (one_le_pow₀ hb (n:=12))
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _) (fun i _ => regime hb h (g i))
    ?_ hcard ?_).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hs P hP) (by positivity)))
  · intro i _
    obtain ⟨_,_,hσ,_⟩ := hr i
    exact band_frames k (g i) hP hB rfl hH hσ hk' ht'
  · simpa only [Finset.mem_univ,Set.iUnion_true] using hcov

#print axioms regime
#print axioms sharp_realized
end PaperII.LAChart
end
