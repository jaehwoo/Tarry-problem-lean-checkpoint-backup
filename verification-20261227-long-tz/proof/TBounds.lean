import TFrame
import TPath

/-! Compare the reference body rate first. This isolates the small
off-model terms from the relative errors on the whole closed slot. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

def Centre (c : Model) (B a b d : ℝ) : Prop :=
  match c with
  | .M5 => a = 1
  | .P4 => |a| ≤ B⁻¹ ∧ b = 1 ∧ |d| ≤ 1
  | .C5 | .C4 => a = 1 ∧ |b| ≤ B⁻¹ ∧ d = 1

variable {B H x y w ε : ℝ}

theorem frozen_test (c : Model) (hB : 1 ≤ B) (he : 0 < ε) (he1 : ε ≤ 1)
    (hsmall : B⁻¹ ≤ ε^2 / 16384)
    {a b d a' b' d' : ℝ} (h : Centre c B a b d)
    (ha : Rel B⁻¹ a' a) (hb : Rel B⁻¹ b' b) (hd : Rel B⁻¹ d' d) :
    FlowBounds c ε 32 a' b' d' := by
  have h1 := inv_le_one_of_one_le₀ hB
  have h2 : 2*B⁻¹ ≤ ε/256 := by nlinarith [mul_le_mul_of_nonneg_left he1 he.le]
  have unit {u v : ℝ} (hr : Rel B⁻¹ u v) (hv : v = 1) : |u-1| ≤ ε/256 := by
    subst v
    unfold DChart.Rel at hr
    rw [abs_one,mul_one] at hr
    linarith only [h2,he,hr]
  have hC (hc : a = 1 ∧ |b| ≤ B⁻¹ ∧ d = 1) :
      |a'-1| ≤ ε/256 ∧ |b'| ≤ ε/256 ∧ |d'-1| ≤ ε/256 :=
    ⟨unit ha hc.1,(hb.bound h1).trans ((mul_le_mul_of_nonneg_left hc.2.1 (by norm_num)).trans h2),
      unit hd hc.2.2⟩
  cases c with
  | M5 => exact unit ha h
  | P4 =>
    obtain ⟨h0,h1',h3⟩ := h
    exact ⟨(ha.bound h1).trans (by linarith only [h0,hsmall]),unit hb h1',
      (hd.bound h1).trans (by linarith only [h3])⟩
  | C5 => exact hC h
  | C4 => exact hC h

def ReadyTest (c : Model) (p : RefRates) (w B G : ℝ) :=
  ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧
    Centre c B (w*y/x*p.a) (w^2/x*p.c) (w^2/y*p.d) ∧ G ≤ |c.factor x y w|

theorem factorM (hw : w ≠ 0) :
    |Model.factor .M5 x 1 w| = |x|^35*|w|^20 := by
  have he : Model.factor .M5 x 1 w = x^35*w^20 := by
    change x^35*1^35*w^35 / (x^0*1^70*w^15) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorP (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    |Model.factor .P4 x y w| = |x|^31*|w|^4 := by
  have he : Model.factor .P4 x y w = x^31*w^4 := by
    change x^35*y^35*w^35 / (x^4*y^35*w^31) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorC5 (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    |Model.factor .C5 x y w| = |x|^27*|w|^27/|y|^13 := by
  have he : Model.factor .C5 x y w = x^27*w^27/y^13 := by
    change x^35*y^35*w^35 / (x^8*y^48*w^8) = _
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_pow,abs_pow,abs_pow]

theorem factorC4 (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    |Model.factor .C4 x y w| = |x|^29*|y|^6*|w|^6 := by
  have he : Model.factor .C4 x y w = x^29*y^6*w^6 := by
    change x^35*y^35*w^35 / (x^6*y^29*w^29) = _
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]

#print axioms frozen_test
#print axioms factorM
#print axioms factorP
#print axioms factorC5
#print axioms factorC4
end PaperII.FChart
