import SXScale
import TCalibration

/-! II1362–1366, II1388–1392. The signed short clock changes the source scales
before comparing the three sextic minors. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (RefRates Centre nonzero_clock)
open PaperII.SRChart
namespace PaperII.SFChart

inductive Test | mixed | ordered | cubic
  deriving DecidableEq, Fintype

def Test.cert : Test → Model
  | .mixed => .Mf
  | .ordered => .Pf
  | .cubic => .Cf

def Test.flow : Test → PaperII.FChart.Model
  | .mixed => .M5
  | .ordered => .P4
  | .cubic => .C4

def ReadyTest (c : Test) (p : RefRates) (w B G : ℝ) :=
  ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧
    Centre c.flow B (w*y/x*p.a) (w^2/x*p.c) (w^2/y*p.d) ∧ G ≤ |c.cert.factor x y w|

variable {x y H B L w : ℝ} {p : RefRates}

theorem factorM (hw : w ≠ 0) (hx : x ≠ 0) :
    |Model.factor .Mf x 1 w| = |x|^76*|w|^99 := by
  have he : Model.factor .Mf x 1 w = x^76*w^99 := by
    change x^126*1^126*w^126 / (x^50*1^202*w^27) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorP (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    |Model.factor .Pf x y w| = |x|^80*|w|^71 := by
  have he : Model.factor .Pf x y w = x^80*w^71 := by
    change x^126*y^126*w^126 / (x^46*y^126*w^55) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorC (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    |Model.factor .Cf x y w| = |x|^92*|y|^37*|w|^30 := by
  have he : Model.factor .Cf x y w = x^92*y^37*w^30 := by
    change x^126*y^126*w^126 / (x^34*y^89*w^96) = _
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]

theorem calibrateM (hH : 0 < H) (hL : 0 < L) (hw : |w| = H/L)
    (ha : 0 < p.r H) :
    ReadyTest .mixed p w B ((p.r H)^76 * H^99/L^175) := by
  have hz := nonzero_clock hH hL hw
  have hα : p.a ≠ 0 := abs_pos.mp (pos_of_mul_pos_right ha hH.le)
  refine ⟨w*p.a,1,mul_ne_zero hz hα,one_ne_zero,hz,?_,?_⟩
  · change w*1/(w*p.a)*p.a = 1
    field_simp
  · rw [Test.cert,factorM hz (mul_ne_zero hz hα),abs_mul,hw,RefRates.r]
    exact le_of_eq (by ring)
theorem calibrateP (hH : 0 < H) (hL : 0 < L) (hw : |w| = H/L)
    (hB : 0 < B) (hc : 0 < p.v H)
    (hs : B*|p.a| * p.U H ≤ L*p.v H) :
    ReadyTest .ordered p w B ((p.v H)^80 * H^151/L^231) := by
  have hz := nonzero_clock hH hL hw
  have hχ : p.c ≠ 0 := abs_pos.mp (pos_of_mul_pos_right hc hH.le)
  have hU : 0 < p.U H := zero_lt_one.trans_le (le_max_left _ _)
  have hx := mul_ne_zero (pow_ne_zero 2 hz) hχ
  have hy : p.U H / L^2 ≠ 0 := by positivity
  refine ⟨w^2*p.c,p.U H/L^2,hx,hy,hz,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · rw [abs_mul,abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (div_pos hU (pow_pos hL 2)),hw]
      have ho : 0 < |p.c| := abs_pos.mpr hχ
      unfold RefRates.v at hs
      field_simp
      rw [div_le_div_iff₀ (by positivity) hB]
      nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ H*L^2 by positivity)]
    · field_simp
    · rw [abs_mul,abs_div,abs_pow,hw,abs_of_pos (div_pos hU (pow_pos hL 2))]
      have hm : H^2*|p.d| ≤ p.U H := le_max_right _ _
      field_simp
      exact (div_le_one hU).mpr hm
  · rw [Test.cert,factorP hx hy hz,abs_mul,abs_pow,hw,RefRates.v]
    exact le_of_eq (by ring)
theorem calibrateC (hH : 0 < H)
    (hL : 0 < L) (hw : |w| = H/L) (hB : 0 < B) (ha : 0 < p.r H) (hd : 0 < p.u H)
    (hs : B*L*H*p.v H ≤ p.r H*p.u H) :
    ReadyTest .cubic p w B ((p.r H)^92*H^30*(p.u H)^129/L^380) := by
  have hz := nonzero_clock hH hL hw
  have hα : p.a ≠ 0 := abs_pos.mp (pos_of_mul_pos_right ha hH.le)
  have hδ : p.d ≠ 0 := abs_pos.mp (pos_of_mul_pos_right hd (sq_nonneg H))
  have hx : w^3*p.a*p.d ≠ 0 := by positivity
  have hy : w^2*p.d ≠ 0 := by positivity
  refine ⟨w^3*p.a*p.d,w^2*p.d,hx,hy,hz,?_,?_⟩
  · have h1 : w*(w^2*p.d)/(w^3*p.a*p.d)*p.a = 1 := by field_simp; ring
    have h2 : |w^2/(w^3*p.a*p.d)*p.c| ≤ B⁻¹ := by
      rw [abs_mul,abs_div,abs_mul,abs_mul,abs_pow,abs_pow,hw]
      have ho := abs_pos.mpr hα
      have ho' := abs_pos.mpr hδ
      unfold RefRates.v RefRates.r RefRates.u at hs
      rw [show B*L*H*(H*|p.c|) = H^2*(B*L*|p.c|) by ring,
        show H*|p.a| * (H^2*|p.d|) = H^2*(H*|p.a| * |p.d|) by ring] at hs
      have hh := le_of_mul_le_mul_left hs (pow_pos hH 2)
      field_simp
      rw [div_le_div_iff₀ (by positivity) hB]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ H^2*L^2 by positivity)]
    have h3 : w^2/(w^2*p.d)*p.d = 1 := by field_simp
    exact ⟨h1,h2,h3⟩
  · rw [Test.cert,factorC hx hy hz]
    simp only [abs_mul,abs_pow,hw,RefRates.u,RefRates.r]
    exact le_of_eq (by ring)
#print axioms factorM
#print axioms factorP
#print axioms factorC
#print axioms calibrateM
#print axioms calibrateP
#print axioms calibrateC
end PaperII.SFChart
