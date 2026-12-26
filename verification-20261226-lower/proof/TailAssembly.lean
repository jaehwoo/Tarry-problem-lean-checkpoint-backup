import TailScales
import TailFrame
open PaperI
noncomputable section
namespace PaperII.AdaptiveTail

/-- Fixed constants of the resolution. A bounds both relative frame changes,
    M the minimizing jet sum, b = c_* / C_rad, D the upper radius constant,
    H the support radius, Bamp the finite scaled derivative bound, V the mass. -/
structure Bounds where
  C₀ : ℝ
  A : ℝ
  M : ℝ
  b : ℝ
  D : ℝ
  H : ℝ
  Bamp : ℝ
  V : ℝ
  hc : 0 < C₀
  ha : 1 ≤ A
  hm : 0 ≤ M
  hb : 0 < b
  hd : 0 < D
  hh : 1 ≤ H
  hf : 0 ≤ Bamp
  hv : 0 ≤ V

structure Parent where
  c : PhysicalSpace
  B : PositiveFrame
  r : ℝ
  a : PhysicalSpace → ℂ

namespace Parent
def amp (j : Parent) (z : PhysicalSpace) := j.a (j.c + j.r • j.B.val.mulVec z)
def u (j : Parent) (P : CoefficientSpace 3) := jetTensorHSNorm P j.c j.B.val 3
def ell (j : Parent) (P : CoefficientSpace 3) := linearJetEuclideanNorm P j.c j.B.val
def mass (j : Parent) := j.r ^ 3 * j.B.val.det
def value (j : Parent) (P : CoefficientSpace 3) := amplitudeIntegral j.a P

/-- II626 and II627 on the selected set. -/
def above (j : Parent) (K : ℝ) (P : CoefficientSpace 3) :=
  if eta K < j.u P ∧ j.ell P ≤ K then j.value P else 0
def below (j : Parent) (K : ℝ) (P : CoefficientSpace 3) :=
  if j.u P ≤ eta K ∧ j.ell P ≤ small K then j.value P else 0
def omitted (j : Parent) (K : ℝ) (P : CoefficientSpace 3) :=
  if cutoff K (j.u P) < j.ell P then j.value P else 0

theorem residual (j : Parent) (K : ℝ) (P : CoefficientSpace 3) :
    j.value P - (j.above K P + j.below K P) = j.omitted K P := by
  by_cases h : eta K < j.u P
  · by_cases l : j.ell P ≤ K
    · simp [above, below, omitted, cutoff, h, not_le.mpr h, l, not_lt.mpr l]
    · simp [above, below, omitted, cutoff, h, not_le.mpr h, l, lt_of_not_ge l]
  · by_cases l : j.ell P ≤ small K
    · simp [above, below, omitted, cutoff, h, le_of_not_gt h, l, not_lt.mpr l]
    · simp [above, below, omitted, cutoff, h, le_of_not_gt h, l, lt_of_not_ge l]
end Parent

/-- Each hypothesis is a local property of a selected label. The reference
    frame U is the representative of the minimizing ellipsoid at j.c.
    Only its comparison with j.B and jet bound are used. -/
structure Selected (q : Bounds) (N : ℕ) (K W : ℝ) (P : CoefficientSpace 3)
    (U : PositiveFrame) (j : Parent) : Prop where
  forward : relative U j.B q.A
  backward : relative j.B U q.A
  jets : total P j.c U ≤ q.M
  pos : 0 < j.r
  lower : q.b * Real.sqrt (lam K W q.C₀) / (eta K + jetTensorHSNorm P j.c U.val 3) ≤ j.r
  upper : j.r ≤ q.D * Real.sqrt (lam K W q.C₀) / eta K
  smooth : SmoothCompactAmplitude j.a
  support : ∀ z ∈ tsupport j.amp, physicalEuclideanNorm z ≤ q.H
  deriv : ∀ z ∈ tsupport j.amp, ∀ n ≤ N, ‖iteratedFDeriv ℝ n j.amp z‖ ≤ q.Bamp

namespace Bounds
def loss (q : Bounds) := (1 + q.M + (9*q.A)^3) * Real.sqrt q.C₀ / q.b
def fixedJetThreshold (q : Bounds) :=
  2 * phaseJetConstant 3 q.H ((9*q.A)^3 * q.M) + 1
def K₀ (q : Bounds) :=
  max 1 (max ((q.D / Real.sqrt q.C₀)^6) (q.fixedJetThreshold^4))

theorem loss_pos (q : Bounds) : 0 < q.loss := by
  have hm := q.hm
  have ha : 0 < q.A := zero_lt_one.trans_le q.ha
  have hb := q.hb
  have hc := q.hc
  unfold loss
  positivity

theorem threshold_nonneg (q : Bounds) : 0 ≤ q.fixedJetThreshold := by
  have hm := q.hm
  have ha : 0 < q.A := zero_lt_one.trans_le q.ha
  have hx := phaseJetConstant_nonneg 3 q.H ((9*q.A)^3*q.M) (zero_le_one.trans q.hh) (by positivity)
  unfold fixedJetThreshold
  positivity
end Bounds

theorem Selected.mass_nonneg {q N K W P U j} (h : Selected q N K W P U j) : 0 ≤ j.mass :=
  mul_nonneg (pow_nonneg h.pos.le _) j.B.property.le

theorem Selected.comparison {q N K W P U j} (h : Selected q N K W P U j)
    (hk : 1 ≤ K) (hw : 1 ≤ W) :
    target K W ≤ q.loss * (j.r * cutoff K (j.u P)) := by
  have ha : 0 ≤ q.A := zero_le_one.trans q.ha
  have hp := eta_pos (zero_lt_one.trans_le hk)
  have hj := jetTensorHSNorm_nonneg P j.c U.val 3
  exact cutoff_compatible hk (zero_lt_one.trans_le hw) q.hc
    (show 0 ≤ (9*q.A)^3 by positivity) q.hm h.pos q.hb
    (jet_relative P j.c j.B U ha h.backward 3) ((cubic_le_total P j.c U).trans h.jets)
    ((div_le_iff₀ (add_pos_of_pos_of_nonneg hp hj)).mp h.lower)

/-- Monotonicity in the omitted frequency. This uses no lower bound on target. -/
theorem transfer {X B t y L : ℝ} {N : ℕ} (hb : 0 ≤ B) (ht : 0 < t) (hy : 0 < y)
    (h : t ≤ L * y) (hs : X ≤ B / y ^ N) : X ≤ B * L ^ N / t ^ N := by
  apply hs.trans
  rw [div_le_div_iff₀ (pow_pos hy _) (pow_pos ht _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h N) hb

variable {ι δ : Type*} [Fintype δ] [DecidableEq δ]

def groups (s : Finset ι) (shape : ι → δ) (p : ι → Parent)
    (K : ℝ) (P : CoefficientSpace 3) : ℂ :=
  ∑ d, ((∑ i ∈ s.filter (fun i => shape i = d), (p i).above K P) +
        (∑ i ∈ s.filter (fun i => shape i = d), (p i).below K P))

theorem exact_residual (s : Finset ι) (shape : ι → δ) (p : ι → Parent)
    (a : PhysicalSpace → ℂ) (K : ℝ) (P : CoefficientSpace 3)
    (hid : ∀ x, a x = ∑ i ∈ s, (p i).a x)
    (hf : ∀ i ∈ s, SmoothCompactAmplitude (p i).a) :
    amplitudeIntegral a P - groups s shape p K P = ∑ i ∈ s, (p i).omitted K P := by
  rw [split_integral s a (fun i => (p i).a) P hid hf, groups, Finset.sum_add_distrib,
      Finset.sum_fiberwise, Finset.sum_fiberwise, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => (p i).residual K P)

#print axioms Parent.residual
#print axioms Selected.comparison
#print axioms transfer
#print axioms exact_residual
end PaperII.AdaptiveTail
