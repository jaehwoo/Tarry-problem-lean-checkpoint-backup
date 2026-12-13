import PaperILean.CharacteristicPullback
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section

namespace PaperI.Characteristic

open Set Filter Asymptotics BoundedCharacteristic
open scoped Topology

/-- Coordinate expression of a relative Fréchet differential on the plane. -/
def relativeLinearForm (A B : ℝ) : Plane →L[ℝ] ℝ :=
  A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem relativeLinearForm_apply (A B : ℝ) (x : Plane) :
    relativeLinearForm A B x = A * x.1 + B * x.2 := by
  rfl

theorem relativeLinearForm_eta (D : Plane →L[ℝ] ℝ) :
    relativeLinearForm (D (1,0)) (D (0,1)) = D := by
  apply ContinuousLinearMap.ext
  intro x
  rw [relativeLinearForm_apply]
  have h : x = x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane) := by
    ext <;> simp
  conv_rhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul, mul_comm]

/-- Every comparison is polynomial, using the maximum norm on the plane.
Both sides of the disjunction are bounded by the same maximum norm. -/
def RelativeDifferential (f : Plane → ℝ) (S : Set Plane) (x : Plane) (A B : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧ ∀ z ∈ S,
    (z.1-x.1)^2 < r^2 → (z.2-x.2)^2 < r^2 →
    let R := (f z-f x-A*(z.1-x.1)-B*(z.2-x.2))^2
    R ≤ e^2*(z.1-x.1)^2 ∨ R ≤ e^2*(z.2-x.2)^2

theorem relativeDifferential_iff_hasFDerivWithinAt {f : Plane → ℝ} {S : Set Plane}
    (x : Plane) (A B : ℝ) :
    RelativeDifferential f S x A B ↔ HasFDerivWithinAt f (relativeLinearForm A B) S x := by
  have hn (z : Plane) : ‖z - x‖ = max |z.1 - x.1| |z.2 - x.2| := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  have hdist (z : Plane) : dist z x = max |z.1 - x.1| |z.2 - x.2| := by
    rw [dist_eq_norm,hn]
  have hbox (z : Plane) {r : ℝ} (hr : 0 < r) :
      dist z x < r ↔ (z.1-x.1)^2 < r^2 ∧ (z.2-x.2)^2 < r^2 := by
    rw [hdist,max_lt_iff]
    have hf (w : ℝ) : |w| < r ↔ w^2 < r^2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg w) hr.le).symm
    rw [hf,hf]
  have hbound (z : Plane) {e : ℝ} (he : 0 < e) :
      ‖f z - f x - relativeLinearForm A B (z - x)‖ ≤ e * ‖z - x‖ ↔
      let R := (f z-f x-A*(z.1-x.1)-B*(z.2-x.2))^2
      R ≤ e^2*(z.1-x.1)^2 ∨ R ≤ e^2*(z.2-x.2)^2 := by
    simp only [Real.norm_eq_abs,relativeLinearForm_apply, Prod.fst_sub, Prod.snd_sub, hn,
      ← sub_sub]
    rw [mul_max_of_nonneg _ _ he.le,le_max_iff]
    have hs (w w' : ℝ) : |w| ≤ e*|w'| ↔ w^2 ≤ e^2*w'^2 := by
      simpa only [sq_abs,mul_pow] using
        (sq_le_sq₀ (abs_nonneg w) (mul_nonneg he.le (abs_nonneg w'))).symm
    rw [hs,hs]
  rw [HasFDerivWithinAt, hasFDerivAtFilter_iff_isLittleO, isLittleO_iff]
  constructor
  · intro h e he
    obtain ⟨r, hr, hnear⟩ := h e he
    apply eventually_nhdsWithin_iff.mpr
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨r,hr,fun z hz hzS => ?_⟩
    obtain ⟨h₁,h₂⟩ := (hbox z hr).mp hz
    exact (hbound z he).mpr (hnear z hzS h₁ h₂)
  · intro h e he
    obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h he))
    refine ⟨r,hr,fun z hz h₁ h₂ => ?_⟩
    exact (hbound z he).mp (hnear ((hbox z hr).mpr ⟨h₁,h₂⟩) hz)

/-- An actual trajectory living in a piece reads every relative differential
there as the same one-dimensional derivative. -/
theorem relativeDifferential_reads_trajectory {S : Set Plane} {f : Plane → ℝ}
    {y : ℝ → ℝ} {t A B velocity : ℝ}
    (h : RelativeDifferential f S (y t,t) A B) (hy : HasDerivAt y velocity t)
    (hlocal : ∀ᶠ u in 𝓝 t, (y u,u) ∈ S) :
    HasDerivAt (fun u => f (y u,u)) (A * velocity + B) t := by
  let T : Set ℝ := {u | (y u,u) ∈ S}
  have hT : T ∈ 𝓝 t := hlocal
  have hpath := hy.prodMk (hasDerivAt_id t)
  have hD : HasFDerivWithinAt f (relativeLinearForm A B) S ((fun u => (y u,u)) t) :=
    (relativeDifferential_iff_hasFDerivWithinAt (y t,t) A B).mp h
  have hc := hD.comp_hasDerivWithinAt (f := fun u => (y u,u)) t
    (hpath.hasDerivWithinAt (s := T)) (fun u hu => hu)
  have he := hc.hasDerivAt hT
  simpa only [relativeLinearForm_apply,mul_one,Function.comp_apply,id_eq] using he

end PaperI.Characteristic
