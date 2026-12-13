import PaperILean.OriginalUpperBodyFlow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter Set MeasureTheory
open scoped Topology

noncomputable section
namespace RegularIntervalPreparation

/-- Along a Borel family, the ordinary-coordinate derivative on the active set is jointly
measurable after extension by zero. Only derivatives at active points are required. -/
theorem measurable_active_tangent {X : Type*} [MeasurableSpace X]
    {E : Set (X × ℝ)} (hE : MeasurableSet E)
    {g v : X × ℝ → Fin 6 → ℝ} (hg : Measurable g)
    (hd : ∀ p ∈ E, HasDerivAt (fun t => g (p.1,t)) (v p) p.2) :
    Measurable (E.indicator v) := by
  classical
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh : Tendsto h atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall (fun n => by
      change 0 < 1 / ((n : ℝ) + 1)
      positivity)⟩
  let q (n : ℕ) (p : X × ℝ) := (h n)⁻¹ • (g (p.1,p.2 + h n) - g p)
  have hq (n : ℕ) : Measurable (E.indicator (q n)) := by
    apply Measurable.indicator _ hE
    exact measurable_const.smul ((hg.comp (measurable_fst.prodMk
      (measurable_snd.add measurable_const))).sub hg)
  apply measurable_of_tendsto_metrizable hq
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p ∈ E
  · simp only [Set.indicator_of_mem hp]
    exact (hd p hp).tendsto_slope_zero_right.comp hh
  · simp only [Set.indicator_of_not_mem hp]
    exact tendsto_const_nhds

/-- The four possible omissions in the regular one-dimensional charts, indexed in the
original generator order `(A,C,Tx,D,Ty,Tz)`. -/
inductive RegularClockComponent where
  | A | D | Ty | Tz

def RegularClockComponent.index : RegularClockComponent → Fin 6
  | .A => 0
  | .D => 3
  | .Ty => 4
  | .Tz => 5

/-- Use the project's body-coordinate map on the actual ordinary tangent. The tangent is
set to zero outside the active arc. -/
def bodyClock {X : Type*} (c : RegularClockComponent) (E : Set (X × ℝ))
    (g v : X × ℝ → Fin 6 → ℝ) (p : X × ℝ) : ℝ :=
  PaperI.originalAffineBodyCoordinates (g p) (E.indicator v p) c.index

theorem bodyClock_on_arc {X : Type*} (c : RegularClockComponent) {E : Set (X × ℝ)}
    (g v : X × ℝ → Fin 6 → ℝ) {p : X × ℝ} (hp : p ∈ E) :
    bodyClock c E g v p = PaperI.originalAffineBodyCoordinates (g p) (v p) c.index := by
  simp [bodyClock, hp]

theorem measurable_bodyClock {X : Type*} [MeasurableSpace X]
    (c : RegularClockComponent) {E : Set (X × ℝ)} (hE : MeasurableSet E)
    {g v : X × ℝ → Fin 6 → ℝ} (hg : Measurable g)
    (hd : ∀ p ∈ E, HasDerivAt (fun t => g (p.1,t)) (v p) p.2) :
    Measurable (bodyClock c E g v) := by
  have ht := measurable_pi_iff.mp (measurable_active_tangent hE hg hd)
  have hx := measurable_pi_iff.mp hg
  cases c
  · exact ht 0
  · exact ht 3
  · exact (ht 4).sub ((hx 3).mul (ht 5))
  · exact ht 5

theorem abs_bodyClock_le {X : Type*} (c : RegularClockComponent) {E : Set (X × ℝ)}
    {g v : X × ℝ → Fin 6 → ℝ} {p : X × ℝ} {M : ℝ} (hp : p ∈ E)
    (hM : 0 ≤ M) (hx : |g p 3| ≤ M) (ht : ∀ i, |v p i| ≤ 1) :
    |bodyClock c E g v p| ≤ 1 + M := by
  rw [bodyClock_on_arc c g v hp]
  cases c
  · exact (ht 0).trans (by linarith)
  · exact (ht 3).trans (by linarith)
  · change |v p 4 - g p 3 * v p 5| ≤ 1 + M
    calc
      _ ≤ |v p 4| + |g p 3| * |v p 5| := by rw [← abs_mul]; apply abs_sub
      _ ≤ 1 + M * 1 := add_le_add (ht 4) (mul_le_mul hx (ht 5) (abs_nonneg _) hM)
      _ = _ := by ring
  · exact (ht 5).trans (by linarith)

#print axioms measurable_active_tangent
#print axioms bodyClock_on_arc
#print axioms measurable_bodyClock
#print axioms abs_bodyClock_le
end RegularIntervalPreparation
