import RegularBodyClock
import RegularHalfArcStop

open Filter Set MeasureTheory
open scoped Topology

noncomputable section
namespace RegularIntervalPreparation

def arcDomain {X : Type*} (a b : X → ℝ) : Set (X × ℝ) :=
  {p | p.2 ∈ Ioo (a p.1) (b p.1)}

/-- The clock uses the actual derivative in the ordinary group coordinate. -/
def arcClock {X : Type*} (c : RegularClockComponent) (a b : X → ℝ)
    (g : X × ℝ → Fin 6 → ℝ) :=
  bodyClock c (arcDomain a b) g (fun p => deriv (fun t => g (p.1,t)) p.2)

/-- I1428 and I1434 for a measurably indexed family of cut graph arcs. The ordinary coordinate
may depend on the parameter. Its tangent dominance and the physical window suffice for both
the clock bound and the number of halvings. -/
theorem first_actual_arc_stop {X : Type*} [MeasurableSpace X]
    (c : RegularClockComponent) (side : HalfArcEnd) (M : ℝ) (hM : 0 ≤ M)
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b) (hab : ∀ x, a x ≤ b x)
    (g : X × ℝ → Fin 6 → ℝ) (hg : Measurable g) (coord : X → Fin 6)
    (hcoord : ∀ x s, s ∈ Ioo (a x) (b x) → g (x,s) (coord x) = s)
    (hd : ∀ x s, s ∈ Ioo (a x) (b x) → DifferentiableAt ℝ (fun t => g (x,t)) s)
    (hmax : ∀ x s, s ∈ Ioo (a x) (b x) → ∀ i,
      |deriv (fun t => g (x,t)) s i| ≤ |deriv (fun t => g (x,t)) s (coord x)|)
    (hwindow : ∀ x s, s ∈ Ioo (a x) (b x) → ∀ i, |g (x,s) i| ≤ M) :
    let speed := arcClock c a b g
    Measurable speed ∧
    (∀ n x, halfArcTail side a b speed n x ≤ ((1 + M) * (b x - a x)) / 2^(n+1)) ∧
    ∃ stop : X → ℕ, Measurable stop ∧
      (∀ n, {x | stop x = n} = {x | halfArcTail side a b speed n x ≤ 1} ∩
        ⋂ j : Fin n, {x | 1 < halfArcTail side a b speed j.val x}) ∧
      ∀ x, stop x ≤ (⌈(1+M)*M⌉₊).log2 + 1 ∧ halfArcTail side a b speed (stop x) x ≤ 1 ∧
        ∀ j < stop x, 1 < halfArcTail side a b speed j x := by
  let speed := arcClock c a b g
  have hE : MeasurableSet (arcDomain a b) :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst))
  have hm : Measurable speed := measurable_bodyClock c hE hg (fun p hp =>
    (hd p.1 p.2 hp).hasDerivAt)
  have hbound (x : X) (s : ℝ) (hs : s ∈ Ioo (a x) (b x)) : |speed (x,s)| ≤ 1+M := by
    have hc : ∀ᶠ t in 𝓝 s, g (x,t) (coord x) = t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun t ht => hcoord x t ht)
    have hone : HasDerivAt (fun t => g (x,t) (coord x)) 1 s :=
      (hasDerivAt_id s).congr_of_eventuallyEq hc
    have heq := ((hasDerivAt_pi.mp (hd x s hs).hasDerivAt) (coord x)).unique hone
    exact abs_bodyClock_le c (E := arcDomain a b) hs hM (hwindow x s hs 3)
      (fun i => by simpa only [heq, abs_one] using hmax x s hs i)
  have hwidth (x : X) : b x - a x ≤ 2*M := by
    rcases (hab x).eq_or_lt with hx | hx
    · rw [hx]; linarith
    have hsub : Ioo (a x) (b x) ⊆ Icc (-M) M := by
      intro s hs
      exact abs_le.mp ((hcoord x s hs) ▸ (hwindow x s hs (coord x)))
    have hclosed := closure_minimal hsub isClosed_Icc
    rw [closure_Ioo hx.ne] at hclosed
    obtain ⟨hlo, hhi⟩ := (Icc_subset_Icc_iff (hab x)).mp hclosed
    linarith
  refine ⟨hm, ?_, first_endpoint_half_arc_stop side M hM a b speed ha hb hm hab hwidth hbound⟩
  intro n x
  refine (halfArcTail_le side hm (1+M) n x (hab x) (hbound x)).trans_eq ?_
  rw [halfArcWidth_eq]
  ring

#print axioms first_actual_arc_stop
end RegularIntervalPreparation
