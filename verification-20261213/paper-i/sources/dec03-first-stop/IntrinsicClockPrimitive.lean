import RegularArcShellStop
import RegularOmittedClock
import OrdinarySheetRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PaperI.RegularIntrinsicPrimitive
open RegularIntervalPreparation

/-- Normalize the signed intrinsic clock at the left endpoint. Its defining density
is extended by zero off the open arc, so no endpoint value or limiting tangent is used. -/
def primitive (a b : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in a..s, (Ioo a b).indicator f r

/-- A nonvanishing bounded continuous density has a continuous signed clock on the
closed interval with the indicated interior derivative. The absolute change on each
closed subinterval equals the integral of the absolute density on its open interior. -/
theorem signed_primitive {a b C : ℝ} (f : ℝ → ℝ) (hc : ContinuousOn f (Ioo a b))
    (hn : ∀ s ∈ Ioo a b, f s ≠ 0) (hb : ∀ s ∈ Ioo a b, |f s| ≤ C) :
    Continuous (primitive a b f) ∧ primitive a b f a = 0 ∧
    (∀ s ∈ Ioo a b, HasDerivAt (primitive a b f) (f s) s) ∧
    ((∀ s ∈ Ioo a b, 0 < f s) ∧ StrictMonoOn (primitive a b f) (Icc a b) ∨
     (∀ s ∈ Ioo a b, f s < 0) ∧ StrictAntiOn (primitive a b f) (Icc a b)) ∧
    ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |primitive a b f v - primitive a b f u| = ∫ r in Ioo u v, |f r| := by
  let F := (Ioo a b).indicator f
  let T := primitive a b f
  have hint : IntegrableOn f (Ioo a b) := by
    have hC : IntegrableOn (fun _ : ℝ => C) (Ioo a b) :=
      integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
    apply Integrable.mono' hC (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
      with r hr using hb r hr
  have hF : Integrable F := hint.integrable_indicator measurableSet_Ioo
  have hTc : Continuous T := intervalIntegral.continuous_primitive (fun _ _ => hF.intervalIntegrable) a
  have hD (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt T (f s) s := by
    have he : F =ᶠ[𝓝 s] f := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun t ht => indicator_of_mem ht _)
    rw [← he.self_of_nhds]
    exact intervalIntegral.integral_hasDerivAt_right hF.intervalIntegrable
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter
      ((hc.continuousAt (isOpen_Ioo.mem_nhds hs)).congr_of_eventuallyEq he)
  have hsign : (∀ s ∈ Ioo a b, 0 < f s) ∨ ∀ s ∈ Ioo a b, f s < 0 := by
    by_cases h : ∀ s ∈ Ioo a b, 0 < f s
    · exact Or.inl h
    · push_neg at h
      obtain ⟨s,hs,hs'⟩ := h
      right
      intro t ht
      apply lt_of_not_ge
      intro ht'
      obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value hs ht hc ⟨hs',ht'⟩
      exact hn u hu he
  have orient : ((∀ s ∈ Ioo a b, 0 < f s) ∧ StrictMonoOn T (Icc a b)) ∨
      ((∀ s ∈ Ioo a b, f s < 0) ∧ StrictAntiOn T (Icc a b)) := by
    rcases hsign with h | h
    · refine Or.inl ⟨h, strictMonoOn_of_deriv_pos (convex_Icc a b) hTc.continuousOn ?_⟩
      intro s hs
      rw [interior_Icc] at hs
      rw [(hD s hs).deriv]
      exact h s hs
    · refine Or.inr ⟨h, strictAntiOn_of_deriv_neg (convex_Icc a b) hTc.continuousOn ?_⟩
      intro s hs
      rw [interior_Icc] at hs
      rw [(hD s hs).deriv]
      exact h s hs
  refine ⟨hTc, by simp [primitive], hD, orient, ?_⟩
  intro u v hau huv hvb
  have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hau hvb
  have heq : T v - T u = ∫ r in Ioo u v, f r := by
    change ((∫ r in a..v, F r) - ∫ r in a..u, F r) = _
    rw [intervalIntegral.integral_interval_sub_left hF.intervalIntegrable hF.intervalIntegrable,
      intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => indicator_of_mem (hsub hr) _)
  have hu : u ∈ Icc a b := ⟨hau, huv.trans hvb⟩
  have hv : v ∈ Icc a b := ⟨hau.trans huv, hvb⟩
  change |T v - T u| = _
  rcases orient with ⟨h,hmono⟩ | ⟨h,hanti⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono.monotoneOn hu hv huv)), heq]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => (abs_of_pos (h r (hsub hr))).symm)
  · rw [abs_of_nonpos (sub_nonpos.mpr (hanti.antitoneOn hu hv huv)), heq, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => (abs_of_neg (h r (hsub hr))).symm)

open RegularCorrectionDerivative RegularSectionDifferential

set_option maxRecDepth 10000 in
/-- The signed primitive of the actual omitted body coordinate. The shell tail
is its absolute endpoint displacement for both endpoint choices, including when
a boundary point has no analytic graph germ. -/
theorem actual_clock_primitive {X : Type*} {k : ℕ} (S : AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (q : Fin 5 → ℝ)
    (c : RegularClockComponent) (j : Fin 6) (a b : X → ℝ)
    (g : X × ℝ → Fin 6 → ℝ) (x : X) (M : ℝ) (hM : 0 ≤ M) (hab : a x ≤ b x)
    (hg : ∀ s ∈ Ioo (a x) (b x), AnalyticAt ℝ (fun t => g (x,t)) s)
    (hcoords : ∀ t ∈ Ioo (a x) (b x), orbitOutputMap S rows (g (x,t)) = q ∧ g (x,t) j = t)
    (hpivot : ∀ t ∈ Ioo (a x) (b x),
      ((augmentedOrbitMatrix k (augmentedPullback S (g (x,t)))).submatrix rows c.index.succAbove).det ≠ 0)
    (hwindow : ∀ t ∈ Ioo (a x) (b x), |g (x,t) 3| ≤ M)
    (hslopes : ∀ t ∈ Ioo (a x) (b x), ∀ l, |deriv (fun r => g (x,r) l) t| ≤ 1) :
    let speed := arcClock c a b g
    let f := fun t => speed (x,t)
    let T := primitive (a x) (b x) f
    Continuous T ∧ T (a x) = 0 ∧
    (∀ t ∈ Ioo (a x) (b x), HasDerivAt T (f t) t) ∧
    ((∀ t ∈ Ioo (a x) (b x), 0 < f t) ∧ StrictMonoOn T (Icc (a x) (b x)) ∨
     (∀ t ∈ Ioo (a x) (b x), f t < 0) ∧ StrictAntiOn T (Icc (a x) (b x))) ∧
    ∀ side n, halfArcTail side a b speed n x =
      |T (halfArcHi side a b n x) - T (halfArcLo side a b n x)| := by
  let G (s : ℝ) := g (x,s)
  let f (t : ℝ) := arcClock c a b g (x,t)
  let raw (t : ℝ) := originalAffineBodyCoordinates (G t) (deriv G t) c.index
  have eqIn {s : ℝ} (hs : s ∈ Ioo (a x) (b x)) : f s = raw s :=
    bodyClock_on_arc c g _ (show (x,s) ∈ arcDomain a b from hs)
  have hc : ContinuousOn f (Ioo (a x) (b x)) := by
    intro t ht
    have hG : AnalyticAt ℝ G t := hg t ht
    have hD (l : Fin 6) : ContinuousAt (fun s => deriv G s l) t :=
      (continuous_apply l).continuousAt.comp hG.deriv.continuousAt
    have hP (l : Fin 6) : ContinuousAt (fun s => G s l) t :=
      (continuous_apply l).continuousAt.comp hG.continuousAt
    have hraw : ContinuousAt raw t := by
      cases c
      · exact hD 0
      · exact hD 3
      · exact (hD 4).sub ((hP 3).mul (hD 5))
      · exact hD 5
    exact (hraw.congr_of_eventuallyEq (Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds ht) (fun _ h => eqIn h))).continuousWithinAt
  have hn (t : ℝ) (ht : t ∈ Ioo (a x) (b x)) : f t ≠ 0 := by
    rw [eqIn ht]
    have he := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (hcoords · ·)
    exact RegularOmittedClock.omitted_body_ne_zero_on_ordinary_graph S rows c.index j q
      G (deriv G t) t ((hg t ht).differentiableAt.hasDerivAt)
      (Filter.Eventually.mono he fun _ h => h.2)
      (Filter.Eventually.mono he fun _ h i => congrFun h.1 i) (hpivot t ht)
  have hb (t : ℝ) (ht : t ∈ Ioo (a x) (b x)) : |f t| ≤ 1+M := by
    apply abs_bodyClock_le c (show (x,t) ∈ arcDomain a b from ht) hM (hwindow t ht)
    intro l
    change |deriv G t l| ≤ 1
    rw [← ((hasDerivAt_pi.mp ((hg t ht).differentiableAt.hasDerivAt)) l).deriv]
    exact hslopes t ht l
  obtain ⟨hT,h0,hder,hor,hpieces⟩ := signed_primitive f hc hn hb
  refine ⟨hT,h0,hder,hor,?_⟩
  intro side n
  obtain ⟨hl,hu,hr⟩ := halfArc_endpoints_order side n x hab
  exact (hpieces _ _ hl hu hr).symm

open RegularOrdinarySheets

/-- Specialization to the zero-extended sheet of the joint finite cover. Only arc
membership and the actual chart conditions are supplied by the caller. -/
theorem actual_sheet_clock_primitive {ρ : Type} [Fintype ρ] {k : ℕ}
    (S : (ρ → ℝ) → AugmentedState k) (rows : Fin 5 → AugmentedCoordinateIndex k)
    (q : Fin 5 → ℝ) (c : RegularClockComponent) (j : Fin 6) (W : Set ((ρ ⊕ Fin 6) → ℝ))
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) (i : Fin C.count)
    (x : ρ → ℝ) (a b : (ρ → ℝ) → ℝ) (hab : a x ≤ b x) (M : ℝ) (hM : 0 ≤ M)
    (hon : ∀ s ∈ Ioo (a x) (b x), Sum.elim x (fun _ : Unit => s) ∈ C.domain i)
    (hlevel : ∀ z, Sum.elim x z ∈ W → orbitOutputMap (S x) rows z = q)
    (hpivot : ∀ z, Sum.elim x z ∈ W →
      ((augmentedOrbitMatrix k (augmentedPullback (S x) z)).submatrix rows c.index.succAbove).det ≠ 0)
    (htan : ∀ z, Sum.elim x z ∈ W →
      IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) z) j)
    (hwindow : ∀ z, Sum.elim x z ∈ W → |z 3| ≤ M) :
    let g := fun p : (ρ → ℝ) × ℝ =>
      (C.domain i).indicator (C.sectionMap i) (Sum.elim p.1 (fun _ : Unit => p.2))
    let speed := arcClock c a b g
    let f := fun t => speed (x,t)
    let T := primitive (a x) (b x) f
    Continuous T ∧ T (a x) = 0 ∧
    (∀ t ∈ Ioo (a x) (b x), HasDerivAt T (f t) t) ∧
    ((∀ t ∈ Ioo (a x) (b x), 0 < f t) ∧ StrictMonoOn T (Icc (a x) (b x)) ∨
     (∀ t ∈ Ioo (a x) (b x), f t < 0) ∧ StrictAntiOn T (Icc (a x) (b x))) ∧
    ∀ side n, halfArcTail side a b speed n x =
      |T (halfArcHi side a b n x) - T (halfArcLo side a b n x)| := by
  let p (t : ℝ) := Sum.elim x (fun _ : Unit => t)
  let raw (t : ℝ) := C.sectionMap i (p t)
  let g (z : (ρ → ℝ) × ℝ) := (C.domain i).indicator (C.sectionMap i)
    (Sum.elim z.1 (fun _ : Unit => z.2))
  have hdata (t : ℝ) (ht : t ∈ Ioo (a x) (b x)) :
      AnalyticAt ℝ (fun r => g (x,r)) t ∧ (∀ l, |deriv (fun r => g (x,r) l) t| ≤ 1) ∧
      (orbitOutputMap (S x) rows (g (x,t)) = q ∧ g (x,t) j = t) ∧
        Sum.elim x (g (x,t)) ∈ W := by
    have hactive : ∀ᶠ r in 𝓝 t, p r ∈ C.domain i :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hon
    have he : (fun r => g (x,r)) =ᶠ[𝓝 t] raw :=
      hactive.mono (fun _ h => indicator_of_mem h _)
    obtain ⟨ha,hd,hq⟩ := RegularOrdinarySheet.analytic_sheet_on_domain_interior S rows
      c.index.succAbove q j W C i x t hactive hlevel hpivot htan
    have hW := (C.cover (p t) (mem_univ _) (raw t)).mpr ⟨i,hactive.self_of_nhds,rfl⟩
    change (Sum.elim (p t) (raw t) ∘ _) ∈ W ∧ _ at hW
    have he0 : g (x,t) = raw t := he.self_of_nhds
    refine ⟨ha.congr he.symm, ?_, by rw [he0]; exact hq.self_of_nhds, ?_⟩
    · intro l
      have hcoord : (fun r => g (x,r) l) =ᶠ[𝓝 t] (fun r => raw r l) :=
        he.mono (fun _ h => congrFun h l)
      rw [hcoord.deriv_eq]
      exact hd l
    · rw [he0]
      convert hW.1 using 1
      funext l
      cases l <;> rfl
  exact actual_clock_primitive (S x) rows q c j a b g x M hM hab
    (fun t ht => (hdata t ht).1) (fun t ht => (hdata t ht).2.2.1)
    (fun t ht => hpivot _ (hdata t ht).2.2.2) (fun t ht => hwindow _ (hdata t ht).2.2.2)
    (fun t ht => (hdata t ht).2.1)

#print axioms actual_sheet_clock_primitive
#print axioms actual_clock_primitive
#print axioms signed_primitive
end PaperI.RegularIntrinsicPrimitive
