import RegularTables

open Set Filter RegularIntervalPreparation
open scoped Topology
noncomputable section
namespace PaperI.ShellAssembly
open RegularSheetStop RegularOrdinarySheets RegularSectionDifferential RegularCorrectionDerivative
open RegularIntrinsicPrimitive

namespace Table
variable {ρ : Type} {D : Set (ρ ⊕ Unit → ℝ)} {M : ℝ}
    (T : Table D M) (t : Fin (T.n+1))

def active : Set (ρ → ℝ) :=
  {x | T.u t.castSucc x < T.u t.succ x ∧
    pack x ((T.u t.castSucc x + T.u t.succ x)/2) ∈ D}

def left := (T.active t).indicator (T.u t.castSucc)
def right := (T.active t).indicator (T.u t.succ)

theorem active_meas (hD : MeasurableSet D) : MeasurableSet (T.active t) :=
  (measurableSet_lt (T.meas _) (T.meas _)).inter
    ((measurable_pack measurable_id (((T.meas _).add (T.meas _)).div_const 2)) hD)

theorem full_gap {x : ρ → ℝ} {s : ℝ} (hs : s ∈ Ioo (T.u t.castSucc x) (T.u t.succ x))
    (h : pack x s ∈ D) : ∀ r ∈ Ioo (T.u t.castSucc x) (T.u t.succ x), pack x r ∈ D := by
  have havoid : ∀ r ∈ Ioo (T.u t.castSucc x) (T.u t.succ x), r ∉ _root_.frontier (scalarProjectionFiber D x) := by
    intro r hr hf
    obtain ⟨v,hv⟩ := T.frontier x r
      ⟨(T.bounds x _).1.trans_lt hr.1,hr.2.trans_le (T.bounds x _).2⟩ hf
    by_cases hle : v ≤ t.castSucc
    · exact (not_le_of_gt hr.1) (hv ▸ T.sorted x hle)
    · have he : t.succ ≤ v := not_le.mp hle
      exact (not_le_of_gt hr.2) (hv ▸ T.sorted x he)
  rcases preconnected_subset_or_subset_compl_of_avoids_frontier isPreconnected_Ioo havoid with H | H
  · exact fun _ hr => H hr
  · exact False.elim (H hs h)

theorem endpoints_of_sample {x : ρ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (T.u t.castSucc x) (T.u t.succ x)) (h : pack x s ∈ D) :
    T.left t x = T.u t.castSucc x ∧ T.right t x = T.u t.succ x := by
  have hab := hs.1.trans hs.2
  have hm : x ∈ T.active t :=
    ⟨hab,T.full_gap t hs h _ ⟨by linarith,by linarith⟩⟩
  exact ⟨indicator_of_mem hm _,indicator_of_mem hm _⟩

theorem range (hM : 0 ≤ M) (x : ρ → ℝ) :
    T.left t x ≤ T.right t x ∧ T.right t x - T.left t x ≤ 2*M ∧
    ∀ s ∈ Ioo (T.left t x) (T.right t x), pack x s ∈ D := by
  by_cases hx : x ∈ T.active t
  · rw [left,right,indicator_of_mem hx,indicator_of_mem hx]
    obtain ⟨hlt,hm⟩ := hx
    exact ⟨hlt.le,by linarith [(T.bounds x t.castSucc).1,(T.bounds x t.succ).2],
      T.full_gap t ⟨by linarith,by linarith⟩ hm⟩
  · simp [left,right,indicator_of_not_mem hx,hM]

#print axioms full_gap
#print axioms endpoints_of_sample
end Table

namespace Chart
variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Fin 5 → ℝ} {M : ℝ} {j : Fin 6} (F : Chart rows c q M j)
    (i : Fin F.C.count) (T : Table (F.C.domain i) M) (t : Fin (T.n+1))

def density := arcClock c (T.left t) (T.right t) (sheetValue F.C i)

set_option maxRecDepth 10000 in
theorem sheet_speed (x : Base k) :
    ContinuousOn (fun r => F.density i T t (x,r)) (Ioo (T.left t x) (T.right t x)) ∧
    (∀ s ∈ Ioo (T.left t x) (T.right t x), F.density i T t (x,s) ≠ 0) ∧
    (∀ s ∈ Ioo (T.left t x) (T.right t x), |F.density i T t (x,s)| ≤ 1+M) := by
  let a := T.left t
  let b := T.right t
  let g := sheetValue F.C i
  let G := fun s => g (x,s)
  let S := (augmentedStateCoordinates k).symm
  let f := fun s => F.density i T t (x,s)
  let raw := fun s => originalAffineBodyCoordinates (G s) (deriv G s) c.index
  obtain ⟨hab,_,hon⟩ := T.range t F.hM x
  have hsign := (actual_sheet_clock_primitive S rows q c j F.W F.C i x a b hab M F.hM
    hon (F.level x) (F.minor x) (F.tangent x) (fun z h => F.window x z h 3)).2.2.2.1
  have germ (s : ℝ) (hs : s ∈ Ioo (a x) (b x)) :
      AnalyticAt ℝ G s ∧ (∀ l, |deriv G s l| ≤ 1) ∧ |G s 3| ≤ M := by
    let H := fun r => F.C.sectionMap i (pack x r)
    have ha : ∀ᶠ r in 𝓝 s, pack x r ∈ F.C.domain i :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hon
    have he : G =ᶠ[𝓝 s] H := ha.mono fun _ h => indicator_of_mem h _
    obtain ⟨hG,hD,_⟩ := RegularOrdinarySheet.analytic_sheet_on_domain_interior S rows
      c.index.succAbove q j F.W F.C i x s ha (F.level x) (F.minor x) (F.tangent x)
    have han : AnalyticAt ℝ G s := hG.congr he.symm
    refine ⟨han,?_,?_⟩
    · intro l
      rw [← ((hasDerivAt_pi.mp han.differentiableAt.hasDerivAt) l).deriv]
      have heq : (fun r => G r l) =ᶠ[𝓝 s] (fun r => H r l) := he.mono fun _ h => congrFun h l
      rw [heq.deriv_eq]
      exact hD l
    · have hw := (F.C.cover (pack x s) (mem_univ _) (H s)).mpr ⟨i,ha.self_of_nhds,rfl⟩
      change (Sum.elim (pack x s) (H s) ∘ _) ∈ F.W ∧ _ at hw
      rw [he.self_of_nhds]
      apply F.window x (H s) _ 3
      convert hw.1 using 1
      funext l
      cases l <;> rfl
  refine ⟨?_,?_,?_⟩
  · intro s hs
    have hG := (germ s hs).1
    have hD (l : Fin 6) : ContinuousAt (fun r => deriv G r l) s :=
      (continuous_apply l).continuousAt.comp hG.deriv.continuousAt
    have hP (l : Fin 6) : ContinuousAt (fun r => G r l) s :=
      (continuous_apply l).continuousAt.comp hG.continuousAt
    have hraw : ContinuousAt raw s := by
      have H (c' : RegularClockComponent) :
          ContinuousAt (fun r => originalAffineBodyCoordinates (G r) (deriv G r) c'.index) s := by
        cases c'
        · exact hD 0
        · exact hD 3
        · exact (hD 4).sub ((hP 3).mul (hD 5))
        · exact hD 5
      exact H c
    have eq : f =ᶠ[𝓝 s] raw := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
      (fun r h => bodyClock_on_arc c g _ (show (x,r) ∈ arcDomain a b from h))
    exact (hraw.congr_of_eventuallyEq eq).continuousWithinAt
  · intro s hs
    rcases hsign with ⟨hp,_⟩ | ⟨hn,_⟩
    · exact (hp s hs).ne'
    · exact (hn s hs).ne
  · intro s hs
    exact abs_bodyClock_le c (g := g) (v := fun p => deriv (fun r => g (p.1,r)) p.2)
      (show (x,s) ∈ arcDomain a b from hs) F.hM (germ s hs).2.2 (germ s hs).2.1

theorem density_meas : Measurable (F.density i T t) := by
  have he := T.active_meas t (F.C.domain_measurable i)
  exact (first_sheet_stop (augmentedStateCoordinates k).symm rows c.index.succAbove q j
    F.W F.C i F.level F.minor F.tangent c .left M F.hM F.window (T.left t) (T.right t)
    ((T.meas _).indicator he) ((T.meas _).indicator he) (fun x => (T.range t F.hM x).1)
    (fun x => (T.range t F.hM x).2.2)).1

/-- No regularity, lower speed or inversion hypotheses are passed into this construction. -/
def arc : Arc (Base k) M where
  a := T.left t
  b := T.right t
  v := F.density i T t
  hM := F.hM
  ha := (T.meas _).indicator (T.active_meas t (F.C.domain_measurable i))
  hb := (T.meas _).indicator (T.active_meas t (F.C.domain_measurable i))
  hv := F.density_meas i T t
  ordered := fun x => (T.range t F.hM x).1
  width := fun x => (T.range t F.hM x).2.1
  cont := fun x => (F.sheet_speed i T t x).1
  nz := fun x => (F.sheet_speed i T t x).2.1
  bound := fun x => (F.sheet_speed i T t x).2.2

#print axioms sheet_speed
#print axioms density_meas
#print axioms arc
end Chart
end PaperI.ShellAssembly
