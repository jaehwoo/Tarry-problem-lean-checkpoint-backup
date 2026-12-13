import Assembly

open Set RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly
open RegularSheetStop RegularArcExpressions

/-- Even for a nonmonotone sequence the first unit hit, if it occurs, is unique. -/
theorem first_eq {f g : ℕ → ℝ} {n m : ℕ} (he : ∀ l, f l = g l)
    (hn : f n ≤ 1) (hn' : ∀ i < n, 1 < f i)
    (hm : g m ≤ 1) (hm' : ∀ i < m, 1 < g i) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim ((not_lt_of_ge hn) ((he n).symm ▸ hm' n h))
  · exact h
  · exact False.elim ((not_lt_of_ge hm) ((he m) ▸ hn' m h))

theorem same_fiber {X : Type} (c : RegularClockComponent) (g : X × ℝ → Fin 6 → ℝ)
    {a b l u : X → ℝ} {x : X} (ha : a x = l x) (hb : b x = u x) :
    (∀ s, arcClock c a b g (x,s) = arcClock c l u g (x,s)) ∧
    ∀ d n, halfArcTail d a b (arcClock c a b g) n x =
      halfArcTail d l u (arcClock c l u g) n x := by
  have he (s : ℝ) : arcClock c a b g (x,s) = arcClock c l u g (x,s) := by
    classical
    simp only [arcClock,bodyClock,indicator,arcDomain,mem_setOf_eq,ha,hb]
  refine ⟨he,?_⟩
  intro d n
  cases d <;> simp only [halfArcTail,clockTail,halfArcLo,halfArcHi,ha,hb,he]

namespace Chart
variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Fin 5 → ℝ} {M : ℝ} {j : Fin 6} (F : Chart rows c q M j)
    (i : Fin F.C.count) (T : Table (F.C.domain i) M)
    {J : Type} (R : J → RosterExpr k)

def Agrees : Prop :=
  let Pri := fun l : J × Option Bool => rosterPredicate F.C i c.index (R l.1) l.2
  ∀ (t : Fin (T.n+1)) (mask : J × Option Bool → Bool) (d : Bool),
    let a := T.u t.castSucc
    let b := T.u t.succ
    let E := branchSet (F.C.domain i) Pri mask a b
    let l := E.indicator a
    let u := E.indicator b
    let v := arcClock c l u (sheetValue F.C i)
    let H := F.arc i T t
    MeasurableSet E ∧ ∃ N : Base k → ℕ, Measurable N ∧
      (∀ y, N y ≤ cap M ∧ halfArcTail (side d) l u v (N y) y ≤ 1 ∧
        ∀ n < N y, 1 < halfArcTail (side d) l u v n y) ∧
      ∀ x ∈ E, H.a x = l x ∧ H.b x = u x ∧ (∀ s, H.v (x,s) = v (x,s)) ∧
        (∀ n, halfArcTail (side d) H.a H.b H.v n x = halfArcTail (side d) l u v n x) ∧
        H.stop d x = N x ∧
        ∀ s ∈ Ioo (H.a x) (H.b x), ∀ r, RegularSheetStop.pack x s ∈ Pri r ↔ mask r = true

theorem mask_agreement (hr : F.matchesRoster i R T) : F.Agrees i T R := by
  obtain ⟨_,_,_,_,_,_,_,hbranch⟩ := hr
  intro t mask d a b E l u v H
  obtain ⟨hE,hactive,hstop⟩ := hbranch t mask
  obtain ⟨_,_,N,hN,_,hfirst⟩ := hstop (side d)
  refine ⟨hE,N,hN,hfirst,?_⟩
  intro x hx
  have hm : x ∈ T.active t := ⟨hx.1,hx.2.1⟩
  have ha : H.a x = l x :=
    (indicator_of_mem hm a).trans (indicator_of_mem hx a).symm
  have hb : H.b x = u x :=
    (indicator_of_mem hm b).trans (indicator_of_mem hx b).symm
  obtain ⟨he,he'⟩ := same_fiber c (sheetValue F.C i) ha hb
  refine ⟨ha,hb,he,he' (side d),?_,?_⟩
  · have hs := ((H.stop_spec d).2 x).2
    exact first_eq (f := fun n => halfArcTail (side d) H.a H.b H.v n x)
      (g := fun n => halfArcTail (side d) l u v n x) (he' (side d))
      hs.1 hs.2 (hfirst x).2.1 (hfirst x).2.2
  · intro s hs
    rw [ha,hb,show l x = a x from indicator_of_mem hx a,
      show u x = b x from indicator_of_mem hx b] at hs
    exact (((hactive x).mp hx).2 s hs).2

#print axioms mask_agreement
end Chart

open RegularCorrectionActualSlice
variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Slice 5} {M : ℝ} {B : Set (Frame k)}

/-- Masks in the original proof are allowed to depend on the parameter.
They do not introduce an extra multiplicity factor. -/
theorem Atlas.agreement (A : Atlas rows c (fun h => q h) M B)
    {listSize : Fin 6 → ℕ → ℕ} {R : ∀ j i, Fin (listSize j i) → RosterExpr k}
    (H : A.Complete listSize R) :
    ∀ j i, (A.F j).Agrees i (A.T j i) (R j i.val) :=
  fun j i => (A.F j).mask_agreement i (A.T j i) (R j i.val) (H.1 j i)

#print axioms Atlas.agreement
end PaperI.ShellAssembly
