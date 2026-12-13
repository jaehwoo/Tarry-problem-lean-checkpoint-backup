import SheetArc

/-! Priority on charts, sheets, repeated cuts and halves, followed by shell ownership. -/
open Set FirstOrder RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly
open RegularSheetStop RegularOrdinarySheets RegularSectionDifferential RegularCorrectionDerivative
open RegularPieceOwnership RegularOriginalReadout
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Fin 5 → ℝ} {M : ℝ} {j : Fin 6} {B : Set (Frame k)}

def base (z : Frame k) : Base k := z ∘ Sum.inl
def read (j : Fin 6) (z : Frame k) := z (Sum.inr j)

theorem base_meas : Measurable (base (k := k)) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (Sum.inl i))

namespace Chart
variable (F : Chart rows c q M j) (i : Fin F.C.count)
    (T : Table (F.C.domain i) M)

/-- The first eligible sheet certifies that the ordinary point is in its actual domain. -/
theorem owner_domain {z : Frame k} (h : z ∈ ownedSheet F.C i) :
    pack (base z) (read j z) ∈ F.C.domain i := by
  have hD := h.1.1
  convert hD using 1
  funext l
  cases l <;> rfl

theorem span {z : Frame k} (hz : z ∈ F.W) :
    read j z ∈ Icc (T.u 0 (base z)) (T.u (Fin.last (T.n+1)) (base z)) := by
  have he : Sum.elim (base z) (z ∘ Sum.inr) = z := by funext l; cases l <;> rfl
  exact sorted_cuts_span _ M _ (T.sorted _) (T.ends _).1 (T.ends _).2
    (F.window (base z) (z ∘ Sum.inr) (he.symm ▸ hz) j)

def cell (l : CutLabel T.n) : Set (Frame k) :=
  ownedCut (fun a z => T.u a (base z)) (read j) l

def refineSet : CutLabel T.n → Code → Set (Frame k)
  | .inl _, u => { _z | u = none }
  | .inr (t,d), u => { z | (F.arc i T t).takes d (base z) (read j z) u }

theorem member_half {z : Frame k} (hs : z ∈ ownedSheet F.C i)
    {t : Fin (T.n+1)} {d : Bool} (hg : z ∈ F.cell i T (.inr (t,d))) :
    (F.arc i T t).inHalf d (base z) (read j z) := by
  have h : read j z ∈ Ioo (T.u t.castSucc (base z)) (T.u t.succ (base z)) ∧
      (if d then (T.u t.castSucc (base z)+T.u t.succ (base z))/2 < read j z
       else read j z ≤ (T.u t.castSucc (base z)+T.u t.succ (base z))/2) := hg.1
  obtain ⟨ha,hb⟩ := T.endpoints_of_sample t h.1 (F.owner_domain i hs)
  change read j z ∈ Ioo (T.left t (base z)) (T.right t (base z)) ∧
    (if d then (T.left t (base z) + T.right t (base z))/2 < read j z
     else read j z ≤ (T.left t (base z) + T.right t (base z))/2)
  rwa [ha,hb]

theorem refine_unique {z : Frame k} (hs : z ∈ ownedSheet F.C i)
    {l : CutLabel T.n} (hl : z ∈ F.cell i T l) : ∃! u, z ∈ F.refineSet i T l u := by
  rcases l with p | ⟨t,d⟩
  · exact ⟨none,rfl,fun _ h => h⟩
  · exact (F.arc i T t).unique d (F.member_half i T hs hl)

theorem cell_meas (l : CutLabel T.n) : MeasurableSet (F.cell i T l) :=
  measurableSet_ownedCut _ _ (fun a => (T.meas a).comp base_meas) (measurable_pi_apply _) l

theorem refine_meas (l : CutLabel T.n) (u : Code) : MeasurableSet (F.refineSet i T l u) := by
  rcases l with p | ⟨t,d⟩
  · by_cases h : u = none <;> simp [refineSet,h]
  · exact (base_meas.prodMk (measurable_pi_apply (Sum.inr j))) ((F.arc i T t).takes_meas d u)

#print axioms member_half
#print axioms refine_unique
#print axioms refine_meas
end Chart

structure Atlas {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k) (c : RegularClockComponent)
    (q : Fin 5 → ℝ) (M : ℝ) (B : Set (Frame k)) where
  F : ∀ j, Chart rows c q M j
  sub : ∀ j, (F j).W ⊆ actualRegularPatch rows c.index.succAbove q B
  cover : ∀ z ∈ actualRegularPatch rows c.index.succAbove q B, ∃! j, z ∈ (F j).W
  T : ∀ j (i : Fin (F j).C.count), Table ((F j).C.domain i) M

namespace Atlas
open RegularArcExpressions
variable (A : Atlas rows c q M B)

abbrev Prefix := Σ j : Fin 6, Σ i : Fin (A.F j).C.count, CutLabel (A.T j i).n
abbrev Label := A.Prefix × Code

def owner (l : A.Label) : Set (Frame k) :=
  let j := l.1.1
  let i := l.1.2.1
  let m := l.1.2.2
  let F := A.F j
  let T := A.T j i
  F.W ∩ (ownedSheet F.C i ∩ (F.cell i T m ∩ F.refineSet i T m l.2))

theorem owner_meas (hQE : PublishedRealSemialgebraicity) (l : A.Label) :
    MeasurableSet (A.owner l) := by
  rcases l with ⟨⟨j,i,m⟩,u⟩
  exact (A.F j).measurable.inter ((measurableSet_ownedSheet (A.F j).C hQE i).inter
    (((A.F j).cell_meas i (A.T j i) m).inter ((A.F j).refine_meas i (A.T j i) m u)))

theorem owner_unique {z : Frame k} (hz : z ∈ actualRegularPatch rows c.index.succAbove q B) :
    ∃! l, z ∈ A.owner l := by
  obtain ⟨j,hj,uj⟩ := A.cover z hz
  obtain ⟨i,hi,ui⟩ := existsUnique_ownedSheet (A.F j).C z hj
  let T := A.T j i
  obtain ⟨m,hm,um⟩ := existsUnique_ownedCut (fun a v => T.u a (base v)) (read j)
    z (T.sorted _) ((A.F j).span i T hj)
  obtain ⟨u,hu,uu⟩ := (A.F j).refine_unique i T hi (l := m) hm
  refine ⟨(⟨j,i,m⟩,u),⟨hj,hi,hm,hu⟩,?_⟩
  rintro ⟨⟨j',i',m'⟩,u'⟩ ⟨hj',hi',hm',hu'⟩
  obtain rfl := uj j' hj'
  obtain rfl := ui i' hi'
  obtain rfl := um m' hm'
  rw [uu u' hu']

theorem pullback {X : Type*} [MeasurableSpace X] (hQE : PublishedRealSemialgebraicity)
    {D : Set X} (R : D → Frame k)
    (hpre : ∀ E, MeasurableSet E → MeasurableSet {x | ∃ h : x ∈ D, R ⟨x,h⟩ ∈ E})
    (hin : ∀ x, R x ∈ actualRegularPatch rows c.index.succAbove q B) :
    let U := fun l : A.Label => {x | ∃ h : x ∈ D, R ⟨x,h⟩ ∈ A.owner l}
    (∀ l, MeasurableSet (U l)) ∧ (∀ x, x ∈ D ↔ ∃! l, x ∈ U l) := by
  intro U
  refine ⟨fun l => hpre _ (A.owner_meas hQE l),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨l,hl,hu⟩ := A.owner_unique (hin ⟨x,hx⟩)
    exact ⟨l,⟨hx,hl⟩,fun l' h' => hu l' h'.choose_spec⟩
  · rintro ⟨_,⟨h,_⟩,_⟩
    exact h

#print axioms owner_meas
#print axioms owner_unique
#print axioms pullback
end Atlas
end PaperI.ShellAssembly
