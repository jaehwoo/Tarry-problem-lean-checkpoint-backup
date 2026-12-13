import Multiplicity

open Set FirstOrder RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly
open RegularSheetStop RegularOrdinarySheets RegularSectionDifferential RegularCorrectionDerivative
open RegularPieceOwnership RegularOriginalReadout RegularCorrectionActualSlice RegularArcExpressions
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace Arc
variable {X : Type} [MeasurableSpace X] {M : ℝ} (A : Arc X M)

theorem peeled_open {d : Bool} {n : ℕ} {x : X} (h : n < A.stop d x) :
    A.a x < A.b x := by
  rcases (A.ordered x).eq_or_lt with he | he
  · have hl := ((A.stop_spec d).2 x).2.2 n h
    have hu := halfArcTail_le (side d) A.hv (1+M) n x (A.ordered x) (A.bound x)
    have h0 : halfArcWidth (A.a x) (A.b x) n = 0 := by simp [he,halfArcWidth]
    rw [h0,zero_mul] at hu
    exact False.elim ((not_le_of_gt hl) (hu.trans zero_le_one))
  · exact he

/-- A measurable pair of ordinary endpoints on precisely the active shell and slot.
The order is the orientation from the excluded endpoint. -/
def Realized : Prop :=
  ∀ d n s k, MeasurableSet (A.allowed d n s k) ∧
    ∃ p q : A.allowed d n s k → ℝ, Measurable p ∧ Measurable q ∧
    ∀ x : A.allowed d n s k,
      let L := A.len d n x.val
      Icc (A.lo d n x.val) (A.hi d n x.val) ⊆ Ioo (A.a x.val) (A.b x.val) ∧
      A.solves d n x.val s (p x) ∧ A.solves d n x.val (finish L s k) (q x) ∧
      (if d then q x < p x else p x < q x) ∧
      (match k with
        | none => 0 < A.mass x.val (min (p x) (q x)) (max (p x) (q x)) ∧
                    A.mass x.val (min (p x) (q x)) (max (p x) (q x)) < 1
        | some e => A.mass x.val (min (p x) (q x)) (max (p x) (q x)) = (2:ℝ)^e) ∧
      ∀ r ∈ Icc (A.lo d n x.val) (A.hi d n x.val),
        (inside L (A.coord d n x.val r) k ↔
          if d then r ∈ Ico (q x) (p x) else r ∈ Ioc (p x) (q x))

theorem realize : A.Realized := by
  intro d n s k
  obtain ⟨p,q,hp,hq,H⟩ := A.cut_interval d n s k
  refine ⟨A.allowed_meas d n s k,p,q,hp,hq,?_⟩
  intro x L
  obtain ⟨h1,h2,ho,hm,hiff⟩ := H x
  refine ⟨A.interior d n (A.peeled_open x.property.1),h1,h2,ho,?_,hiff⟩
  have hh := slot_bounds (A.len_bound d n x.val).1 x.property.2
  cases k <;> simp only [hm]
  · exact ⟨sub_pos.mpr hh.1,hh.2.2⟩
  · exact hh.2.2

#print axioms realize
end Arc

variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Slice 5} {M : ℝ} {B : Set (Frame k)}

/-- The I1424 input is a real slice solution on the original eligible branch.
The readout, the absolute five-output equation and ownership are conclusions. -/
structure Branch (X : Type) [TopologicalSpace X] [MeasurableSpace X]
    {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k) (c : RegularClockComponent)
    (q : Slice 5) (B : Set (Frame k)) (D : Set X) (U : Set (Slice 5)) where
  S : X → AugmentedState k
  g : X → Fin 6 → ℝ
  u : D → U
  hw : Continuous (fun x => augmentedStateCoordinates k (S x))
  hg : Continuous g
  graph : ∀ E : Set (X × U), MeasurableSet E →
    MeasurableSet {x | ∃ h : x ∈ D, (x,u ⟨x,h⟩) ∈ E}
  hit : ∀ x : D, euclideanOutputMap (augmentedPullback (S x.val) (g x.val)) rows c.index.succAbove (u x).val = q
  retain : ∀ x : D, Sum.elim (augmentedStateCoordinates k (S x.val)) (originalUpperAffineComp (g x.val)
    (correctionFrame c.index.succAbove (u x).val)) ∈ B
  pivot : ∀ x : D, ((augmentedOrbitMatrix k (augmentedPullback (augmentedPullback
    (S x.val) (g x.val)) (correctionFrame c.index.succAbove (u x).val))).submatrix
      rows c.index.succAbove).det ≠ 0

def Branch.corrected {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {D : Set X} {U : Set (Slice 5)} (R : Branch X rows c q B D U) (x : D) : Frame k :=
  Sum.elim (augmentedStateCoordinates k (R.S x.val))
    (originalUpperAffineComp (R.g x.val) (correctionFrame c.index.succAbove (R.u x).val))

namespace Atlas
variable (A : Atlas rows c (fun i => q i) M B)

def OriginalAssignment : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {D : Set X} {U : Set (Slice 5)} (R : Branch X rows c q B D U),
    let P := fun l : A.Label => {x | ∃ h : x ∈ D, R.corrected ⟨x,h⟩ ∈ A.owner l}
    (∀ l, MeasurableSet (P l)) ∧ (∀ x, x ∈ D ↔ ∃! l, x ∈ P l) ∧
    (∀ l, (P l).Nonempty → l ∈ A.support)

theorem original (hQE : PublishedRealSemialgebraicity) : A.OriginalAssignment := by
  intro X _ _ _ _ D U R P
  let full := fun p : X × U => Sum.elim (augmentedStateCoordinates k (R.S p.1))
    (originalUpperAffineComp (R.g p.1) (correctionFrame c.index.succAbove p.2.val))
  have hp (E : Set (Frame k)) (hE : MeasurableSet E) :
      MeasurableSet {x | ∃ h : x ∈ D, R.corrected ⟨x,h⟩ ∈ E} :=
    R.graph (full ⁻¹' E)
      ((continuous_slice_readout _ _ R.hw R.hg c.index.succAbove).measurable hE)
  have hin (x : D) : R.corrected x ∈ actualRegularPatch rows c.index.succAbove (fun i => q i) B :=
    correction_mem_actual_patch (R.S x.val) (R.g x.val) rows c.index.succAbove
      (R.u x).val q B (R.hit x) (R.retain x) (R.pivot x)
  obtain ⟨hm,hu⟩ := A.pullback hQE R.corrected hp hin
  refine ⟨hm,hu,?_⟩
  rintro l ⟨x,hx,h⟩
  exact ⟨R.corrected ⟨x,hx⟩,h⟩

/-- One assertion keeps construction, cuts, ownership and counts on the same witnesses. -/
def Complete (listSize : Fin 6 → ℕ → ℕ)
    (R : ∀ j i, Fin (listSize j i) → RosterExpr k) : Prop :=
  (∀ j i, (A.F j).matchesRoster i (R j i.val) (A.T j i)) ∧
  (∀ j i t, ((A.F j).arc i (A.T j i) t).Realized) ∧
  (∀ l, MeasurableSet (A.owner l)) ∧
  (∀ z ∈ actualRegularPatch rows c.index.succAbove (fun i => q i) B, ∃! l, z ∈ A.owner l) ∧
  A.CountStatement ∧ A.OriginalAssignment

#print axioms original
end Atlas

set_option maxRecDepth 12000 in
/-- I1434 and the assignment and binary-subdivision cost at I1442.
A fixed definable window and a fixed five-output target precede all labels.
The finite expression list can vary with the largest coordinate and the sheet. -/
theorem actual_roster_subdivision
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hQE : PublishedRealSemialgebraicity) {k : ℕ}
    (rows : Fin 5 → AugmentedCoordinateIndex k) (c : RegularClockComponent)
    (q : Slice 5) (M : ℝ) (hM : 0 ≤ M) (B : Set (Frame k))
    (hB : (univ : Set ℝ).Definable Language.ring B)
    (hw : ∀ x g, Sum.elim x g ∈ B → ∀ l, |g l| ≤ M)
    (listSize : Fin 6 → ℕ → ℕ) (R : ∀ j i, Fin (listSize j i) → RosterExpr k) :
    ∃ A : Atlas rows c (fun i => q i) M B, A.Complete listSize R := by
  obtain ⟨F,hs,hu⟩ := charts hCAD hCell hQE rows c (fun i => q i) M hM B hB hw
  have hT := fun j (i : Fin (F j).C.count) => (F j).roster_table i hCAD hCell hQE (R j i.val)
  let A : Atlas rows c (fun i => q i) M B :=
    ⟨F,hs,hu,fun j i => (hT j i).choose⟩
  exact ⟨A,fun j i => (hT j i).choose_spec,fun j i t => ((A.F j).arc i (A.T j i) t).realize,
    A.owner_meas hQE,fun _ hz => A.owner_unique hz,A.total,A.original hQE⟩

#print axioms actual_roster_subdivision
end PaperI.ShellAssembly
