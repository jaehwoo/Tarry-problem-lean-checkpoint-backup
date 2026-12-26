import BoxSigns
import InnerSeeds
import TagFrame
import ThinNullFiber

/-! I909 and I922–927. One parameter space for all radii, defects and
physical windows. A center is retained with its own quadratic shear.
The core and the open set use the same exact whole-box predicate. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set FirstOrder BoundedCharacteristic ThinSource CommonNullAssignment ModerateCorridor
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev Aux := SeedParam ⊕ Unit
abbrev Params (k : ℕ) := NullScalarParameters k Aux → ℝ
abbrev RecordVars (k : ℕ) := NullScalarParameters k Aux ⊕ (Fin 6 ⊕ Unit)
variable {k n : ℕ} (S : Palette k n) (c : Fin S.u → Option (Fin S.v))

def seedAt (p : Params k) : SeedParam → ℝ := fun i => p (.inr (.inl i))
def radiusAt (p : Params k) : ℝ := p (.inr (.inr ()))
def admissible (n : ℕ) (p : Params k) (g : Frame) (γ : ℝ) : Prop :=
  InnerSeed n (seedAt p) (p ∘ Sum.inl) g γ
abbrev Entries (n : ℕ) (p : Params k) := {w : Frame × ℝ // admissible n p w.1 w.2}

def marked (p : Params k) (g : Frame) (γ : ℝ) : Prop :=
  admissible n p g γ ∧ BoxTest (S.data (p ∘ Sum.inl)) c g γ (radiusAt p)

def records : Set (RecordVars k → ℝ) :=
  {x | marked S c (x ∘ Sum.inl) (fun i => x (.inr (.inl i))) (x (.inr (.inr ())))}

def centers (p : Params k) : Set Plane :=
  {q | ∃ g : Frame, ∃ γ : ℝ, marked S c p g γ ∧ g 4 = q.1 ∧ g 5 = q.2}

def envelope (p : Params k) : Set Plane :=
  {q | ∃ g : Frame, ∃ γ : ℝ, marked S c p g γ ∧ q ∈ carrier g γ (radiusAt p)}

def side {α : Type} (U : (α → ℝ) → Set Plane) : SideGraph α :=
  {x | (x (.inr ()),x (.inl (.inr ()))) ∈ U (fun i => x (.inl (.inl i)))}

theorem side_read {α : Type} (U : (α → ℝ) → Set Plane) (p : α → ℝ) :
    CorridorBands.planeFiber (side U) p = U p := by
  ext q
  exact Iff.rfl

theorem marked_formula {α : Type} [Finite α] (p : NullScalarParameters k Aux → α)
    (g : Fin 6 → α) (γ : α) :
    Formula fun x => marked S c (x ∘ p) (x ∘ g) (x γ) := by
  let f : SeedCoords k → α := Sum.elim
    (Sum.elim (p ∘ Sum.inl) (fun i => p (.inr (.inl i)))) (Sum.elim g (fun _ => γ))
  have hs : Formula fun x => admissible n (x ∘ p) (x ∘ g) (x γ) :=
    (innerSeed_definable k n).preimage_comp f
  exact hs.conj (Formula.test S c (p ∘ Sum.inl) g γ (p (.inr (.inr ()))))

theorem records_definable : NullDefinable (records S c) :=
  marked_formula (α:=RecordVars k) S c Sum.inl (fun i => .inr (.inl i)) (.inr (.inr ()))

theorem centers_definable : NullDefinable (side (centers S c)) := by
  change Formula fun x : ((NullScalarParameters k Aux ⊕ Unit) ⊕ Unit) → ℝ =>
    ∃ g : Frame, ∃ γ : ℝ, marked S c (fun i => x (.inl (.inl i))) g γ ∧
      g 4 = x (.inr ()) ∧ g 5 = x (.inl (.inr ()))
  apply Formula.ex
  apply Formula.scalar
  exact (marked_formula (α:=(((NullScalarParameters k Aux ⊕ Unit) ⊕ Unit) ⊕ Fin 6) ⊕ Unit) S c (fun i => .inl (.inl (.inl (.inl i))))
    (fun i => .inl (.inr i)) (.inr ())).conj
    ((Formula.equal (α:=(((NullScalarParameters k Aux ⊕ Unit) ⊕ Unit) ⊕ Fin 6) ⊕ Unit) (.inl (.inr 4)) (.inl (.inl (.inr ())))).conj
      (Formula.equal (α:=(((NullScalarParameters k Aux ⊕ Unit) ⊕ Unit) ⊕ Fin 6) ⊕ Unit) (.inl (.inr 5)) (.inl (.inl (.inl (.inr ()))))))

theorem envelope_definable : NullDefinable (side (envelope S c)) := by
  change Formula fun x : ((NullScalarParameters k Aux ⊕ Unit) ⊕ Unit) → ℝ =>
    ∃ g : Frame, ∃ γ : ℝ, marked S c (fun i => x (.inl (.inl i))) g γ ∧
      (x (.inr ()),x (.inl (.inr ()))) ∈ carrier g γ (x (.inl (.inl (.inr (.inr ())))))
  apply Formula.ex
  apply Formula.scalar
  exact (marked_formula (α:=(((NullScalarParameters k Aux ⊕ Unit) ⊕ Unit) ⊕ Fin 6) ⊕ Unit) S c (fun i => .inl (.inl (.inl (.inl i))))
    (fun i => .inl (.inr i)) (.inr ())).conj
    (Formula.inside (α:=(((NullScalarParameters k Aux ⊕ Unit) ⊕ Unit) ⊕ Fin 6) ⊕ Unit) (fun i => .inl (.inr i)) (.inr ())
      (.inl (.inl (.inl (.inl (.inr (.inr ())))))) (.inl (.inl (.inr ())))
      (.inl (.inl (.inl (.inr ())))))

theorem joint_signs (hQE : PublishedRealSemialgebraicity) :
    HasPolynomialSignDescription (records S c) ∧
    HasPolynomialSignDescription (side (centers S c)) ∧
    HasPolynomialSignDescription (side (envelope S c)) :=
  ⟨hQE.finite_sign_description _ (records_definable S c),
   hQE.finite_sign_description _ (centers_definable S c),
   hQE.finite_sign_description _ (envelope_definable S c)⟩

#print axioms joint_signs
end PaperI.FullParentCore.Planar

namespace PaperI.FullParentCore.Planar
open Set BoundedCharacteristic ThinSource
variable {k n : ℕ} (S : Palette k n) (p : Params k) {R : ℝ}
  (Z : Entries n p → Box (S.data (p ∘ Sum.inl)) R)

theorem domain_exact (hn : 1 ≤ n) (hr : radiusAt p = R) (hR : 0 < R)
    (ha : ∀ i, (Z i).anchor = i.val.1) (hg : ∀ i, (Z i).gamma = i.val.2)
    (c : Fin S.u → Option (Fin S.v)) :
    centers S c p = core Z c ∧ envelope S c p = outer Z c ∧
    EqOn (tagFrame (S.data (p ∘ Sum.inl)) c) (glued Z c) (envelope S c p) := by
  have mark (i : Entries n p) : marked S c p i.val.1 i.val.2 ↔ (Z i).color = c := by
    rw [marked,and_iff_right i.property,hr,← ha i,← hg i]
    exact Box.recognized S c (Z i) hn hR
  have domain (i : Entries n p) : (Z i).domain = carrier i.val.1 i.val.2 (radiusAt p) := by
    unfold Box.domain
    rw [ha,hg,hr]
  have ho : envelope S c p = outer Z c := by
    ext q
    constructor
    · rintro ⟨g,γ,hm,hq⟩
      let i : Entries n p := ⟨(g,γ),hm.1⟩
      exact ⟨i,(mark i).mp hm,(domain i).symm.subset hq⟩
    · rintro ⟨i,hi,hq⟩
      exact ⟨_,_,(mark i).mpr hi,(domain i).subset hq⟩
  refine ⟨?_,ho,by rw [ho]; exact tagFrame_on_outer Z c⟩
  ext q
  constructor
  · rintro ⟨g,γ,hm,hy,hz⟩
    let i : Entries n p := ⟨(g,γ),hm.1⟩
    exact ⟨i,(mark i).mp hm,(congrArg tangentPoint (ha i)).trans (Prod.ext hy hz)⟩
  · rintro ⟨i,hi,hq⟩
    rw [ha] at hq
    exact ⟨_,_,(mark i).mpr hi,congrArg Prod.fst hq,congrArg Prod.snd hq⟩

#print axioms domain_exact
end PaperI.FullParentCore.Planar
