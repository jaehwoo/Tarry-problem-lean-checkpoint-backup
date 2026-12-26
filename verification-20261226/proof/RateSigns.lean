import BoxLogic
import RateBound
import RateCriterion
import TagField

/-! I911–915. A uniform sign description for v = Zd in the original
planar coordinates. The total graph uses the Fréchet derivative
convention even outside the open sheet. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set MvPolynomial FirstOrder BoundedCharacteristic ThinSource CommonNullAssignment ModerateCorridor
open PaperII.QuarticConnection (nullRate)
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
variable {k n : ℕ} (S : Palette k n) (c : Fin S.u → Option (Fin S.v))

def direction (F : CoefficientSpace k) (p : Plane) : ℝ := tagFrame (S.data F) c p 3

namespace Formula
variable {α : Type} [Finite α] (f : MonomialIndex k → α)

theorem value (y z : α) {Q : (α → ℝ) → ℝ → Prop}
    (h : Formula fun x : α ⊕ Unit → ℝ => Q (x ∘ Sum.inl) (x (.inr ()))) :
    Formula fun x => Q x (direction S c (x ∘ f) (x y,x z)) := by
  have he : Formula fun x : α ⊕ Unit → ℝ =>
      x (.inr ()) = direction S c ((x ∘ Sum.inl) ∘ f) (x (.inl y),x (.inl z)) :=
    tagFrame_definable S c 3 (Sum.inl ∘ f) (.inl y) (.inl z) (.inr ())
  have hx := Formula.scalar
    (f:=fun x t => t = direction S c (x ∘ f) (x y,x z) ∧ Q x t) (he.conj h)
  exact hx.iff_of fun _ => ⟨fun ⟨_,ht,hq⟩ => ht ▸ hq,fun hq => ⟨_,rfl,hq⟩⟩

theorem errorBound (y z u v a b e : α) :
    Formula fun x =>
      |direction S c (x ∘ f) (x y,x z) - direction S c (x ∘ f) (x u,x v) -
        (x a * (x y-x u) + x b * (x z-x v))| ≤ x e * dist (x y,x z) (x u,x v) := by
  let j : α → (α ⊕ Unit) ⊕ Unit := fun i => .inl (.inl i)
  have inner : Formula fun x : α ⊕ Unit → ℝ =>
      |x (.inr ()) - direction S c (x ∘ Sum.inl ∘ f) (x (.inl u),x (.inl v)) -
       (x (.inl a) * (x (.inl y)-x (.inl u)) + x (.inl b) * (x (.inl z)-x (.inl v)))| ≤
         x (.inl e) * dist (x (.inl y),x (.inl z)) (x (.inl u),x (.inl v)) := by
    apply value S c (Sum.inl ∘ f) (.inl u) (.inl v)
      (Q:=fun x t => |x (.inr ()) - t -
       (x (.inl a) * (x (.inl y)-x (.inl u)) + x (.inl b) * (x (.inl z)-x (.inl v)))| ≤
        x (.inl e) * dist (x (.inl y),x (.inl z)) (x (.inl u),x (.inl v)))
    exact rateBound_definable (j y) (j z) (j u) (j v) (.inl (.inr ())) (.inr ()) (j a) (j b) (j e)
  exact value S c f y z (Q:=fun x s => |s - direction S c (x ∘ f) (x u,x v) -
    (x a * (x y-x u) + x b * (x z-x v))| ≤ x e * dist (x y,x z) (x u,x v)) inner

theorem linear (u v a b : α) :
    Formula fun x => LinearTest (direction S c (x ∘ f)) (x u,x v) (x a) (x b) := by
  unfold LinearTest
  apply Formula.every
  apply (pos (α:=α ⊕ Unit) (.inr ())).imp
  apply Formula.scalar
  apply (pos (α:=(α ⊕ Unit) ⊕ Unit) (.inr ())).conj
  apply Formula.every
  apply Formula.every
  let j : α → (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit := fun i => .inl (.inl (.inl (.inl i)))
  exact (planeNear (.inl (.inr ())) (.inr ()) (j u) (j v) (.inl (.inl (.inr ())))).imp
    (errorBound S c (j ∘ f) (.inl (.inr ())) (.inr ()) (j u) (j v) (j a) (j b)
      (.inl (.inl (.inl (.inr ())))))

omit [Finite α] in
theorem affine (a t b r : α) : Formula fun x => x r = x a * x t + x b := by
  unfold Formula
  let v : MvPolynomial α ℝ := X a * X t + X b
  have h := realPolynomial_eq_definable (X r) v
  simp only [v,eval_X,map_add,map_mul] at h
  exact h

theorem rate (u v r : α) :
    Formula fun x => x r = nullRate (direction S c (x ∘ f)) (x u,x v) := by
  let j : α → (α ⊕ Unit) ⊕ Unit := fun i => .inl (.inl i)
  have hk := linear S c (j ∘ f) (j u) (j v) (.inl (.inr ())) (.inr ())
  have h0 : Formula fun x : α → ℝ => x r = 0 := by
    unfold Formula
    simpa only [eval_X] using realPolynomial_zero_definable (X r)
  have h₁ : Formula fun x => ∃ a b : ℝ, LinearTest (direction S c (x ∘ f)) (x u,x v) a b := by
    apply Formula.scalar
    apply Formula.scalar
    exact hk
  have h₂ : Formula fun x => ∃ a b : ℝ, LinearTest (direction S c (x ∘ f)) (x u,x v) a b ∧
      x r = a * direction S c (x ∘ f) (x u,x v) + b := by
    apply Formula.scalar
    apply Formula.scalar
    apply hk.conj
    apply value S c (j ∘ f) (j u) (j v)
      (Q:=fun x t => x (j r) = x (.inl (.inr ())) * t + x (.inr ()))
    exact affine (α:=((α ⊕ Unit) ⊕ Unit) ⊕ Unit) (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inr ())) (.inl (j r))
  unfold Formula
  simp only [rate_criterion]
  exact Set.Definable.union h₂ (h₁.neg.conj h0)

#print axioms rate
end Formula

variable (σ : Type) [Finite σ]
def rateGraph : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ) :=
  {x | x (.inr 2) = nullRate (tagField S c 3 (x ∘ Sum.inl)) (x (.inr 0),x (.inr 1))}

theorem rateGraph_definable : NullDefinable (rateGraph S c σ) :=
  Formula.rate (α:=NullScalarParameters k σ ⊕ Fin 3) S c (Sum.inl ∘ Sum.inl)
    (.inr 0) (.inr 1) (.inr 2)

theorem joint_rate (E : SideGraph (NullScalarParameters k σ)) (hE : NullDefinable E)
    (hQE : PublishedRealSemialgebraicity) :
    HasPolynomialSignDescription (ShortProjectionCaps.jointFieldGraph (capOrderedCell E)
      (tagField S c 3) (fun p => nullRate (tagField S c 3 p))) := by
  let α := NullScalarParameters k σ ⊕ Fin 4
  let j : NullScalarParameters k σ ⊕ Fin 2 → α := Sum.elim Sum.inl (fun i => Sum.inr i.castSucc.castSucc)
  have h := (capOrderedCell_definable hE).preimage_comp j
  have hs := tagFrame_definable S c 3 (α:=α) (Sum.inl ∘ Sum.inl) (.inr 0) (.inr 1) (.inr 2)
  have hr := Formula.rate (α:=α) S c (Sum.inl ∘ Sum.inl) (.inr 0) (.inr 1) (.inr 3)
  apply hQE.finite_sign_description
  convert h.inter (hs.inter hr) using 1
  ext x
  have hp : x ∘ j = Sum.elim (x ∘ Sum.inl)
      (ShortProjectionCaps.planarCoordinates (x (.inr 0),x (.inr 1))) := by
    funext i
    rcases i with i|i
    · rfl
    · fin_cases i <;> rfl
  rw [mem_inter_iff,mem_preimage,hp]
  exact Iff.rfl

#print axioms joint_rate
end PaperI.FullParentCore.Planar
