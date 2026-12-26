import FrameLevels

/-! I922. Coordinate substitutions, quantification, and metric tests.
All thresholds and shear coefficients are variables in the formulas. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set FirstOrder MvPolynomial BoundedCharacteristic
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def Formula {α : Type} (p : (α → ℝ) → Prop) : Prop :=
  (univ : Set ℝ).Definable Language.ring {x | p x}

namespace Formula
variable {α β : Type} {p q : (α → ℝ) → Prop}

theorem conj (h : Formula p) (g : Formula q) : Formula fun x => p x ∧ q x :=
  Set.Definable.inter h g

theorem neg (h : Formula p) : Formula fun x => ¬p x :=
  Set.Definable.compl h

theorem imp (h : Formula p) (g : Formula q) : Formula fun x => p x → q x := by
  simp only [imp_iff_not_or]
  exact Set.Definable.union h.neg g

theorem iff_of (h : Formula p) (he : ∀ x, p x ↔ q x) : Formula q :=
  (show p = q from funext fun x => propext (he x)) ▸ h

theorem sub (h : Formula p) (f : α → β) : Formula fun x => p (x ∘ f) :=
  Set.Definable.preimage_comp f h

theorem each {ι : Type} [Fintype ι] {f : (α → ℝ) → ι → Prop}
    (h : ∀ i, Formula fun x => f x i) : Formula fun x => ∀ i, f x i :=
  realDefinable_finite_all (s:=fun i => {x | f x i}) h

variable [Finite α] [Finite β]
theorem all {f : (α → ℝ) → (β → ℝ) → Prop}
    (h : Formula fun x : α ⊕ β → ℝ => f (x ∘ Sum.inl) (x ∘ Sum.inr)) :
    Formula fun x => ∀ y, f x y :=
  realDefinable_forall (s:={x | f (x ∘ Sum.inl) (x ∘ Sum.inr)}) h

theorem ex {f : (α → ℝ) → (β → ℝ) → Prop}
    (h : Formula fun x : α ⊕ β → ℝ => f (x ∘ Sum.inl) (x ∘ Sum.inr)) :
    Formula fun x => ∃ y, f x y :=
  realDefinable_exists (s:={x | f (x ∘ Sum.inl) (x ∘ Sum.inr)}) h

theorem scalar {f : (α → ℝ) → ℝ → Prop}
    (h : Formula fun x : α ⊕ Unit → ℝ => f (x ∘ Sum.inl) (x (.inr ()))) :
    Formula fun x => ∃ y, f x y := by
  have g := ex (f:=fun x (w : Unit → ℝ) => f x (w ())) h
  exact g.iff_of fun _ => ⟨fun ⟨y,hy⟩ => ⟨y (),hy⟩,fun ⟨y,hy⟩ => ⟨fun _ => y,hy⟩⟩

theorem every {f : (α → ℝ) → ℝ → Prop}
    (h : Formula fun x : α ⊕ Unit → ℝ => f (x ∘ Sum.inl) (x (.inr ()))) :
    Formula fun x => ∀ y, f x y := by
  have g := all (f:=fun x (w : Unit → ℝ) => f x (w ())) h
  exact g.iff_of fun _ => ⟨fun hh y => hh (fun _ => y),fun hh y => hh (y ())⟩

theorem pos (r : α) : Formula fun x => 0 < x r := by
  unfold Formula
  simpa only [map_zero,eval_X] using realPolynomial_lt_definable (0 : MvPolynomial α ℝ) (X r)

omit [Finite α] in
theorem equal (i j : α) : Formula fun x => x i = x j := by
  unfold Formula
  simpa only [eval_X] using realPolynomial_eq_definable (X i) (X j)

theorem absLt (p : MvPolynomial α ℝ) (r : α) : Formula fun x => |eval x p| < x r := by
  unfold Formula
  simp only [abs_lt]
  have h := (realPolynomial_lt_definable (-X r) p).inter (realPolynomial_lt_definable p (X r))
  simp only [map_neg,eval_X] at h
  exact h

theorem near (i j r : α) : Formula fun x => dist (x i) (x j) < x r := by
  let t : MvPolynomial α ℝ := X i - X j
  apply (absLt t r).iff_of
  intro x
  have he : eval x t = x i - x j := by
    simp only [t,map_sub,MvPolynomial.eval_sub,eval_X]
  rw [Real.dist_eq,he]

theorem planeNear (i j k l r : α) :
    Formula fun x => dist (x i,x j) (x k,x l) < x r := by
  simp only [Prod.dist_eq,max_lt_iff]
  exact (near i k r).conj (near j l r)

theorem frameNear (g h : Fin 6 → α) (r : α) :
    Formula fun x => dist (x ∘ g) (x ∘ h) < x r := by
  have h1 := each (f:=fun x i => dist (x (g i)) (x (h i)) < x r)
    (fun i => near (g i) (h i) r)
  exact ((pos r).conj h1).iff_of fun x =>
    ⟨fun t => (dist_pi_lt_iff t.1).mpr t.2,
     fun t => ⟨dist_nonneg.trans_lt t,(dist_pi_lt_iff (dist_nonneg.trans_lt t)).mp t⟩⟩

theorem inside (a : Fin 6 → α) (γ R y z : α) :
    Formula fun x => (x y,x z) ∈ carrier (x ∘ a) (x γ) (x R) := by
  let t : MvPolynomial α ℝ := X z - X (a 5)
  let s : MvPolynomial α ℝ := X y - X (a 4) - X (a 3)*t - X γ*t^2*C (2:ℝ)⁻¹
  simp only [carrier_iff,Function.comp_apply,div_eq_mul_inv]
  simpa only [s,t,MvPolynomial.eval_sub,map_sub,map_mul,map_pow,eval_X,eval_C] using (absLt s R).conj (absLt t R)

#print axioms inside
end Formula
end PaperI.FullParentCore.Planar
