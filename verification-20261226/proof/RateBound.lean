import FrameLevels

/-! I911–915 and I922. The remainder bound for a planar derivative
uses the actual product distance. Testing both signs of each displacement
keeps the formula valid on the diagonal and for every error coefficient. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set FirstOrder MvPolynomial
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def rateBranch (y z r e p : ℝ) : Prop :=
  |y| ≤ p ∧ |z| ≤ p ∧ |r| ≤ e * p

private theorem rateBranches (y z r e : ℝ) :
    |r| ≤ e * max |y| |z| ↔
    (rateBranch y z r e y ∨ rateBranch y z r e (-y)) ∨
      (rateBranch y z r e z ∨ rateBranch y z r e (-z)) := by
  let d := max |y| |z|
  have hy : |y| ≤ d := le_max_left _ _
  have hz : |z| ≤ d := le_max_right _ _
  constructor
  · intro h
    have hb : rateBranch y z r e d := ⟨hy,hz,h⟩
    change rateBranch y z r e (max |y| |z|) at hb
    rcases max_choice |y| |z| with he | he
    · left
      rcases abs_choice y with ha | ha
      · exact Or.inl (Eq.mp (congrArg (rateBranch y z r e) (he.trans ha)) hb)
      · exact Or.inr (Eq.mp (congrArg (rateBranch y z r e) (he.trans ha)) hb)
    · right
      rcases abs_choice z with ha | ha
      · exact Or.inl (Eq.mp (congrArg (rateBranch y z r e) (he.trans ha)) hb)
      · exact Or.inr (Eq.mp (congrArg (rateBranch y z r e) (he.trans ha)) hb)
  · have hs (p : ℝ) (hp : p ≤ d) (h : rateBranch y z r e p) : |r| ≤ e * d := by
      have hd : d = p := le_antisymm (max_le h.1 h.2.1) hp
      rw [hd]
      exact h.2.2
    rintro ((h | h) | (h | h))
    · exact hs y ((le_abs_self y).trans hy) h
    · exact hs (-y) ((le_abs_self (-y)).trans (by rw [abs_neg]; exact hy)) h
    · exact hs z ((le_abs_self z).trans hz) h
    · exact hs (-z) ((le_abs_self (-z)).trans (by rw [abs_neg]; exact hz)) h

theorem rateBound_definable {α : Type} [Finite α] (y z u v s t a b e : α) :
    (univ : Set ℝ).Definable Language.ring {x : α → ℝ |
      |x s - x t - (x a * (x y - x u) + x b * (x z - x v))| ≤
        x e * dist (x y,x z) (x u,x v)} := by
  let Y : MvPolynomial α ℝ := X y - X u
  let Z : MvPolynomial α ℝ := X z - X v
  let r : MvPolynomial α ℝ := X s - X t - (X a * Y + X b * Z)
  have ha (p q : MvPolynomial α ℝ) :
      (univ : Set ℝ).Definable Language.ring {x | |eval x p| ≤ eval x q} := by
    have h := (realPolynomial_le_definable (-q) p).inter (realPolynomial_le_definable p q)
    simp only [map_neg] at h
    simp only [abs_le]
    exact h
  have hb (p : MvPolynomial α ℝ) :
      (univ : Set ℝ).Definable Language.ring
        {x | rateBranch (eval x Y) (eval x Z) (eval x r) (x e) (eval x p)} := by
    have h := (ha Y p).inter ((ha Z p).inter (ha r (X e * p)))
    simp only [map_mul,eval_X] at h
    exact h
  convert ((hb Y).union (hb (-Y))).union ((hb Z).union (hb (-Z))) using 1
  ext x
  simp only [mem_setOf_eq,mem_union,Prod.dist_eq,Real.dist_eq,r,Y,Z,
    MvPolynomial.eval_sub,map_sub,map_neg,map_add,map_mul,eval_X]
  exact rateBranches _ _ _ _

#print axioms rateBound_definable
end PaperI.FullParentCore.Planar
