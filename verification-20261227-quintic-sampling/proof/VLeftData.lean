import VFrames

/-! I1454–1460, II1106–1152. The normalized model lives in the moving
frame at the corrected anchor. Restore the same left factor at every
sample before comparing the right factors at the individual samples. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.VChart

def shiftedTuple (c : Cert) (l : Gp) (p : Fin c.m → Gp) : Tuple (c.m - 1) :=
  fun i => originalUpperAffineComp l (asTuple c p i)

/-- P4 has zero x weight. Only its y,z action is relevant. -/
def Compatible (c : Cert) (p q : Fin c.m → Gp) : Prop :=
  p = q ∨ (c = .P4 ∧ ∀ i, p i 3 = q i 3 ∧ p i 4 = q i 4 ∧ p i 5 = q i 5)

def LeftWitness (d : Choice) (K f b a : ℕ) (A P H : ℝ) (Z : CoefficientSpace 5) : Prop :=
  ∃ (l : Gp) (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ h 0 = 0 ∧
    (∀ i : Fin (d.row.cert.m - 1),
      Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    (∃ p₀, Normal d.row K P A H d.V d.W p₀ ∧ Compatible d.row.cert p p₀) ∧
    ‖shiftedTuple d.row.cert l p 0‖ ≤ P^a ∧
    ∀ i : Fin (d.row.cert.m - 1),
      RightMove (P^a) (h i.succ) (shiftedTuple d.row.cert l p i.succ)

def LeftCover (K f b e a : ℕ) (A P Q H : ℝ) (U : Set (CoefficientSpace 5)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, LeftWitness (d i) K f b a A P H Z


theorem shiftedTuple_zero (c : Cert) (p : Fin c.m → Gp) :
    shiftedTuple c 0 p = asTuple c p := by
  funext i
  exact zero_comp _

#print axioms shiftedTuple_zero
end PaperII.VChart
