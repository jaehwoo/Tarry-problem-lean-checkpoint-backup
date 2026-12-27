import FGain
import FMinor
import FFraction

/-! Make the output of the determinant test usable at the actual
label. Keep the common left change separate from the right errors. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram)
namespace PaperII.FChart

def Close : (c : Model) → ℝ → ℝ → (Fin c.m → Gp) → Prop
  | .M5, δ, _, h =>
      (∀ t, |h t 0 - modelStates .M5 t 0| ≤ δ) ∧
      (∀ t, |h t 5 - modelStates .M5 t 5| ≤ δ)
  | .P4, δ, B, h =>
      (∀ t, |h t 0| ≤ δ^2/B) ∧
      (∀ t, |h t 1 - modelStates .P4 t 1| ≤ δ) ∧
      (∀ t, |h t 2 - modelStates .P4 t 2| ≤ δ) ∧
      (∀ t, |h t 3| ≤ B) ∧ (∀ t, |h t 4| ≤ B) ∧
      (∀ t, |h t 5 - modelStates .P4 t 5| ≤ δ)
  | .C5, δ, _, h => ∀ t j, |h t j - modelStates .C5 t j| ≤ δ
  | .C4, δ, _, h => ∀ t j, |h t j - modelStates .C4 t j| ≤ δ

def Margin (c : Model) (k : ℕ) :=
  ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin c.m → Gp,
    Close c (P^k)⁻¹ B h → expected c / 2 ≤ |(minorMatrix c h).det|

theorem margins : ∃ k : Model → ℕ, ∀ c, Margin c (k c) := by
  suffices h : ∀ c, ∃ k, Margin c k from Classical.axiomOfChoice h
  intro c
  cases c with
  | M5 =>
    obtain ⟨k,hk⟩ := mixed_window
    exact ⟨k,fun P hP _ _ h hc => hk P hP h hc.1 hc.2⟩
  | P4 =>
    obtain ⟨k,hk⟩ := parab_window
    refine ⟨k,?_⟩
    rintro P hP B hB h ⟨ha,hb,hc,hd,he,hf⟩
    exact hk P hP B hB h ha hb hc hd he hf
  | C5 =>
    obtain ⟨k,hk⟩ := center_window .C5
    exact ⟨k,fun P hP _ _ h hc => hk P hP h hc⟩
  | C4 =>
    obtain ⟨k,hk⟩ := center_window .C4
    exact ⟨k,fun P hP _ _ h hc => hk P hP h hc⟩

#print axioms margins
end PaperII.FChart
