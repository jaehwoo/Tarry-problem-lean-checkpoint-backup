import TerminalFlow
import PaperILean.OriginalUpperBodyFlow
namespace PaperI.TerminalFlowReview
open TerminalFlow
noncomputable section

def fromCoordinates (g : Fin 6 → ℝ) : Six :=
  ⟨g 0, g 1, g 2, g 3, g 4, g 5⟩

/-- The relative coordinates agree with the established project representation, at arbitrary frames. -/
theorem relative_eq (g h : Fin 6 → ℝ) :
    relative (fromCoordinates g) (fromCoordinates h) =
    fromCoordinates (originalUpperRelativeFrame g h) := by
  unfold relative fromCoordinates originalUpperRelativeFrame originalUpperAffineComp originalUpperAffineInv
  simp
  ring_nf
  simp

/-- The actual project body equation produces all six derivatives required by the estimate. -/
theorem follows_body (g u : ℝ → Fin 6 → ℝ) (s : Set ℝ) (t : ℝ)
    (hg : HasDerivWithinAt g (originalUpperBodyVelocity (g t) (u t)) s t) :
    Follows (fun x => fromCoordinates (g x)) (fun x => fromCoordinates (u x)) s t := by
  have hd := hasDerivWithinAt_pi.mp hg
  constructor
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact hd 3
  · exact hd 4
  · exact hd 5

/-- The right relative error for two paths in the project's original coordinates.
    Both bounds hold at the same times in the chosen intrinsic clock. -/
theorem original_terminal_comparison {I : Set ℝ} {T M ε c : ℝ}
    {g h u v : ℝ → Fin 6 → ℝ} (conv : Convex ℝ I) (zero : (0:ℝ)∈I)
    (span : ∀ t∈I, |t|≤T) (hT : 1≤T) (hM : 0≤M) (he : 0≤ε) (hs : ε≤c/T^4)
    (ini : h 0=g 0)
    (hg : ∀ t∈I,HasDerivWithinAt g (originalUpperBodyVelocity (g t) (u t)) I t)
    (hh : ∀ t∈I,HasDerivWithinAt h (originalUpperBodyVelocity (h t) (v t)) I t)
    (hu : ∀ t∈I,sizeLE (fromCoordinates (u t)) M)
    (hv : ∀ t∈I,sizeLE (fromCoordinates (v t)) M)
    (hd : ∀ t∈I,sizeLE (sub (fromCoordinates (v t)) (fromCoordinates (u t))) ε) :
    ∀ t∈I, sizeLE (fromCoordinates (originalUpperRelativeFrame (g t) (h t)))
      (c*(1+4*M*(1+2*M))/T) := by
  intro t ht
  rw [←relative_eq]
  have raw := relative_flow_bound (g:=fun x => fromCoordinates (g x))
    (h:=fun x => fromCoordinates (h x)) (u:=fun x => fromCoordinates (u x))
    (v:=fun x => fromCoordinates (v x)) conv zero span hM he (congrArg fromCoordinates ini)
    (fun x hx => follows_body g u I x (hg x hx)) (fun x hx => follows_body h v I x (hh x hx))
    hu hv hd t ht
  have B := terminal_budget hT hM he hs
  exact ⟨raw.1.trans B,raw.2.1.trans B,raw.2.2.1.trans B,raw.2.2.2.1.trans B,
    raw.2.2.2.2.1.trans B,raw.2.2.2.2.2.trans B⟩
#print axioms original_terminal_comparison
#print axioms relative_eq
#print axioms follows_body
end
end PaperI.TerminalFlowReview
