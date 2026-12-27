import AMargins
import ACompare

/-! Simultaneous sampled-minor and Gram transfer for all six models.
The hypothesis on the normalized states is explicitly coordinatewise.
For Pa the separate f coordinates can be large, and for Me the
separate a, c and f coordinates can be large. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (RightMove moved_gram)
namespace PaperII.AChart

def Window : (c : Model) → ℝ → ℝ → (Fin c.m → Gp) → Prop
  | .Me, δ, B, h => MixedClose δ B h
  | c, δ, B, h => Close c δ B h

theorem stable_windows :
    ∃ k : Model → ℕ, ∀ (c : Model) (P : ℝ), 2 ≤ P → ∀ B : ℝ, 0 < B →
      ∀ h : Fin c.m → Gp, Window c (P^(k c))⁻¹ B h → expected c / 2 ≤ |volume c h| := by
  obtain ⟨k,hk⟩ := margins
  obtain ⟨j,hj⟩ := mixed_window
  refine ⟨fun c => if c = .Me then j else k c,?_⟩
  intro c
  cases c
  · exact hk .Pa
  · exact hk .Ce
  · exact hj
  · exact hk .Le
  · exact hk .Md
  · exact hk .Cd

theorem stable_sampling (a : ℕ) :
    ∃ (k : Model → ℕ) (n : ℕ), ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (c : Model) (H U V W B E x y z Δ : ℝ) (h : Fin c.m → Gp) (l : Gp),
      0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B → 0 < E →
      AxisBounds B (c.first H U W) x → AxisBounds B (c.middle H U W) y →
      AxisBounds B (c.third H V W) z → Window c (P^(k c))⁻¹ E h →
      Δ*2^42*B^190 ≤ c.gain H U V W →
      Minor 4 Δ (signedNodes c x y z h l) ∧
      ∀ p : Tuple (c.m-1), (∀ i, RightMove (P^a) (p i) (signedNodes c x y z h l i)) →
        Alternative 4 P Δ β p := by
  obtain ⟨k,hk⟩ := stable_windows
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨k,n,?_⟩
  intro P β hP hβ c H U V W B E x y z Δ h l hH hU hV hW hB hE hx hy hz hw hΔ
  obtain ⟨hx',hy',hz',hg⟩ := signed_threshold c hH hU hV hW hB hx hy hz hΔ
  have hm := signed_minor c hx' hy' hz' h l (hk c P hP E hE h hw) hg
  exact ⟨hm, fun p hp => Or.inr ⟨_,hm,hn P β hP hβ p _ hp⟩⟩

#print axioms stable_windows
#print axioms stable_sampling
end PaperII.AChart
