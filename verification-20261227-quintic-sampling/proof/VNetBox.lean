import VNetUnion
import SharpNetD

/-! I1522 and II1106–1152. The levels q and the displacement widths
are fixed before varying J. The original coefficients see the clamped
widths, including the full b-width H on the small-u branch. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.VChart
namespace PaperII.Quintic

structure DSheet where
  row : Row
  u : ℝ
  w : ℝ
  Δ : ℝ
  pos : 0 < Δ
  q : Fin (row.cert.m - 1) → ℝ

namespace DSheet

def box (s : DSheet) (H : ℝ) : Gp := DBox H (max 1 s.u) (max 1 s.w)

def visible (s : DSheet) (B H P K t β : ℝ) (J : CoefficientSpace 5) : Prop :=
  ∃ h : Tuple (s.row.cert.m - 1),
    Window K J h ∧ ‖h 0‖ ≤ P^t ∧
    (∀ i : Fin (s.row.cert.m - 1), Fits B (s.box H) (h i.succ) ∧ h i.succ 3 = s.q i) ∧
    OriginalNets.Alternative 5 P s.Δ β h

theorem small_widths (s : DSheet) (H : ℝ) (h : s.u ≤ 1) :
    s.box H 0 = 1 ∧ s.box H 1 = H ∧ s.box H 2 = H * max 1 s.w := by
  simp [box,DBox,max_eq_left h]

theorem slices {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H) (s : DSheet) :
    ∃ (N : ℕ) (net : Fin (s.row.cert.m - 1) → Finset Gp),
      (N:ℝ) ≤ (128*B)^6 * (H^3 * (max 1 s.u)^3 * (max 1 s.w)^3) ∧
      (∀ i, (net i).card ≤ N) ∧
      (∀ i, ∀ g ∈ net i, g 3 = s.q i) ∧
      ∀ i x, Fits B (s.box H) x → x 3 = s.q i → Near (net i) x := by
  have h := fun i => d_net hB hH (le_max_left 1 s.u) (le_max_left 1 s.w) (s.q i)
  unfold Slice at h
  choose net hn using h
  refine ⟨⌊(128*B)^6 * (H^3 * (max 1 s.u)^3 * (max 1 s.w)^3)⌋₊,net,
    Nat.floor_le (by positivity),fun i => Nat.le_floor (hn i).1,fun i => (hn i).2.1,?_⟩
  exact fun i => (hn i).2.2.1

theorem realize {B H P t : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H) (ht : 1 ≤ P^t) (s : DSheet) :
    ∃ C : DNet, C.row = s.row ∧ C.frame.Δ = s.Δ ∧
      (C.frame.N:ℝ) ≤ (128*B)^6 * (H^3 * (max 1 s.u)^3 * (max 1 s.w)^3) ∧
      ∀ K β J, s.visible B H P K t β J → C.frame.covers P K t β J := by
  obtain ⟨N,net,hN,hcard,_,hnear⟩ := slices hB hH s
  refine ⟨⟨s.row,⟨s.Δ,s.pos,N,net,hcard⟩⟩,rfl,rfl,hN,?_⟩
  rintro K β J ⟨h,hwin,hinit,hbox,hcert⟩
  refine ⟨h,hwin,⟨hinit,?_⟩,hcert⟩
  intro i
  obtain ⟨g,hg,u,hu,hu'⟩ := hnear i _ (hbox i).1 (hbox i).2
  exact ⟨g,hg,u,hu,hu'.trans ht⟩

#print axioms small_widths
#print axioms slices
#print axioms realize
end DSheet
end PaperII.Quintic
