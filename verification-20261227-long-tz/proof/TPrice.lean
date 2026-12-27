import TRequest
import TSize
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart


variable {B H σ G : ℝ} {g p : RefRates}

theorem gain_pos {q : Branch} {c : Model} {r U v : ℝ}
    (hH : 0 < H) (hu : 0 < U) (hr : q = .terminal → 1 ≤ r)
    (hv : q = .paired ∨ q = .shortP ∨ q = .longP → 0 < v)
    (req : Request H U v r q c G) : 0 < G := by
  cases req <;> first | positivity | (have := hv (by simp); positivity) |
    (have := zero_lt_one.trans_le (hr rfl); positivity)

theorem request_price {q : Branch} {c : Model}
    (hB : 8 ≤ B) (hH : B ≤ H) (hp : Valid B p) (hg : Valid B g)
    (ht : tag H (pick H B) p = tag H (pick H B) g)
    (hs : σ*σ = 1) (hq : pick H B g = q)
    (req : Request H (g.U H) (g.v H) (g.r H) q c G) :
    ∃ Z, ReadyTest c p (σ*(H/stretch c B)) B Z ∧ G/B^20000 ≤ Z := by
  have b : 1 ≤ B := by linarith
  have b0 := zero_lt_one.trans_le b
  have h := b0.trans_le hH
  have hU : 0 < g.U H := zero_lt_one.trans_le (le_max_left _ _)
  have v0 : 0 ≤ g.v H := by unfold RefRates.v; positivity
  have eq : pick H B p = q := (show pick H B p = pick H B g from congrArg Prod.fst ht).trans hq
  have hl := pick_limits hB hH hp
  rw [eq] at hl
  have hx := same_size hB hH hp hg ht
  dsimp only at hx
  rw [hq] at hx
  obtain ⟨_,_,_,hr,hu,hz,hv⟩ := hx
  have m (hm : q = .bounded ∨ q = .paired) :
      ∃ Z, ReadyTest .M5 p (σ*(H/stretch .M5 B)) B Z ∧ H^55/B^20000 ≤ Z := by
    have hr' := hr (by tauto)
    have hr0 := pos_of_mul_pos_right (h.trans_le hr') b0.le
    obtain ⟨hl',_,_,_,hw⟩ := signed_spacing .M5 hB hH hs
    exact ⟨_,calibrateM h hl' hw hr0,payM b h hr' hr0⟩
  have par (hj : q = .paired ∨ q = .shortP ∨ q = .longP) :
      ∃ Z, ReadyTest .P4 p (σ*(H/stretch .P4 B)) B Z ∧ H^35*g.v H ^31/B^20000 ≤ Z := by
    obtain ⟨hv0,hm⟩ := hl.2.2.1 hj
    obtain ⟨hl',_,_,_,hw⟩ := signed_spacing .P4 hB hH hs
    exact ⟨_,calibrateP h hl' hw b0 hv0 hm,payP b h v0 (hv hj) hv0⟩
  cases req with
  | bounded => exact m (Or.inl rfl)
  | first => exact m (Or.inr rfl)
  | second => exact par (by simp)
  | shortP => exact par (by simp)
  | longP => exact par (by simp)
  | shortC =>
    obtain ⟨hr0,hu0,hc⟩ := hl.2.2.2 (by simp)
    obtain ⟨hl',_,_,_,hw⟩ := signed_spacing .C5 hB hH hs
    exact ⟨_,calibrateC .C5 (Or.inl rfl) h hl' hw b0 hr0 hu0 hc,
      payShort b h hU (hr (by simp)) (hu (by simp)) hr0 hu0⟩
  | longC =>
    obtain ⟨hr0,hu0,hc⟩ := hl.2.2.2 (by simp)
    obtain ⟨hl',_,_,_,hw⟩ := signed_spacing .C4 hB hH hs
    exact ⟨_,calibrateC .C4 (Or.inr rfl) h hl' hw b0 hr0 hu0 hc,
      payLong b h hU (hr (by simp)) (hu (by simp)) hr0 hu0⟩
  | terminal =>
    obtain ⟨hr0,hu0,hc⟩ := hl.2.2.2 (by simp)
    obtain ⟨hl',_,_,_,hw⟩ := signed_spacing .C4 hB hH hs
    have hZ := zero_lt_one.trans_le (terminal_one hB hH hg hq)
    exact ⟨_,calibrateC .C4 (Or.inr rfl) h hl' hw b0 hr0 hu0 hc,
      payTerminal b h hU hZ (hz rfl) (hu (by simp)) hr0 hu0⟩

#print axioms gain_pos
#print axioms request_price
end PaperII.FChart

