import FMargins
/-! Make the output of the determinant test usable at the actual
label. Keep the common left change separate from the right errors. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram)
namespace PaperII.FChart
private theorem from_gain {x y Δ C G : ℝ} (hp : 0 < G) (h : x = G*y)
    (hy : C ≤ |y|) (hg : Δ ≤ G*C) : Δ ≤ |x| := by
  rw [h,abs_mul,abs_of_pos hp]
  exact hg.trans (mul_le_mul_of_nonneg_left hy hp.le)

theorem scale_minor (c : Model) {H U v r Δ : ℝ} (hH : 0 < H) (hU : 0 < U)
    (hv : 0 < v) (hr : 0 < r) (h : Fin c.m → Gp) (l : Gp)
    (ht : expected c / 2 ≤ |(minorMatrix c h).det|)
    (hg : Δ ≤ c.gain H U v r * (expected c / 2)) :
    Minor 4 Δ (r:=c.m-1) (fun i => originalUpperAffineComp l
      (asTuple c (fun t => diagonalState ![c.first H U v r,c.middle U,H] (h t)) i)) := by
  have hpos : 0 < c.gain H U v r := by cases c <;> simp only [Model.gain] <;> positivity
  have hdet := from_gain hpos (dilated_det c hH hU hv hr h) ht hg
  have hminor := minor_of_det c _ hdet
  exact common_left_minor l hminor

def Comparison (c : Model) (k a : ℕ) (P Δ : ℝ) (p : Tuple (c.m-1)) :=
  ∃ (H U v r B : ℝ) (h : Fin c.m → Gp) (l : Gp),
    0 < H ∧ 0 < U ∧ 0 < v ∧ 0 < r ∧ 0 < B ∧
    Close c (P^k)⁻¹ B h ∧ Δ ≤ c.gain H U v r * (expected c / 2) ∧
    ∀ i, RightMove (P^a) (p i) (originalUpperAffineComp l
      (asTuple c (fun t => diagonalState ![c.first H U v r,c.middle U,H] (h t)) i))

theorem transfer (a : ℕ) :
    ∃ (k : Model → ℕ) (n : ℕ), (∀ c, Margin c (k c)) ∧
    ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β → ∀ (c : Model) (Δ : ℝ) (p : Tuple (c.m-1)),
      Comparison c (k c) a P Δ p → Alternative 4 P Δ β p := by
  obtain ⟨k,hk⟩ := margins
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨k,n,hk,?_⟩
  rintro P β hP hb c Δ p ⟨H,U,v,r,B,h,l,hH,hU,hv,hr,hB,hcl,hg,hm⟩
  have hd := scale_minor c hH hU hv hr h l (hk c P hP B hB h hcl) hg
  exact Or.inr ⟨_,hd,hn P β hP hb p _ hm⟩

#print axioms from_gain
#print axioms scale_minor
#print axioms transfer
end PaperII.FChart
