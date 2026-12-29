import HLRScale
import HLVLeftSheet

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.LVChart (diagonalState RightMove common_left_minor moved_gram)
namespace PaperII.LAChart

private theorem lower_signed {a b g Δ : ℝ} (he : a = g*b)
    (hb : 1 ≤ 2^7800 * |b|) (hg : Δ*2^7800 ≤ |g|) : Δ ≤ |a| := by
  rw [he,abs_mul]
  rcases le_total 0 Δ with h|h
  · calc
      _ ≤ Δ*(2^7800*|b|) := le_mul_of_one_le_right h hb
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  exact h.trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))

attribute [local irreducible] minorMatrix Model.factor

theorem signed_minor (hTable : CorrectTable) (c : Model) {x y z Δ : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : Fin c.m → Gp) (l : Gp) (ht : expected c/2 ≤ |volume c h|)
    (hg : Δ*2^7800 ≤ |c.factor x y z|) :
    Minor 11 Δ (signedNodes c x y z h l) := by
  let u : Fin c.m → Gp := fun t => diagonalState ![x,y,z] (h t)
  change Minor 11 Δ (fun i => originalUpperAffineComp l (asTuple c u i))
  apply common_left_minor
  apply volume_minor c u
  unfold u
  exact lower_signed (volume_diag c hx hy hz h) ((half_model hTable c).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))) hg

theorem signed_transport (hTable : CorrectTable) (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (c : Model) (k : ℕ) (Δ : ℝ) (p : Tuple (c.m-1)),
      Margin c k → Signed c k a P Δ p → Alternative 11 P Δ β p := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  rintro P β hP hb c k Δ p hk ⟨x,y,z,B,h,l,hx,hy,hz,hB,hcl,hg,hm⟩
  exact Or.inr ⟨_,signed_minor hTable c hx hy hz h l (hk P hP B hB h hcl) hg,
    hn P β hP hb p _ hm⟩

#print axioms lower_signed
#print axioms signed_minor
#print axioms signed_transport
end PaperII.LAChart
end
