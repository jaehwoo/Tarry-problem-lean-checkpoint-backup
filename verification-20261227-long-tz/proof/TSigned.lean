import FOriginal
import DScaledFlow
import DVariation

/-! II884 and II902. A negative signed clock and negative principal
rates require independent signed scales on the three source axes. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

theorem half_model (c : Model) : 1 ≤ expected c / 2 := by
  cases c <;> norm_num [expected,expectedQ]

def signedNodes (c : Model) (x y z : ℝ) (h : Fin c.m → Gp) (l : Gp) : Tuple (c.m-1) :=
  fun i => originalUpperAffineComp l
    (asTuple c (fun t => diagonalState ![x,y,z] (h t)) i)

private theorem lower_signed {a b g : ℝ} (he : a = g*b) (hb : 1 ≤ |b|) : |g| ≤ |a| := by
  rw [he, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) hb

theorem signed_minor (c : Model) {x y z Δ : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (h : Fin c.m → Gp) (l : Gp)
    (ht : expected c / 2 ≤ |(minorMatrix c h).det|)
    (hg : Δ ≤ |c.factor x y z|) :
    Minor 4 Δ (signedNodes c x y z h l) := by
  have hd := lower_signed (character c hx hy hz h) ((half_model c).trans ht)
  have hm := minor_of_det c _ (hg.trans hd)
  exact common_left_minor l hm

def Signed (c : Model) (k a : ℕ) (P Δ : ℝ) (p : Tuple (c.m-1)) :=
  ∃ (x y z B : ℝ) (h : Fin c.m → Gp) (l : Gp),
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ 0 < B ∧ Close c (P^k)⁻¹ B h ∧
    Δ ≤ |c.factor x y z| ∧ ∀ i, RightMove (P^a) (p i) (signedNodes c x y z h l i)

theorem signed_transport (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (c : Model) (k : ℕ) (Δ : ℝ) (p : Tuple (c.m-1)),
      Margin c k → Signed c k a P Δ p → Alternative 4 P Δ β p := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  rintro P β hP hb c k Δ p hk ⟨x,y,z,B,h,l,hx,hy,hz,hB,hcl,hg,hm⟩
  exact Or.inr ⟨_,signed_minor c hx hy hz h l (hk P hP B hB h hcl) hg,
    hn P β hP hb p _ hm⟩

#print axioms half_model
#print axioms lower_signed
#print axioms signed_minor
#print axioms signed_transport
end PaperII.FChart
