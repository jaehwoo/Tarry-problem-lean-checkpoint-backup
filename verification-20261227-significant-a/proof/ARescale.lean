import ANormal
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.AChart

open PaperII.FChart (fInverse)

def Ready (c : Model) (p : RefRates) (w B Δ : ℝ) :=
  ∃ x y z : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    Centre c B⁻¹ (w*y/x) (w*z/y*p.d) (w/y*p.e) (w/z*p.f) ∧ Δ*2^42 ≤ |c.factor x y z|

theorem rescaled_velocity {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (w d e f : ℝ) :
    diagonalState (fInverse x y z) ![w,0,0,w*d,w*e,w*f] =
      ![w*y/x,0,0,w*z/y*d,w/y*e,w/z*f] := by
  ext i
  fin_cases i <;> simp [diagonalState,fInverse] <;> field_simp <;> ring

theorem rescaled_flow (c : Model) (g : ℝ → Gp) (d e f : ℝ → ℝ) (w : ℝ)
    {x y z ε B : ℝ} {p : RefRates} (he : 0 < ε) (h1 : ε ≤ 1)
    (hB : 0 < B) (hsmall : B⁻¹ ≤ ε^2/16384)
    (h0 : g 0 = 0)
    (hg : System g w (fun t => w*d t) (fun t => w*e t) (fun t => w*f t))
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : Centre c B⁻¹ (w*y/x) (w*z/y*p.d) (w/y*p.e) (w/z*p.f))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, Rel B⁻¹ (d t) p.d ∧ Rel B⁻¹ (e t) p.e ∧ Rel B⁻¹ (f t) p.f) :
    ∃ h : Fin c.m → Gp, Close c ε 8 h ∧ ∀ i, diagonalState ![x,y,z] (h i) = g i.val := by
  let G := fun t => diagonalState (fInverse x y z) (g t)
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  have hn (i : Fin 3) : fInverse x y z i ≠ 0 := inv_ne_zero (hs i)
  have hG : G 0 = 0 := by
    ext i
    fin_cases i <;> simp [G,h0,diagonalState]
  have hv : System G (w*y/x) (fun t => w*z/y*d t) (fun t => w/y*e t) (fun t => w/z*f t) := by
    intro t ht
    have hh := diagonal_deriv _ hn (hg t ht)
    rw [rescaled_velocity hx hy hz] at hh
    exact hh
  refine ⟨fun i => G i.val,normalize c he h1 (inv_pos.mpr hB) hsmall hG hv hc ?_,?_⟩
  · intro t ht
    obtain ⟨hd,he',hf⟩ := hb t ht
    exact ⟨hd.mul _,he'.mul _,hf.mul _⟩
  · exact fun i => diagonalState_inverse_reverse _ hs (g i.val)

#print axioms rescaled_velocity
#print axioms rescaled_flow
end PaperII.AChart

