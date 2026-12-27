import TBounds
import TRescale
import TWidth

/-! Select actual nodes at equally spaced signed levels. The fixed node
is the original identity while the left translated comparison starts at l. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove Rel)
namespace PaperII.FChart

def Rect (R V U H B q : ℝ) (x : Gp) : Prop :=
  |x 0| ≤ B*R ∧ |x 1| ≤ B*V ∧ |x 2| ≤ B*(H*V) ∧
  |x 3| ≤ B*U/H ∧ |x 4| ≤ B*U ∧ |x 5| ≤ B*H ∧ x 5 = q

theorem convert_path (c : Model) (k a : ℕ)
    {H K B σ P s G Δ R V U D : ℝ} {p : RefRates} {J : CoefficientSpace 4}
    (hp : PathInput H K B p σ J) (hP : 2 ≤ P) (hB : 1 ≤ B) (ha : B ≤ P^a)
    (hsmall : B⁻¹ ≤ ((P^k)⁻¹)^2/16384)
    (hs : 0 < s) (hroom : s*4 ≤ H/2) (hst : 8*s*B^2 ≤ B⁻¹*H)
    (hH : 0 < H) (ht : ReadyTest c p (σ*s) B G) (hΔ : Δ ≤ G)
    (hR : 0 < R) (hV : 0 < V) (hU : 0 < U)
    (hD : 1 ≤ D) (_hBD : B ≤ D) (hcap : R*U ≤ D*H*V)
    (hr : 2*p.r H ≤ D*R) (hv : 2*p.v H ≤ D*V) (hu : 2*p.u H ≤ D*U) :
    ∃ (l : Gp) (h : Tuple (c.m-1)), Window K J h ∧ Signed c k a P Δ h ∧
      ‖l‖ ≤ B ∧ ‖h 0‖ ≤ B ∧ ∀ i : Fin (c.m-1), ∃ x y : Gp,
        Rect R V U H (100*D^3) (σ*s*((i.val:ℝ)+1)) x ∧ ‖y‖ ≤ B ∧
        h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y := by
  obtain ⟨f,hf,hpath⟩ := hp
  obtain ⟨g,α,χ,d,l,h0,hl,hg⟩ := hpath s hs hroom hst
  obtain ⟨x,y,hx,hy,hw,hcentre,hfac⟩ := ht
  have hε : 0 < (P^k)⁻¹ := by positivity
  have hε1 := inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ P by linarith) (n:=k))
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) := (hg t ht).1
  obtain ⟨z,hclose,heq⟩ := rescaled_flow c g α χ d (σ*s) hε hε1
    (show (1:ℝ) ≤ 32 by norm_num) h0 hder hx hy hw (by
      intro t ht
      obtain ⟨_,h1,h2,h3,_⟩ := hg t ht
      exact frozen_test c hB hε hε1 hsmall hcentre (h1.mul _) (h2.mul _) (h3.mul _))
  have hsH : |σ*s| ≤ H := by
    have hσ : |σ| = 1 := by nlinarith [hf.sign,sq_abs σ,abs_nonneg σ]
    rw [abs_mul,hσ,one_mul,abs_of_pos hs]
    linarith
  have hwidth := physical_box g α χ d (σ*s) h0 hder hH hD hR.le hV.le hU.le hsH hcap (by
    intro t ht
    obtain ⟨_,h1,h2,h3,_⟩ := hg t ht
    have hi := inv_le_one_of_one_le₀ hB
    refine ⟨?_,?_,?_⟩
    · refine (mul_le_mul_of_nonneg_left (h1.bound hi) hH.le).trans ?_
      rw [mul_left_comm]
      exact hr
    · refine (mul_le_mul_of_nonneg_left (h2.bound hi) hH.le).trans ?_
      rw [mul_left_comm]
      exact hv
    · refine (mul_le_mul_of_nonneg_left (h3.bound hi) (sq_nonneg H)).trans ?_
      rw [mul_left_comm]
      exact hu)
  have hnode (i : Fin (c.m-1)) : (i.val:ℝ)+1 ∈ Set.Icc (0:ℝ) 4 := by
    have hm : c.m ≤ 5 := by cases c <;> decide
    exact ⟨by positivity,by exact_mod_cast (show i.val+1 ≤ 4 by omega)⟩
  obtain ⟨hwindow,hzero,_⟩ := original_nodes hf c hs hroom
  refine ⟨l,grid c f s,hwindow,?_,hl,by rw [hzero,norm_zero]; linarith,?_⟩
  · refine ⟨x,y,σ*s,32,z,l,hx,hy,hw,by norm_num,hclose,hΔ.trans hfac,?_⟩
    intro i
    have hc (j : Fin (c.m-1+1)) : (Fin.cast (arity c) j).val = j.val := rfl
    simp only [signedNodes,asTuple,heq,hc]
    refine Fin.cases ?_ ?_ i
    · refine Or.inr ⟨l,?_,hl.trans ha⟩
      rw [hzero]
      change originalUpperAffineComp l (g ((0:ℕ):ℝ)) = _
      rw [Nat.cast_zero,h0]
      funext j
      fin_cases j <;> simp [originalUpperAffineComp]
    · intro j
      obtain ⟨_,_,_,_,_,u,hu,hu'⟩ := hg _ (hnode j)
      refine Or.inl ⟨u,?_,hu.trans ha⟩
      simp only [grid,Fin.cases_succ,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      exact hu'
  · intro i
    obtain ⟨_,_,_,_,hq,u,hu,hu'⟩ := hg _ (hnode i)
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hwidth _ (hnode i)
    exact ⟨_,u,⟨ha,hb,hc,hd,he,hf,hq⟩,hu,hu'⟩

#print axioms convert_path
end PaperII.FChart
