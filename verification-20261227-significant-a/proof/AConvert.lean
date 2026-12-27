import ARescale
import AWidth

/-! Fixed signed a-levels, preserving the original coefficient label at node zero. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.AChart

open PaperII.DChart (at_zero)
def grid (c : Model) (f : ℝ → Gp) (s : ℝ) : Tuple (c.m-1) :=
  Fin.cases 0 (fun i => f (s*((i.val:ℝ)+1)))

theorem original_nodes {Z : CoefficientSpace 4} {f : ℝ → Gp} {K H σ s : ℝ}
    (h : ATrace K H Z σ f) (c : Model) (hs : 0 < s) (hroom : s*4 ≤ H/2) :
    Window K Z (grid c f s) ∧ (grid c f s 0 = 0) ∧
      ∀ i : Fin (c.m-1), grid c f s i.succ 0 = σ*s*((i.val:ℝ)+1) := by
  have ht (i : Fin (c.m-1)) : s*((i.val:ℝ)+1) ∈ Set.Icc 0 (H/2) := by
    have hm : c.m ≤ 5 := by cases c <;> decide
    have hi : (i.val:ℝ)+1 ≤ 4 := by exact_mod_cast (show i.val+1 ≤ 4 by omega)
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left hi hs.le).trans hroom⟩
  refine ⟨?_,rfl,?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · change ∀ α, |originalUpperCoefficientPullback Z 0 α| ≤ 2*K
      rw [at_zero]
      exact h.fixed
    · exact fun j => h.window _ (ht j)
  · intro i
    rw [mul_assoc]
    exact h.level _ (ht i)


theorem convert_path (c : Model) (k n : ℕ)
    {H K P B s σ Δ U W : ℝ} {p : RefRates} {J : CoefficientSpace 4}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hH : 1 ≤ H) (hn : B = P^n)
    (hk : B⁻¹ ≤ ((P^k)⁻¹)^2/16384) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hU : p.U H ≤ 2*U) (hW : p.W H ≤ 2*W)
    (hs : 0 < s) (hroom : s*4 ≤ H/2) (hst : 8*s*B^2 ≤ B⁻¹*H)
    (hp : PathInput H K B p σ J) (hv : Valid B p) (hready : Ready c p (σ*s) B Δ) :
    ∃ (l : Gp) (h : Tuple (c.m-1)), Window K J h ∧ Signed c k n P Δ h ∧
      ‖l‖ ≤ B^6 ∧ ‖h 0‖ ≤ B^6 ∧ ∀ i : Fin (c.m-1), ∃ x y : Gp,
        Box H U W (B^6) (σ*s*((i.val:ℝ)+1)) x ∧ ‖y‖ ≤ B^6 ∧
        h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y := by
  obtain ⟨f,hf,hpath⟩ := hp
  obtain ⟨g,d,e,r,l,h0,hl,hg⟩ := hpath s hs hroom hst
  obtain ⟨x,y,z,hx,hy,hz,hc,hfac⟩ := hready
  have b : 1 ≤ B := by linarith
  have h6 := le_self_pow₀ b (by decide : 6 ≠ 0)
  have hε : 0 < (P^k)⁻¹ := by positivity
  have hε1 := inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ P by linarith) (n:=k))
  have hder : System g (σ*s) (fun t => σ*s*d t) (fun t => σ*s*e t) (fun t => σ*s*r t) :=
    fun t ht => (hg t ht).1
  obtain ⟨v,hclose,heq⟩ := rescaled_flow c g d e r (σ*s) hε hε1
    (zero_lt_one.trans_le b) hk h0 hder hx hy hz hc (by
      intro t ht
      obtain ⟨_,h1,h2,h3,_⟩ := hg t ht
      exact ⟨h1,h2,h3⟩)
  have ha : |σ*s| ≤ H := by
    have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,hf.sign,Real.sqrt_one]
    rw [abs_mul,hσ,one_mul,abs_of_pos hs]
    linarith
  have hbox := physical_box h0 hder hB hH hu hw ha (by
    intro t ht
    obtain ⟨_,hd,he,hr,_⟩ := hg t ht
    have aux {a b' : ℝ} (h : Rel B⁻¹ a b') : |σ*s*a| ≤ H*(2*|b'|) := by
      rw [abs_mul];exact mul_le_mul ha (h.bound (inv_le_one_of_one_le₀ b))
        (abs_nonneg _) (zero_le_one.trans hH)
    have h₁ : H*|p.d| ≤ 2*U := (le_max_right _ _).trans hU
    have h₂ : H*|p.f| ≤ 2*W := (le_max_right _ _).trans hW
    exact ⟨(aux hd).trans (by linarith only [h₁]),
      (aux he).trans (by linarith only [mul_le_mul_of_nonneg_left hv.2.1 (zero_le_one.trans hH)]),
      (aux hr).trans (by linarith only [h₂])⟩)
  have hnode (i : Fin (c.m-1)) : (i.val:ℝ)+1 ∈ Set.Icc (0:ℝ) 4 := by
    have hm : c.m ≤ 5 := by cases c <;> decide
    exact ⟨by positivity,by exact_mod_cast (show i.val+1 ≤ 4 by omega)⟩
  obtain ⟨hwindow,hzero,_⟩ := original_nodes hf c hs hroom
  refine ⟨l,grid c f s,hwindow,?_,hl.trans h6,by rw [hzero,norm_zero]; positivity,?_⟩
  · refine ⟨x,y,z,8,v,l,hx,hy,hz,by norm_num,hclose,hfac,?_⟩
    intro i
    have hc (j : Fin (c.m-1+1)) : (Fin.cast (arity c) j).val = j.val := rfl
    simp only [signedNodes,asTuple,heq,hc]
    refine Fin.cases ?_ ?_ i
    · refine Or.inr ⟨l,?_,hl.trans hn.le⟩
      rw [hzero]
      change originalUpperAffineComp l (g ((0:ℕ):ℝ)) = _
      rw [Nat.cast_zero,h0]
      funext j
      fin_cases j <;> simp [originalUpperAffineComp]
    · intro j
      obtain ⟨_,_,_,_,_,u,hu,hu'⟩ := hg _ (hnode j)
      refine Or.inl ⟨u,?_,hu.trans hn.le⟩
      simp only [grid,Fin.cases_succ,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      exact hu'
  · intro i
    obtain ⟨_,_,_,_,_,u,hu,hu'⟩ := hg _ (hnode i)
    exact ⟨_,u,hbox _ (hnode i),hu.trans h6,hu'⟩

#print axioms original_nodes
#print axioms convert_path
end PaperII.AChart

