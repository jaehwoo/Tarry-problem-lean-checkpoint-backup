import RQAParab
import RQASum
import RQACubicReady

noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart

theorem physical_box {g : ℝ → Gp} {a H U W B : ℝ} {d e f : ℝ → ℝ}
    (hz : g 0 = 0) (hg : System g a d e f) (hB : 8 ≤ B) (hH : 1 ≤ H)
    (hu : 1 ≤ U) (hw : 1 ≤ W) (ha : |a| ≤ H)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ 4*U ∧ |e t| ≤ 2*B*H ∧ |f t| ≤ 4*W)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    Box H U W (B^6) (a*t) (g t) := by
  have h := zero_lt_one.trans_le hH
  have u := zero_lt_one.trans_le hu
  have w := zero_lt_one.trans_le hw
  let M := max H (U*W)
  have hm : H ≤ M := le_max_left _ _
  have hM := h.trans_le hm
  have hp : U*W ≤ M := le_max_right _ _
  have hA := rate_bound_zero hz hg 0 h.le (fun _ _ => ha)
  have hd := rate_bound_zero hz hg 3 (R:=4*U) (by positivity) (fun s hs => (hb s hs).1)
  have hf := rate_bound_zero hz hg 5 (R:=4*W) (by positivity) (fun s hs => (hb s hs).2.2)
  have hD := rate_bound_zero hz hg 1 (R:=4*H*(4*U)) (by positivity) (by
    intro s hs
    change |g s 0*d s| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hA s hs) (hb s hs).1 (abs_nonneg _) (by positivity))
  have hC := rate_bound_zero hz hg 2 (R:=4*H*(2*B*H)+4*(4*H*(4*U))*(4*W))
    (by positivity) (by
      intro s hs
      change |g s 0*e s+g s 1*f s| ≤ _
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hA s hs) (hb s hs).2.1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hD s hs) (hb s hs).2.2 (abs_nonneg _) (by positivity)))
  have hE := rate_bound_zero hz hg 4 (R:=2*B*H+4*(4*U)*(4*W)) (by positivity) (by
    intro s hs
    change |e s + g s 3*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb s hs).2.1
      (mul_le_mul (hd s hs) (hb s hs).2.2 (abs_nonneg _) (by positivity)))
  have h6 : 32*B+1024 ≤ B^6 := by
    have h5 : (8:ℝ)^5 ≤ B^5 := by gcongr
    rw [pow_succ]
    nlinarith only [hB,mul_le_mul_of_nonneg_right h5 (show 0 ≤ B by linarith)]
  have b6 : 64 ≤ B^6 := by linarith only [h6,hB]
  refine ⟨(hA t ht).trans ?_,(hD t ht).trans ?_,(hC t ht).trans ?_,
    (hd t ht).trans ?_,(hE t ht).trans ?_,(hf t ht).trans ?_,exact_a hz hg t ht⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [b6]) h.le
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right b6 (mul_nonneg h.le u.le))
  · change _ ≤ B^6*(H*M)
    apply le_trans _ (mul_le_mul_of_nonneg_right h6 (mul_nonneg h.le hM.le))
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ H*B by positivity),
      mul_le_mul_of_nonneg_left hp h.le]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [b6]) u.le
  · change _ ≤ B^6*M
    have h' : 8*B+256 ≤ B^6 := by linarith only [h6,hB]
    apply le_trans _ (mul_le_mul_of_nonneg_right h' hM.le)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ B by linarith),hp]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [b6]) w.le

#print axioms physical_box
end PaperII.RAChart
end

/-! Fixed signed a-levels, preserving the original coefficient label at node zero. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.RAChart

open PaperII.VChart (at_zero)
def grid (c : Model) (f : ℝ → Gp) (s : ℝ) : Tuple (c.m-1) :=
  Fin.cases 0 (fun i => f (s*((i.val:ℝ)+1)))

theorem original_nodes {Z : CoefficientSpace 5} {f : ℝ → Gp} {K H σ s : ℝ}
    (h : ATrace K H Z σ f) (c : Model) (hs : 0 < s) (hroom : s*4 ≤ H/2) :
    PaperI.OriginalNets.Window K Z (grid c f s) ∧ (grid c f s 0 = 0) ∧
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
    {H K P B s σ Δ U W : ℝ} {p : RefRates} {J : CoefficientSpace 5}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hH : 1 ≤ H) (hn : B = P^n)
    (hk : B⁻¹ ≤ ((P^k)⁻¹)^2/16384) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hU : p.U H ≤ 2*U) (hW : p.W H ≤ 2*W)
    (hs : 0 < s) (hroom : s*4 ≤ H/2) (hst : 8*s*B^2 ≤ B⁻¹*H)
    (hp : PathInput H K B p σ J) (hv : Valid B p) (hready : Ready c p (σ*s) B Δ) :
    ∃ (l : Gp) (h : Tuple (c.m-1)), PaperI.OriginalNets.Window K J h ∧ Signed c k n P Δ h ∧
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
end PaperII.RAChart
end
