import RUScale
import RUTCalibrate
import TRescale
import RUTFrame
import TConvert
import RUVSection

/-! I1569 and II1419, II1451, II1481. Restrict the degree-independent signed flow
comparison to the four actual sample times for each degree-7 test. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperII.URChart
open PaperII.UVChart (diagonalState)
open PaperII.FChart (FlowBounds)
namespace PaperII.UFChart

theorem test_length (c : Test) : c.cert.m = 4 := by cases c <;> rfl

theorem flow_length (c : Test) : c.cert.m ≤ c.flow.m := by cases c <;> decide

theorem close_nodes (c : Test) {δ B : ℝ} {u : Fin c.flow.m → Gp}
    (h : FChart.Close c.flow δ B u) :
    Close c.cert δ B (fun i => u (Fin.castLE (flow_length c) i)) := by
  cases c with
  | mixed =>
    exact ⟨fun t => h.1 (Fin.castLE (flow_length .mixed) t),
           fun t => h.2 (Fin.castLE (flow_length .mixed) t)⟩
  | ordered => exact h
  | cubic => exact h

theorem rescaled_flow (c : Test) (g : ℝ → Gp) (α χ d : ℝ → ℝ) (w : ℝ)
    {x y δ B : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) ![w*α t,w*χ t,0,w*d t,0,w]) (Set.Icc (0:ℝ) 4) t)
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, FlowBounds c.flow δ B (w*y/x*α t) (w^2/x*χ t) (w^2/y*d t)) :
    ∃ h : Fin c.cert.m → Gp, Close c.cert δ B h ∧
      ∀ i, diagonalState ![x,y,w] (h i) = g i.val := by
  obtain ⟨z,hz,hg'⟩ := FChart.rescaled_flow c.flow g α χ d w hδ hδ₁ hB h0 hg hx hy hw hb
  exact ⟨_, close_nodes c hz,fun i => hg' (Fin.castLE (flow_length c) i)⟩

#print axioms test_length
#print axioms flow_length
#print axioms close_nodes
#print axioms rescaled_flow
end PaperII.UFChart
end

/-! I1572–1582. Use the actual frame at the first node and bounded
right comparisons on unchanged original f levels. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperII.URChart
open PaperII.UVChart (diagonalState RightMove at_zero)
open PaperII.FChart (RefRates Rect physical_box frozen_test)
namespace PaperII.UFChart

def grid (c : Test) (f : ℝ → Gp) (s : ℝ) : Tuple (c.cert.m-1) :=
  Fin.cases 0 (fun i => f (s*((i.val:ℝ)+1)))

theorem original_nodes {Z : CoefficientSpace 7} {f : ℝ → Gp} {K H σ s : ℝ}
    (h : FTrace K H Z σ f) (c : Test) (hs : 0 < s) (hroom : s*4 ≤ H/2) :
    Window K Z (grid c f s) ∧ (grid c f s 0 = 0) ∧
      ∀ i : Fin (c.cert.m-1), grid c f s i.succ 5 = σ*s*((i.val:ℝ)+1) := by
  have ht (i : Fin (c.cert.m-1)) : s*((i.val:ℝ)+1) ∈ Set.Icc 0 (H/2) := by
    have hm : c.cert.m ≤ 5 := by rw [test_length];decide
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


#print axioms original_nodes
theorem convert_path (c : Test) (k a : ℕ)
    {H K B σ P s G Δ R V U D : ℝ} {p : RefRates} {J : CoefficientSpace 7}
    (hp : PathInput H K B p σ J) (hP : 2 ≤ P) (hB : 1 ≤ B) (ha : B ≤ P^a)
    (hsmall : B⁻¹ ≤ ((P^k)⁻¹)^2/16384)
    (hs : 0 < s) (hroom : s*4 ≤ H/2) (hst : 8*s*B^2 ≤ B⁻¹*H)
    (hH : 0 < H) (ht : ReadyTest c p (σ*s) B G) (hΔ : Δ*2^2600 ≤ G)
    (hR : 0 < R) (hV : 0 < V) (hU : 0 < U)
    (hD : 1 ≤ D) (_hBD : B ≤ D) (hcap : R*U ≤ D*H*V)
    (hr : 2*p.r H ≤ D*R) (hv : 2*p.v H ≤ D*V) (hu : 2*p.u H ≤ D*U) :
    ∃ (l : Gp) (h : Tuple (c.cert.m-1)), Window K J h ∧ Signed c.cert k a P Δ h ∧
      ‖l‖ ≤ B ∧ ‖h 0‖ ≤ B ∧ ∀ i : Fin (c.cert.m-1), ∃ x y : Gp,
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
      exact frozen_test c.flow hB hε hε1 hsmall hcentre (h1.mul _) (h2.mul _) (h3.mul _))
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
  have hnode (i : Fin (c.cert.m-1)) : (i.val:ℝ)+1 ∈ Set.Icc (0:ℝ) 4 := by
    have hm : c.cert.m ≤ 5 := by rw [test_length];decide
    exact ⟨by positivity,by exact_mod_cast (show i.val+1 ≤ 4 by omega)⟩
  obtain ⟨hwindow,hzero,_⟩ := original_nodes hf c hs hroom
  refine ⟨l,grid c f s,hwindow,?_,hl,by rw [hzero,norm_zero]; linarith,?_⟩
  · refine ⟨x,y,σ*s,32,z,l,hx,hy,hw,by norm_num,hclose,hΔ.trans hfac,?_⟩
    intro i
    have hc (j : Fin (c.cert.m-1+1)) : (Fin.cast (arity c.cert) j).val = j.val := rfl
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
end PaperII.UFChart
end
