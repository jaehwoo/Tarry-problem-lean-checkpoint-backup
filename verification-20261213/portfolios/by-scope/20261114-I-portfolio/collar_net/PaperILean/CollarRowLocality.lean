import PaperILean.CollarTaylorSeed
import PaperILean.CollarWidths

namespace PaperI.CollarNet

open Filter Function Set
open scoped BigOperators ContDiff Topology

noncomputable section

private theorem horizontalCount_pullback {n m : ℕ} (b : Fin n → Bool) (I : Fin m → Fin n)
    (hI : Injective I) : horizontalCount (b ∘ I) ≤ horizontalCount b := by
  classical
  unfold horizontalCount
  apply Finset.card_le_card_of_injOn I
  · intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,comp_apply] at hj ⊢
    exact hj
  · exact hI.injOn

theorem axisJet_comp_local {N r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S T : CollarPlane → F} {f : F → ℝ} (hS : ContDiffAt ℝ N S 0) (hT : ContDiffAt ℝ N T 0)
    (hf : ContDiffAt ℝ N f (S 0)) (h₀ : S 0 = T 0)
    (h : ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ r →
      iteratedFDeriv ℝ i S 0 (axis ∘ b) = iteratedFDeriv ℝ i T 0 (axis ∘ b)) :
    ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ r → axisJet (f ∘ S) i b = axisJet (f ∘ T) i b := by
  classical
  intro i hi b hb
  have hf' : ContDiffAt ℝ N f (T 0) := h₀ ▸ hf
  unfold axisJet
  rw [iteratedFDeriv_comp hf hS (coe_order_le hi),iteratedFDeriv_comp hf' hT (coe_order_le hi),← h₀]
  simp only [FormalMultilinearSeries.taylorComp,ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,OrderedFinpartition.applyOrderedFinpartition_apply]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  funext j
  exact h _ ((p.partSize_le j).trans hi) (b ∘ p.emb j)
    ((horizontalCount_pullback b (p.emb j) (p.emb_strictMono j).injective).trans hb)

private theorem lift_one_variable_local {N k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffAt ℝ N g 0)
    (h : ∀ i ≤ k, iteratedDeriv i f 0=iteratedDeriv i g 0) :
    ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k →
      axisJet (fun x => f x.1) i b = axisJet (fun x => g x.1) i b := by
  classical
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hfs : ContDiffAt ℝ N f (P 0) := by simpa only [map_zero]
  have hgs : ContDiffAt ℝ N g (P 0) := by simpa only [map_zero]
  intro i hi b hb
  change iteratedFDeriv ℝ i (f ∘ P) 0 (axis ∘ b) = iteratedFDeriv ℝ i (g ∘ P) 0 (axis ∘ b)
  rw [linear_pre_iterated P hfs hi,linear_pre_iterated P hgs hi,map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  by_cases hall : ∀ p, b p=false
  · have he : horizontalCount b=i := by simp [horizontalCount,hall]
    rw [he] at hb
    rw [h i hb]
  · push_neg at hall
    obtain ⟨p,hp⟩ := hall
    have hp' : b p=true := Bool.eq_true_of_not_eq_false hp
    have hprod : (∏ j, P ((axis ∘ b) j))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) (by simp [P,hp'])
    rw [hprod,zero_smul,zero_smul]

private theorem scalarPair_local {N k : ℕ} {f g h j : CollarPlane→ℝ}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffAt ℝ N g 0)
    (hh : ContDiffAt ℝ N h 0) (hj : ContDiffAt ℝ N j 0)
    (h1 : ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k → axisJet f i b=axisJet g i b)
    (h2 : ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k → axisJet h i b=axisJet j i b) :
    ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k →
      iteratedFDeriv ℝ i (fun x => (f x,h x)) 0 (axis ∘ b) =
      iteratedFDeriv ℝ i (fun x => (g x,j x)) 0 (axis ∘ b) := by
  intro i hi b hb
  apply Prod.ext
  · have hfst (a c : CollarPlane→ℝ) (ha : ContDiffAt ℝ N a 0) (hc : ContDiffAt ℝ N c 0) :
        (iteratedFDeriv ℝ i (fun x => (a x,c x)) 0 (axis ∘ b)).1 = axisJet a i b := by
      have he := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left (ha.prodMk hc) (coe_order_le hi)
      exact (congrArg (fun T : CollarPlane [×i]→L[ℝ] ℝ => T (axis ∘ b)) he).symm
    rw [hfst f h hf hh,hfst g j hg hj,h1 i hi b hb]
  · have hsnd (a c : CollarPlane→ℝ) (ha : ContDiffAt ℝ N a 0) (hc : ContDiffAt ℝ N c 0) :
        (iteratedFDeriv ℝ i (fun x => (a x,c x)) 0 (axis ∘ b)).2 = axisJet c i b := by
      have he := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left (ha.prodMk hc) (coe_order_le hi)
      exact (congrArg (fun T : CollarPlane [×i]→L[ℝ] ℝ => T (axis ∘ b)) he).symm
    rw [hsnd f h hf hh,hsnd g j hg hj,h2 i hi b hb]

private theorem local_scalar_operation {N k : ℕ} {f g h j : CollarPlane→ℝ} {φ : CollarPlane→ℝ}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffAt ℝ N g 0) (hh : ContDiffAt ℝ N h 0) (hj : ContDiffAt ℝ N j 0)
    (hφ : ContDiff ℝ N φ) (h1 : ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k → axisJet f i b=axisJet g i b)
    (h2 : ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k → axisJet h i b=axisJet j i b) :
    ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k →
      axisJet (fun x => φ (f x,h x)) i b=axisJet (fun x => φ (g x,j x)) i b := by
  have eq₀ : (f 0,h 0)=(g 0,j 0) := by
    apply Prod.ext
    · exact h1 0 (Nat.zero_le _) Fin.elim0 (by simp [horizontalCount])
    · exact h2 0 (Nat.zero_le _) Fin.elim0 (by simp [horizontalCount])
  exact axisJet_comp_local (hf.prodMk hh) (hg.prodMk hj) hφ.contDiffAt eq₀
    (scalarPair_local hf hg hh hj h1 h2)

theorem Seed.map_smooth {N : ℕ} {S : Seed} (h : S.Smooth N) : ContDiffAt ℝ N S.map 0 := by
  have ha : ContDiffAt ℝ N (fun x : CollarPlane => S.a x.1) 0 :=
    (show ContDiffAt ℝ N S.a ((0:CollarPlane).1) from h.1).comp 0 contDiffAt_fst
  have hb : ContDiffAt ℝ N (fun x : CollarPlane => S.b x.1) 0 :=
    (show ContDiffAt ℝ N S.b ((0:CollarPlane).1) from h.2.1).comp 0 contDiffAt_fst
  have hd : ContDiffAt ℝ N (fun x : CollarPlane => S.d x.1) 0 :=
    (show ContDiffAt ℝ N S.d ((0:CollarPlane).1) from h.2.2.1).comp 0 contDiffAt_fst
  have hv : ContDiffAt ℝ N (fun x : CollarPlane => S.v x.1) 0 :=
    (show ContDiffAt ℝ N S.v ((0:CollarPlane).1) from h.2.2.2).comp 0 contDiffAt_fst
  exact ((ha.add (hd.mul contDiffAt_snd)).add ((hv.mul (contDiffAt_snd.pow 2)).div_const 2)).prodMk
    (hb.add contDiffAt_snd)

theorem Seed.centered_map {S : Seed} (h : S.Centered) : S.map 0=0 := by
  simp [Seed.map,h.1,h.2]

theorem Seed.smooth_lower {N K : ℕ} {S : Seed} (h : S.Smooth N) (hK : K ≤ N) : S.Smooth K :=
  ⟨h.1.of_le (coe_order_le hK), h.2.1.of_le (coe_order_le hK),
    h.2.2.1.of_le (coe_order_le hK),h.2.2.2.of_le (coe_order_le hK)⟩

def collarLin (S : Seed) (x : CollarPlane) : CollarPlane :=
  (deriv S.a 0*x.1+S.d 0*x.2,deriv S.b 0*x.1+x.2)

theorem Seed.linear_part {n : ℕ} {S : Seed} (h : S.Smooth (n+1)) (v : CollarPlane) :
    fderiv ℝ S.map 0 v = collarLin S v := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : 1 ≤ (↑(n+1) : WithTop ℕ∞) := by exact_mod_cast Nat.succ_pos n
  have hA := ((h.1.differentiableAt hs).hasFDerivAt).comp (0:CollarPlane) X.hasFDerivAt
  have hB := ((h.2.1.differentiableAt hs).hasFDerivAt).comp (0:CollarPlane) X.hasFDerivAt
  have hD := ((h.2.2.1.differentiableAt hs).hasFDerivAt).comp (0:CollarPlane) X.hasFDerivAt
  have hV := ((h.2.2.2.differentiableAt hs).hasFDerivAt).comp (0:CollarPlane) X.hasFDerivAt
  have hY : HasFDerivAt (fun x : CollarPlane => x.2) Y 0 := Y.hasFDerivAt
  have hYsq := hY.mul hY
  have hv := ((hA.add (hD.mul hY)).add ((hV.mul hYsq).mul_const (2:ℝ)⁻¹)).prodMk (hB.add hY)
  have hv' := congrArg (fun U : CollarPlane →L[ℝ] CollarPlane => U v) hv.fderiv
  change fderiv ℝ (fun x : CollarPlane => (S.a x.1+S.d x.1*x.2+S.v x.1*(x.2*x.2)*(2:ℝ)⁻¹,S.b x.1+x.2)) 0 v = _ at hv'
  have heq : S.map = fun x : CollarPlane =>
      (S.a x.1+S.d x.1*x.2+S.v x.1*(x.2*x.2)*(2:ℝ)⁻¹,S.b x.1+x.2) :=
    funext (fun _ => by simp [Seed.map,pow_two,div_eq_mul_inv])
  rw [heq]
  apply hv'.trans
  have he (f : ℝ → ℝ) : fderiv ℝ f 0 v.1 = v.1 * deriv f 0 := by
    nth_rw 1 [show v.1 = v.1 • (1:ℝ) by simp]
    rw [map_smul,smul_eq_mul]
    rfl
  apply Prod.ext <;> simp [collarLin,X,Y,he] <;> ring

/-- A row with at most `k` longitudinal entries only uses raw seed derivatives
through `k`, even when the row has larger total order. -/
theorem sameRaw_rows {N k : ℕ} {S T : Seed} (hS : S.Smooth N) (hT : T.Smooth N)
    (h : SameRaw k S T) :
    ∀ i ≤ N, ∀ b : Fin i → Bool, horizontalCount b ≤ k →
      iteratedFDeriv ℝ i S.map 0 (axis ∘ b) = iteratedFDeriv ℝ i T.map 0 (axis ∘ b) := by
  let As (x : CollarPlane) := S.a x.1
  let At (x : CollarPlane) := T.a x.1
  let Bs (x : CollarPlane) := S.b x.1
  let Bt (x : CollarPlane) := T.b x.1
  let Ds (x : CollarPlane) := S.d x.1
  let Dt (x : CollarPlane) := T.d x.1
  let Vs (x : CollarPlane) := S.v x.1
  let Vt (x : CollarPlane) := T.v x.1
  let Y (x : CollarPlane) := x.2
  let add (p : CollarPlane) := p.1+p.2
  let mulY (p : CollarPlane) := p.1*p.2
  let mulYY (p : CollarPlane) := p.1*p.2^2/2
  have lift (f : ℝ→ℝ) (hf : ContDiffAt ℝ N f 0) : ContDiffAt ℝ N (fun x : CollarPlane => f x.1) 0 :=
    (show ContDiffAt ℝ N f ((0:CollarPlane).1) from hf).comp 0 contDiffAt_fst
  have hsA : ContDiffAt ℝ N As 0 := lift _ hS.1
  have htA : ContDiffAt ℝ N At 0 := lift _ hT.1
  have hsB : ContDiffAt ℝ N Bs 0 := lift _ hS.2.1
  have htB : ContDiffAt ℝ N Bt 0 := lift _ hT.2.1
  have hsD : ContDiffAt ℝ N Ds 0 := lift _ hS.2.2.1
  have htD : ContDiffAt ℝ N Dt 0 := lift _ hT.2.2.1
  have hsV : ContDiffAt ℝ N Vs 0 := lift _ hS.2.2.2
  have htV : ContDiffAt ℝ N Vt 0 := lift _ hT.2.2.2
  have hY : ContDiffAt ℝ N Y 0 := contDiffAt_snd
  have hA := lift_one_variable_local hS.1 hT.1 (fun i hi => (h i hi).1)
  have hB := lift_one_variable_local hS.2.1 hT.2.1 (fun i hi => (h i hi).2.1)
  have hD := lift_one_variable_local hS.2.2.1 hT.2.2.1 (fun i hi => (h i hi).2.2.1)
  have hV := lift_one_variable_local hS.2.2.2 hT.2.2.2 (fun i hi => (h i hi).2.2.2)
  have ha : ContDiff ℝ N add := contDiff_fst.add contDiff_snd
  have hm : ContDiff ℝ N mulY := contDiff_fst.mul contDiff_snd
  have hv : ContDiff ℝ N mulYY := (contDiff_fst.mul (contDiff_snd.pow 2)).div_const 2
  have hy := local_scalar_operation hsB htB hY hY ha hB (fun _ _ _ _ => rfl)
  have hdy := local_scalar_operation hsD htD hY hY hm hD (fun _ _ _ _ => rfl)
  have hvy := local_scalar_operation hsV htV hY hY hv hV (fun _ _ _ _ => rfl)
  have hady := local_scalar_operation hsA htA (hsD.mul hY) (htD.mul hY) ha hA hdy
  have hx := local_scalar_operation (hsA.add (hsD.mul hY)) (htA.add (htD.mul hY))
    ((hsV.mul (hY.pow 2)).div_const 2) ((htV.mul (hY.pow 2)).div_const 2) ha hady hvy
  exact scalarPair_local
    ((hsA.add (hsD.mul hY)).add ((hsV.mul (hY.pow 2)).div_const 2))
    ((htA.add (htD.mul hY)).add ((htV.mul (hY.pow 2)).div_const 2))
    (hsB.add hY) (htB.add hY) hx hy

theorem truncation_preserves_retained_rows {N k : ℕ} {S T : Seed} {f : CollarPlane→ℝ}
    (hS : S.Smooth N) (hT : T.Smooth N) (hS₀ : S.Centered) (hT₀ : T.Centered)
    (hf : ContDiffAt ℝ N f 0) (h : SameRaw k S T) :
    ∀ i ≤ N, ∀ b : Fin i→Bool, horizontalCount b ≤ k →
      axisJet (f ∘ S.map) i b=axisJet (f ∘ T.map) i b := by
  have hS0 : S.map 0=0 := by simp [Seed.map,hS₀.1,hS₀.2]
  have hT0 : T.map 0=0 := by simp [Seed.map,hT₀.1,hT₀.2]
  exact axisJet_comp_local (Seed.map_smooth hS) (Seed.map_smooth hT) (hS0.symm ▸ hf) (hS0.trans hT0.symm)
    (sameRaw_rows hS hT h)

end
end PaperI.CollarNet
