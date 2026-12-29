import HXVSlotArc

/-! Extract the half-slot directly from the nonterminal d-chart allocation.
Use the stopped original label for the fixed window. -/
noncomputable section
open Set Metric RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularOriginalReadout PaperI.CorrectionMotion
open PaperI.RegularCorrectionDerivative PaperI.RegularCorrectionActualSlice

namespace PaperII.XVChart

theorem correction_omits (c : Fin 6) (v : Slice 5) :
    correctionFrame c.succAbove v c = 0 := by
  change Matrix.toLin' (fun j i => if j = c.succAbove i then 1 else 0)
      (fun i => v i) c = 0
  rw [Matrix.toLin'_apply]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro i _
  change (if c = c.succAbove i then (1 : ℝ) else 0) * v i = 0
  rw [if_neg (Fin.succAbove_ne c i).symm,zero_mul]

variable {r B : ℕ} {K L M U : ℝ}

private theorem trace_of_owner {b : Five 10} (F : Family b K M r B U)
    (i : F.Target) (l : (F.A i).Label) (x : Base 10) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 3) (hu : ‖u‖ ≤ 1/2) (hu' : u 3 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z α| ≤ 2*K) :
    ∃ σ f, DTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z) σ f ∧
      f 0 = u ∧ OnSlot F ⟨i,l⟩ x z e m σ f := by
  rcases l with ⟨⟨j,h,c⟩,code⟩
  rcases code with _ | ⟨n,_|y⟩
  · contradiction
  · contradiction
  · have hy : y = e := Option.some.inj he
    subst y
    rcases c with l|⟨t,d⟩
    · have hn : (some (n,some e) : ShellAssembly.Code) = none := ho.2.2.2
      contradiction
    obtain ⟨p,w,hc⟩ := sample_gap F hK i x z u hu j h t d n e m ho
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ht,h0,t,d,n,u,p,w,ψ,rfl,rfl,ho,hc,hu',h0,hψ⟩

variable {F : ∀ b : Five 10, Family b K M r B U}

theorem selected_d_slot (A : Universal F L) (S : AugmentedState 10) (z : Gp)
    (b : Five 10) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 3)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f, DTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnSlot (F b) l (augmentedStateCoordinates 10 S) z e m σ f ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  let x := input S z
  have hd := A.legal _ x (A.valid_mode _ _ _ hx)
  have hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x.1).1 z α| ≤ 2*K := by
    intro α
    exact (coord_le (current x) (.inl α)).trans
      (((augmentedTranslationStopped_iff_orbit _ _).mp hd.2.1.1).1.trans (by linarith))
  obtain ⟨hu,ho⟩ := hx
  let u := correctionFrame b.1.index.succAbove ((A.Q b).u i ⟨x,hu⟩).val
  have hu' : u 3 = 0 := by
    have hz := correction_omits b.1.index ((A.Q b).u i ⟨x,hu⟩).val
    change u b.1.index = 0 at hz
    rw [hb] at hz
    exact hz
  have hub : ‖u‖ ≤ (2*K)⁻¹ := by
    have h0 : 0 < K := zero_lt_one.trans_le hK
    have h1 : ‖((A.Q b).u i ⟨x,hu⟩).val‖ ≤ radius K (F b).C :=
      mem_closedBall_zero_iff.mp ((A.Q b).u i ⟨x,hu⟩).property
    have h2 : 1 ≤ (F b).C*K+1 := le_add_of_nonneg_left (mul_nonneg (F b).good.1 h0.le)
    exact (correction_norm _ Fin.succAbove_right_injective).trans
      (h1.trans ((min_le_right _ _).trans (div_le_self (by positivity) h2)))
  have hun := hub.trans (inv_anti₀ (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2*K))
  rw [← one_div] at hun
  change Sum.elim (augmentedStateCoordinates 10 (GlobalChart.state x))
    (originalUpperAffineComp x.2 u) ∈ ((F b).A i).owner l at ho
  simp only [GlobalChart.state,LinearEquiv.apply_symm_apply] at ho
  obtain ⟨σ,f,ht,h0,hs⟩ := trace_of_owner (F b) i l x.1 z u e m hK hb hun hu' ho he hf
  refine ⟨σ,f,?_,hs,hu,h0,h0 ▸ hub⟩
  simpa only [x,input,LinearEquiv.symm_apply_apply] using ht

theorem actual_d_slot (A : Universal F L) (S : AugmentedState 10) (z : Gp)
    (b : Five 10) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 3)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f, DTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnSlot (F b) l (augmentedStateCoordinates 10 S) z e m σ f := by
  obtain ⟨σ,f,ht,hs,_⟩ := selected_d_slot A S z b l e m hK hb hx he
  exact ⟨σ,f,ht,hs⟩

#print axioms correction_omits
#print axioms selected_d_slot
#print axioms actual_d_slot
#print axioms trace_of_owner
end PaperII.XVChart
