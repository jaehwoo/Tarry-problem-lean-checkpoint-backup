import YSFull

/-! The branch, prepared suprema and signed clock are fixed before
choosing the comparison step. All spacings in the stated range are
permitted on the same prepared interval. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 4}

theorem OnJetSlot.comparison (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B) :
    let A := F.A l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    let H := (2:ℝ)^e
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    1+U ≤ C*|G 1| →
    ∃ t y p, GlobalChart.Sampled F l.1 x z j h t e m (f 0) y p ∧
      let I := Icc (min y p) (max y p)
      let R := max 1 (gaugeSpan A j h x e I 0)
      let V := max 1 (gaugeSpan A j h x e I 3)
      let W := gaugeSpan A j h x e I 5
      let u := exactSize A j h x e I
      R*V/H ≤ B → B^9 ≤ V*W/H →
      ∃ a θ, Branch B (u*W) a θ ∧ 0 < θ ∧
        ∀ d : ℝ, d ≤ θ*H → θ*H ≤ C*d →
        ∃ X Y Z, Axes B θ W u (σ*d) (G 1) (G 5) v a X Y Z ∧
          ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
            ‖normalized A j h x f ψ d X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro A j h H G v hb
  obtain ⟨t,_,_,u,y,p,_,_,_,hm,hj,_,h0,_,_,hψ⟩ := hs
  refine ⟨t,y,p,h0.symm ▸ hm,?_⟩
  intro I R V W n hR hσ
  have hH : 0 < H := by unfold H; positivity
  have hC : 0 < C := zero_lt_one.trans_le k.size
  have h0' := (hψ 0 ⟨le_rfl,by positivity⟩).1
  have hβ (s : ℝ) (hs : s ∈ I) : 1 ≤ C*|gaugeRate A j h x s 1| := by
    have hy : |G 1| ≤ U*|gaugeRate A j h x s 1| :=
      hj.toY.gauge_bound _ h0' _ hs 1 (.inr (.inl rfl))
    have hh := hb.trans (mul_le_mul_of_nonneg_left hy hC.le)
    by_contra! ho
    linarith only [hh,mul_le_mul_of_nonneg_left ho.le k.width]
  obtain ⟨a,θ,ha⟩ := branch_exists B (n*W)
  have hθ := (ha.step k.enough).1
  refine ⟨a,θ,ha,hθ,?_⟩
  intro d hd hd'
  have hd0 := pos_of_mul_pos_right ((mul_pos hθ hH).trans_le hd') hC.le
  have hsign : |σ*d| = d := by
    rw [abs_mul,abs_of_pos hd0,← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one,one_mul]
  have slot := rescale_signed F l.1 x j h t z u e m y p σ d f ψ
    hd0 (step_short ha k.enough hH hd) hm hψ
  exact hj.full_comparison hm.2.2.2.2.1 slot hc hr k hβ hR hσ ha
    (hsign.le.trans hd) (hsign.symm ▸ hd')

#print axioms OnJetSlot.comparison
end PaperII.YChart.Swap

