import YBPortion

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel signed_rate_bound)
open PaperII.AChart (Model)
open PaperII.AChart.Triangular
namespace PaperII.YChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 4}
    {C : Five 4 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 4} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 4}

theorem OnJetSlot.b_samples (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hD : 0 ≤ D) (hc : ComparisonBound 4 r K D C L) (hR : L^5 ≤ R) (h8 : 8 ≤ R)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hs₀ : 0 < s) (h4 : s*4 ≤ ((2:ℝ)^e)/2)
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24) (hsmall : 8*|σ*s| *D^2 ≤ δ*(2:ℝ)^e) :
    let G := F.A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    let p := gaugeRate G j i x (ψ 0)
    let A := f 0 0 + slotRate G j i x (ψ 0) 2
    let B := p 1+A*p 3
    let H := (2:ℝ)^e
    H*|p 0| ≤ U → H*|p 3| ≤ V → H*|p 5| ≤ W →
    B ≠ 0 → |A*p 3| ≤ |B|/2 → |σ*s| * |p 0| * |p 3| ≤ ε/2^24 * |B| →
      ∃ T : ℕ → ℝ, TimeGrid ε T ∧ (∀ k : ℕ, k ≤ 3 →
        f (s*T k) 1 = f 0 1+σ*s*B*k) ∧
        let h := picked .Md f s T
        Window K J h ∧ h 0 = 0 ∧
        ∀ j : Fin 3, Inside H U V W (R^10) (h j.succ) ∧
          |h j.succ 1-σ*s*B*((j.val:ℝ)+1)| ≤ 1/2 := by
  intro G j i p A B H hu hv hw hn ha hshort
  have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
  have hω : |σ*s| = s := by rw [abs_mul,hσ,one_mul,abs_of_pos hs₀]
  have hnz : σ*s ≠ 0 := abs_pos.mp (hs₀.trans_eq hω.symm)
  obtain ⟨T,hT,hb'⟩ := hs.b_levels hb hr hs₀ h4 hnz hε h1 hδ he hsmall hn ha hshort
  obtain ⟨hp,hR'⟩ := hs.portion ht hb hr hK hD hc hR hs₀ h4 hsmall
  have hH : 1 ≤ H := one_le_pow₀ (by norm_num)
  have hlen : |σ*s| ≤ H := by
    change s*4 ≤ H/2 at h4
    linarith only [hs₀,h4,hω]
  obtain ⟨g,r,l',_,_,hg⟩ := hp.anchored h8 hH hU hV hW (by linarith only [he,h1])
    hlen hu (hR' 1) hv hw
  refine ⟨T,hT,hb',picked_window .Md ht hs₀ h4 hT,rfl,?_⟩
  intro k
  have hk : k.val+1 ≤ 3 := by omega
  refine ⟨(hg _ (hT.2 _ hk).1).2.1,?_⟩
  change |f (s*T (k.val+1)) 1-σ*s*B*((k.val:ℝ)+1)| ≤ 1/2
  rw [hb' _ hk,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f 0) 1).trans ht.initial

#print axioms OnJetSlot.b_samples
end PaperII.YChart.Swap
