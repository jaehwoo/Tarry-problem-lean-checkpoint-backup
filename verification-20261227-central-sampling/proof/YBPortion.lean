import YBActual
import YAnchored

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

private theorem move_size {u : Gp} {τ : ℝ} (hL : 2 ≤ L) (hR : L^5 ≤ R)
    (hu : ‖u‖ ≤ 1/2) (ht : |τ| ≤ L) : ‖move u τ‖ ≤ R := by
  have h : 1+L ≤ R := by
    have h2 : L^2 ≤ L^5 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have h0 (k : Fin 6) : |u k| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans (hu.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have hz (k : Fin 6) := (h0 k).trans (show 1 ≤ R by linarith only [h,hL])
  rw [move_eq]
  apply (pi_norm_le_iff_of_nonneg (by linarith only [h,hL] : 0 ≤ R)).mpr
  intro k
  rw [Real.norm_eq_abs]
  fin_cases k
  · exact (abs_add_le _ _).trans ((add_le_add (h0 0) ht).trans h)
  · exact hz 1
  · exact hz 2
  · exact hz 3
  · exact hz 4
  · exact hz 5

theorem OnJetSlot.portion (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hD : 0 ≤ D) (hc : ComparisonBound 4 r K D C L) (hR : L^5 ≤ R)
    (hs₀ : 0 < s) (hlen : s*4 ≤ ((2:ℝ)^e)/2) (hsmall : 8*|σ*s| *D^2 ≤ δ*(2:ℝ)^e) :
    let p := gaugeRate (F.A l.1) l.2.1.1 l.2.1.2.1 x (ψ 0)
    Portion p f s (σ*s) R δ ∧ ∀ i, |p i| ≤ R := by
  refine ⟨?_,(hs.toY.path_input ht hb hr hK hD hc hR).2⟩
  obtain ⟨t,_,u,p,q,_,hm,hj,_,_,hv⟩ := hs.velocity hs₀ hlen
  let A := F.A l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let a := fun y => slotRate A j h x (ψ (s*y))
  let g := fun y => gaugeRate A j h x (ψ (s*y))
  let X := fun y => f (s*y)
  let τ := fun y => a y 2
  have hV : 2 ≤ L := by linarith only [hc.pivot,hK]
  have hvb : L ≤ R := by
    have h' := pow_le_pow_right₀ (by linarith : 1 ≤ L) (show 1 ≤ 5 by decide)
    rw [pow_one] at h'
    exact h'.trans hR
  have hab (y : ℝ) (hy : y ∈ Icc 0 4) (i : Fin 6) : |a y i| ≤ L :=
    (signed_rate_bound hm.2.2.2.2.1 hK _ (hv.member y hy) i).trans (hc.speed b)
  have h0 : ‖X 0‖ ≤ 1/2 := by simpa only [X,mul_zero] using ht.initial
  have h00 := hab 0 ⟨le_rfl,by norm_num⟩
  refine ⟨yPath A j h x f ψ s,g,τ,move (X 0) (τ 0),based_zero X τ,
    move_size hV hR h0 (h00 2),by simp only [X,mul_zero],?_⟩
  intro y hy
  have hrel := hj.toY.freeze hv hr hsmall y hy
  refine ⟨scaled_body hv hb y hy,rfl,rfl,hrel,
    (hab y hy 2).trans hvb,?_,(recover X τ y).symm⟩
  apply change_bound
  rw [abs_neg]
  exact (hab y hy 2).trans hvb

#print axioms move_size
#print axioms OnJetSlot.portion
end PaperII.YChart.Swap
