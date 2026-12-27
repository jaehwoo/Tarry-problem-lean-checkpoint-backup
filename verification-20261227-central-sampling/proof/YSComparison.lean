import YSNormalized

/-! II1030–1038. Compare every row of the complete transformed path
with its model on a scaled portion of the actual prepared interval.
The assumptions are the stopped data, conditioning inequalities, the
two product tests and the prescribed comparison fraction. -/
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

variable {B C θ a : ℝ}

def Branch (B x a θ : ℝ) :=
  (a = 1 ∧ θ = thetaQ B ∧ cutoff B ≤ x) ∨ (a = 0 ∧ θ = thetaR B ∧ x ≤ cutoff B)

theorem branch_exists (B x : ℝ) : ∃ a θ, Branch B x a θ := by
  rcases le_total (cutoff B) x with h|h
  · exact ⟨1,thetaQ B,.inl ⟨rfl,rfl,h⟩⟩
  · exact ⟨0,thetaR B,.inr ⟨rfl,rfl,h⟩⟩

theorem Branch.step {u : ℝ} (ha : Branch B u a θ) (hB : 256 ≤ B) :
    0 < θ ∧ θ ≤ thetaQ B := by
  have h : 8 ≤ B := by linarith
  rcases ha with ⟨_,rfl,hx⟩|⟨_,rfl,hx⟩
  · exact ⟨(order_Q h hx).1,le_rfl⟩
  · exact ⟨(order_R h hx).1,(order_R h hx).2.1⟩

structure Conditioning (b : Five 4) (K U C B : ℝ) : Prop where
  speed : 1 ≤ K
  width : 0 ≤ U
  size : 1 ≤ C
  lower : U ≤ C
  fourth : U^4 ≤ C
  anchor : let D := 1+5*(Wbound 4 b.1 K)^2
           D+D^2 ≤ C
  step : 8*U^2 ≤ B^2
  compare : C^3 ≤ B
  coefficient : 4*C^6 ≤ B
  enough : 256 ≤ B

theorem AllJets.full_comparison (hj : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hc : b.1.index = 4) (hr : 1 ≤ r) (k : Conditioning b K U C B)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let m := exactSize A j h x e I
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    let w := σ*δ
    R*V/H ≤ B → B^9 ≤ V*W/H → Branch B (m*W) a θ → |w| ≤ θ*H → θ*H ≤ C*|w| →
    ∃ X Y Z, Axes B θ W m w (G 1) (G 5) v a X Y Z ∧
      ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
        ‖Swap.normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro H R V W m G v w hR hσ ha hw hw'
  have hH : 0 < H := by unfold H;positivity
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) k.enough
  have hC : 0 < C := zero_lt_one.trans_le k.size
  have hVW := (le_div_iff₀ hH).mp hσ
  have hW : 0 < W := pos_of_mul_pos_right
    ((by positivity : 0 < B^9*H).trans_le hVW) hV.le
  have h0 : ψ 0 ∈ I := by simpa using S.member 0 ⟨le_rfl,by norm_num⟩
  have hn (y : ℝ) (hy : y ∈ I) : gaugeRate A j h x y 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb y hy)) hC.le)
  obtain ⟨ht,ht'⟩ := ha.step k.enough
  have hw0 := abs_pos.mp (pos_of_mul_pos_right ((mul_pos ht hH).trans_le hw') hC.le)
  have hb0 : |G 1| ≤ C := (beta_upper hest k.speed _ h0).trans k.anchor
  have hg := hj.toY.gauge_span k.lower _ h0 5 (.inr (.inr (.inr rfl)))
  have hv := hj.exact_span k.width k.fourth hn _ h0
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ H*|v|).trans hv.lo
  have hs : 1+5*(Wbound 4 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have hm : m ≤ B*(V/H)*(1+R*V/H) := by
    have h1 := hj.displacement hest hr k.size k.width k.lower ⟨_,h0⟩ k.speed hs hb
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      k.coefficient (by positivity)) (by positivity))
  have hCB : C ≤ B := (le_self_pow₀ k.size (by norm_num)).trans k.compare
  obtain ⟨X,axes⟩ := build_axes (by linarith [k.enough] : 8 ≤ B) hW ht hw0
    (anchored k.size k.compare hH ht hw hw' hb0 (hb _ h0) hg)
    (anchored k.size k.compare hH ht hw hw' hb0 (hb _ h0) hv) ha
  exact ⟨X,_,_,axes,hj.normalized S hc hr k.size k.enough hCB k.lower k.step ht ht'
    hw hb hW hR hσ hm0 hm _ _ _ axes⟩

#print axioms branch_exists
#print axioms Branch.step
#print axioms AllJets.full_comparison
end PaperII.YChart.Swap

