import YSAllErrors
import YSSpan

/-! I1641–1665, II1031–1038. Apply the comparison to the actual swap
path on the same prepared slot. The rate, jet and axis bounds enter
before the path estimate and no propagator estimate is a hypothesis. -/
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

theorem freeze_cost (hB : 256 ≤ B) (hu : 8*U^2 ≤ B^2)
    (ht : θ ≤ thetaQ B) (hw : |σ*δ| ≤ θ*(2:ℝ)^e) :
    8*|σ*δ| *U^2 ≤ 1/B^7*(2:ℝ)^e := by
  have hb : 0 < B := by linarith
  have hw' := hw.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  calc
    _ = |σ*δ| *(8*U^2) := by ring
    _ ≤ thetaQ B*(2:ℝ)^e*B^2 := mul_le_mul hw' hu (by positivity)
      (by unfold thetaQ; positivity)
    _ = _ := by unfold thetaQ;field_simp;ring

theorem beta_upper (hest : SlotEstimate A j h t x r U e I)
    (hK : 1 ≤ K) (y : ℝ) (hy : y ∈ I) :
    let D := 1+5*(Wbound 4 b.1 K)^2
    |gaugeRate A j h x y 1| ≤ D+D^2 := by
  intro D
  let s := slotRate A j h x y
  have hs : ∀ i, |s i| ≤ D := PaperII.DChart.signed_rate_bound hest hK y hy
  change |s 1-s 2*s 3| ≤ _
  exact (abs_sub _ _).trans (add_le_add (hs 1) ((pairs (hs 2) (hs 3)).trans_eq (by ring)))

theorem AllJets.normalized (hj : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hB : 256 ≤ B) (hCB : C ≤ B) (hU : U ≤ C) (hu : 8*U^2 ≤ B^2)
    (ht : 0 < θ) (ht' : θ ≤ thetaQ B)
    (hw : |σ*δ| ≤ θ*(2:ℝ)^e)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let m := exactSize A j h x e I
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    0 < W → R*V/H ≤ B → B^9 ≤ V*W/H → 0 ≤ m → m ≤ B*(V/H)*(1+R*V/H) →
    ∀ X Y Z, Axes B θ W m (σ*δ) (G 1) (G 5) v a X Y Z →
    ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
      ‖Swap.normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro H R V W m G v hW hR hσ hm0 hm X Y Z axes p s hs
  have hp : 0 < B := by linarith
  have h0 : ψ 0 ∈ I := by
    simpa using S.member 0 ⟨le_rfl,by norm_num⟩
  have hn (y : ℝ) (hy : y ∈ I) : gaugeRate A j h x y 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb y hy)) (by linarith))
  have hsmall := freeze_cost hB hu ht' hw
  refine compared_actual S hc axes.nonzero.1 axes.nonzero.2.1 axes.nonzero.2.2
    axes.model (by positivity) (small hB).2.2 ?_ p s hs
  intro y hy
  have hmem := S.member y hy
  refine ⟨hn _ hmem,axes.error hB (by positivity)
    (zero_le_one.trans (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
    hW ht ht' hw ?_ ?_ ?_ hm0 hm hR hσ (hj.toY.freeze S hr hsmall y hy 1)
    (hj.toY.freeze S hr hsmall y hy 5) (hj.frozen_u S hr hsmall (small hB).1 (hn _ h0) y hy)⟩
  · exact (hj.toY.gauge_span hU _ hmem 0 (.inl rfl)).lo.trans (le_max_right _ _)
  · exact (hj.toY.gauge_span hU _ hmem 3 (.inr (.inr (.inl rfl)))).lo.trans (le_max_right _ _)
  · exact (hb _ hmem).trans (mul_le_mul_of_nonneg_right hCB (abs_nonneg _))

#print axioms freeze_cost
#print axioms beta_upper
#print axioms AllJets.normalized
end PaperII.YChart.Swap

