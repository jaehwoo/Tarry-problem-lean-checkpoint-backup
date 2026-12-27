import YSFreeze

/-! The exact supremum, including the zero case, is comparable to
its anchor value without any significance assumption on the numerator. -/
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

theorem span_ratio {C v β a b : ℝ} (hC : 0 ≤ C)
    (hb : b ≠ 0) (hβ : β ≠ 0)
    (h1 : |a| ≤ C*|v|) (h2 : |b| ≤ C*|β|) :
    |a/β^3| ≤ C^4*|v/b^3| := by
  rw [abs_div,abs_div,abs_pow,abs_pow,← mul_div_assoc,
    div_le_div_iff₀ (pow_pos (abs_pos.mpr hβ) _) (pow_pos (abs_pos.mpr hb) _)]
  exact (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 _) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem AllJets.exact_span (hj : AllJets A j h x r U e I)
    {C : ℝ} (hU : 0 ≤ U) (hc : U^4 ≤ C)
    (hb : ∀ y ∈ I, gaugeRate A j h x y 1 ≠ 0) (p : ℝ) (hp : p ∈ I) :
    Span C ((2:ℝ)^e) (uRate A j h x p) (exactSize A j h x e I) := by
  let g := fun s => uRate A j h x s
  let S := (fun s => |g s|) '' I
  have hu : C*|g p| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    apply span_ratio hU (hb _ hp) (hb _ hs) _ (hj.toY.gauge_bound _ hp _ hs 1 (.inr (.inl rfl)))
    simpa only [pow_zero,one_mul] using hj.joint 9 p hp 0 (Nat.zero_le _) s hs
  have hm : |g p| ∈ S := ⟨p,hp,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) (by positivity),?_⟩
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) (by positivity)

#print axioms span_ratio
#print axioms AllJets.exact_span
end PaperII.YChart.Swap

