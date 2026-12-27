import YSDisplacement

/-! I1635–1638. Relative freezing of the full quotient. The numerator
may vanish. Only the significant signed β occurs in the denominator. -/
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

private theorem slot_rel (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (w : RosterExpr 4)
    (hw : ∀ s ∈ I, w.legal ((A.F j).C.sectionMap h) b.1.index (pack x s))
    (hj : ∀ y ∈ I, ∀ s ∈ I, |(A.F j).val h x (jet w 1) s| ≤
      (2*U/2^e)^1 * (U * |(A.F j).val h x w y|))
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    Rel ε ((A.F j).val h x w (ψ (δ*y))) ((A.F j).val h x w (ψ 0)) := by
  let g := fun s => (A.F j).val h x w (ψ (δ*s))
  let d := fun s => (A.F j).val h x (jet w 1) (ψ (δ*s))
  have hd (s : ℝ) (hs : s ∈ Icc 0 4) : HasDerivWithinAt g (σ*δ * d s) (Icc 0 4) s :=
    S.step s hs w (hw _ (S.member s hs)) 0
  have hb (s : ℝ) (hs : s ∈ Icc 0 4) : |d s| ≤ (2*U/2^e) * (U * |g 0|) := by
    simpa only [pow_one] using hj _ (S.member 0 ⟨le_rfl,by norm_num⟩) _ (S.member s hs)
  simpa only [g,mul_zero] using rel_of_jet hd hb hsmall (by positivity) y hy

theorem AllJets.joint_rel (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hr : 1 ≤ r) (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 10) :
    Rel ε ((A.F j).val h x (PaperII.YChart.Swap.joint 4 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.YChart.Swap.joint 4 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.YChart.Swap.joint 4 v)
    (fun s hs => joint_legal (A.F j) h (A.T j h) t x s (S.gap hs) v)
    (fun a ha => H.joint v a ha 1 hr) y hy



theorem cube_error {a b : ℝ} (ha : Rel ε a b) (hε : 0 ≤ ε) (he : ε ≤ 1/2) :
    |a^3-b^3| ≤ 7*ε*|b|^3 := by
  have h := ha.bound (by linarith)
  have hh : |a^2+a*b+b^2| ≤ 7*|b|^2 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_pow,abs_mul,abs_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg a) h 2
    nlinarith only [hh,mul_le_mul_of_nonneg_right h (abs_nonneg b)]
  rw [show a^3-b^3 = (a-b)*(a^2+a*b+b^2) by ring,abs_mul]
  exact (mul_le_mul ha hh (abs_nonneg _) (by positivity : 0 ≤ ε*|b|)).trans_eq (by ring)

theorem quotient_error {a b u v : ℝ} (ha : Rel ε a b) (hu : Rel ε u v)
    (hε : 0 ≤ ε) (he : ε ≤ 1/2) (hb : b ≠ 0) :
    Rel (64*ε) (u/a^3) (v/b^3) := by
  have hl : |b| ≤ 2*|a| := by
    have h' := (abs_sub_abs_le_abs_sub b a).trans
      ((abs_sub_comm b a).le.trans (show |a-b| ≤ ε*|b| from ha))
    linarith only [h',mul_le_mul_of_nonneg_right he (abs_nonneg b)]
  have hp := abs_pos.mpr hb
  have hq : 0 < |a| := by linarith
  have hne := abs_pos.mp hq
  let y := v/b^3
  have ve : v = y*b^3 := (div_mul_cancel₀ _ (pow_ne_zero _ hb)).symm
  have ye : |v| = |y| * |b|^3 := by rw [ve,abs_mul,abs_pow]
  change |u/a^3-y| ≤ 64*ε*|y|
  apply le_of_mul_le_mul_right _ (pow_pos hq 3)
  calc
    _ = |(u-v)-y*(a^3-b^3)| := by
      rw [← abs_pow,← abs_mul,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hne),ve]
      ring_nf
    _ ≤ |u-v| + |y| * |a^3-b^3| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ ε*|v| + |y| * (7*ε*|b|^3) :=
      add_le_add hu (mul_le_mul_of_nonneg_left (cube_error ha hε he) (abs_nonneg _))
    _ = 8*ε*|y| * |b|^3 := by rw [ye];ring
    _ ≤ 8*ε*|y| * (2*|a|)^3 := by gcongr
    _ = _ := by ring

theorem AllJets.frozen_u (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (he : ε ≤ 1/2)
    (hb : gaugeRate A j h x (ψ 0) 1 ≠ 0)
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    Rel (64*ε) (uRate A j h x (ψ (δ*y))) (uRate A j h x (ψ 0)) := by
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ 8*|σ*δ| * U^2).trans hsmall) (by positivity)
  exact quotient_error (H.toY.freeze S hr hsmall y hy 1)
    (H.joint_rel S hr hsmall y hy 9) hε he hb

#print axioms slot_rel
#print axioms AllJets.joint_rel
#print axioms cube_error
#print axioms quotient_error
#print axioms AllJets.frozen_u
end PaperII.YChart.Swap

