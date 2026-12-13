import PaperILean.CommonNullLiteralNarrowRoute
import PaperILean.CommonNullActualSlotReadout

/-! Construct the fixed-width narrow input from the original band. The
only extension is to the two endpoints, outside the open physical patch. -/

namespace PaperI.CommonNullAssignment

open Set Filter
open scoped Topology ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.ShortProjectionCaps

noncomputable section

theorem literal_narrow_corridor_inputs {C E A : Set Plane} {d v : Plane → ℝ}
    {P δ M τ ws c CP T cR : ℝ} {scalePow ratePow widthPow Cf : ℕ} {frame : Plane → Fin 6 → ℝ}
    (W : ActualBandedCorridor C E d ws c CP τ T (P^ratePow)) (hRoute : W.index=.small .low)
    (hP : 2≤P) (hScale : P^scalePow≤τ) (hLong : τ≤W.b-W.a) (hw : ws≤τ)
    (hM : τ+3≤M) (hδ : δ≤1) (hcR : 0<cR) (hcR₁ : cR≤1/4) (hcRInv : cR⁻¹≤P^widthPow)
    (hT : 2≤T) (hSize : ∀ p∈E,|p.1|+|p.2|+|d p|≤T)
    (hC : C⊆A) (hSlope : ContinuousOn d E)
    (box : ∀ p∈A,CertifiedBox P δ M ratePow Cf E d v frame p) :
    let Γ := corridorMid W.left W.right
    let C' := graphCorridor W.a W.b (narrowLeft Γ τ) (narrowRight Γ τ)
    CellData P τ W.a W.b τ (1/2) cR T scalePow ratePow widthPow
      (narrowLeft Γ τ) (narrowRight Γ τ) C' E d ∧ C⊆C' := by
  intro Γ C'
  have hP₁ : 1≤P^scalePow := one_le_pow₀ (by linarith)
  have hτ : 1≤τ := hP₁.trans hScale
  have hWidth : τ/P^scalePow≤τ := div_le_self (by linarith) hP₁
  have hΓ : ContinuousOn Γ (Icc W.a W.b) :=
    (W.geometry.left_cont.add W.geometry.right_cont).div_const 2
  have hDiff (z : ℝ) (hz : z∈Ioo W.a W.b) : DifferentiableAt ℝ Γ z :=
    (((W.geometry.left_deriv z hz).add (W.geometry.right_deriv z hz)).div_const 2).differentiableAt
  have hα (z : ℝ) (hz : z∈Ioo W.a W.b) : |transverseResidual Γ d z|≤1 := by
    have h := W.exact_band z hz
    rw [hRoute] at h
    exact h.2
  have hSeed : graphArc W.a W.b Γ⊆A := by
    intro q hq
    apply hC
    rw [W.represented]
    refine ⟨hq.1,?_⟩
    have hy : q.1=Γ q.2 := hq.2
    have h := W.geometry.sides_lt q.2 hq.1
    change W.left q.2<q.1 ∧ q.1<W.right q.2
    rw [hy]
    change W.left q.2 < (W.left q.2+W.right q.2)/2 ∧ (W.left q.2+W.right q.2)/2<W.right q.2
    exact ⟨by linarith,by linarith⟩
  obtain ⟨X,_⟩ := actual_open_seed_gives_narrow_cell hP hScale hLong hWidth le_rfl hM hδ hcR hcR₁ hcRInv
    hT hSize hΓ hDiff hα hSlope hSeed box
  refine ⟨X,?_⟩
  intro q hq
  rw [W.represented] at hq
  have h := W.exact_band q.2 hq.1
  rw [hRoute] at h
  have hW : (W.right q.2-W.left q.2)/2≤τ := h.1.trans hw
  refine ⟨hq.1,?_⟩
  change (W.left q.2+W.right q.2)/2-τ<q.1 ∧ q.1<(W.left q.2+W.right q.2)/2+τ
  exact ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩

theorem literal_narrow_arc_inputs {A E : Set Plane} {d v : Plane → ℝ} {Γ : ℝ → ℝ}
    {a b P δ M τ T cR : ℝ} {scalePow ratePow widthPow Cf : ℕ} {frame : Plane → Fin 6 → ℝ}
    (hP : 2≤P) (hScale : P^scalePow≤τ) (hLong : τ≤b-a)
    (hM : τ+3≤M) (hδ : δ≤1) (hcR : 0<cR) (hcR₁ : cR≤1/4) (hcRInv : cR⁻¹≤P^widthPow)
    (hT : 2≤T) (hSize : ∀ p∈E,|p.1|+|p.2|+|d p|≤T)
    (hΓ : AnalyticOnNhd ℝ Γ (Ioo a b)) (hSign : OneDerivativeSign Γ (Ioo a b))
    (hBound : ∀ z∈Ioo a b,|Γ z|≤T) (hα : ∀ z∈Ioo a b,|transverseResidual Γ d z|≤1)
    (hSeed : graphArc a b Γ⊆A) (hSlope : ContinuousOn d E)
    (box : ∀ p∈A,CertifiedBox P δ M ratePow Cf E d v frame p) :
    ∃ ext : ℝ → ℝ, EqOn ext Γ (Ioo a b) ∧
      let C := graphCorridor a b (narrowLeft ext τ) (narrowRight ext τ)
      CellData P τ a b τ (1/2) cR T scalePow ratePow widthPow
        (narrowLeft ext τ) (narrowRight ext τ) C E d ∧ graphArc a b Γ⊆C := by
  have hP₁ : 1≤P^scalePow := one_le_pow₀ (by linarith)
  have hτ : 1≤τ := hP₁.trans hScale
  have hab : a<b := by linarith
  obtain ⟨C⟩ := analyticClosedSide hab hΓ hSign hBound
  have hEq : EqOn C.extend Γ (Ioo a b) := fun z hz => C.agrees hz
  have hArc : graphArc a b C.extend⊆A := by
    rintro ⟨y,z⟩ ⟨hz,hy⟩
    exact hSeed ⟨hz,hy.trans (hEq hz)⟩
  have hDiff (z : ℝ) (hz : z∈Ioo a b) : DifferentiableAt ℝ C.extend z :=
    (C.derivative z hz).differentiableAt
  have ha (z : ℝ) (hz : z∈Ioo a b) : |transverseResidual C.extend d z|≤1 := by
    have he : C.extend =ᶠ[𝓝 z] Γ := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) hEq
    simpa only [transverseResidual,he.deriv_eq,hEq hz] using hα z hz
  obtain ⟨X,_⟩ := actual_open_seed_gives_narrow_cell hP hScale hLong
    (div_le_self (by linarith : 0≤τ) hP₁) le_rfl hM hδ hcR hcR₁ hcRInv hT hSize
    C.continuous hDiff ha hSlope hArc box
  refine ⟨C.extend,hEq,X,?_⟩
  rintro ⟨y,z⟩ ⟨hz,hy⟩
  change y=Γ z at hy
  refine ⟨hz,?_⟩
  change C.extend z-τ<y ∧ y<C.extend z+τ
  rw [hEq hz,hy]
  exact ⟨by linarith,by linarith⟩

end

end PaperI.CommonNullAssignment
