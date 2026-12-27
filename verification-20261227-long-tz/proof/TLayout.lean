import TFit

/-! II904–945. The short regimes use shared shears. In the long
parabolic regime the ordered cost includes the loss (B^29)^2. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

theorem branch_layout (n : ℕ) :
    ∃ t : ℝ, ∀ (q : Branch) {P B H U v r : ℝ},
      2 ≤ P → 8 ≤ B → B = P^n → B ≤ H → q.Allowed H (B^29) U v r →
      (q = .terminal → 1 ≤ r) → (q = .shortP → 1 ≤ v) → (q = .shortP → U ≤ B^40*v) →
      0 < q.R H U v r ∧ 0 < q.V H U v r ∧ 0 < q.W H U v r ∧
      q.R H U v r*q.W H U v r ≤ B^40*H*q.V H U v r ∧
      ∃ Dbox, Layout P t (B^20000) (100*(B^40)^3) (q.N H U v r) (q.Q H U v r) Dbox ∧
        ∀ q' x, Rect (q.R H U v r) (q.V H U v r) (q.W H U v r) H
          (100*(B^40)^3) q' x → Dbox q' x := by
  obtain ⟨t,ht⟩ := net_bounds n
  refine ⟨t,?_⟩
  intro q P B H U v r _ hB hP hH ha hterm hshort hcap
  have hb := ht hB hP
  have h1 := hb.scale
  have hh := h1.trans hH
  have hh' := zero_lt_one.trans_le hh
  have hu := ha.one
  have hu' := zero_lt_one.trans_le hu
  have h29 := one_le_pow₀ (n:=29) h1
  have h40 := one_le_pow₀ (n:=40) h1
  have h2940 := pow_le_pow_right₀ h1 (by decide : 29 ≤ 40)
  have hw := h2940.trans hb.width
  have hw1 := h29.trans hw
  have hreg := ha.regime
  have hlong (hl : H/B^29 ≤ U) := ordered_regimes hh h29 hl ha.U_cap
  have hcost (L : ℝ) (hL : 0 ≤ L) : L ≤ (B^29)^2*L :=
    le_mul_of_one_le_left hL (one_le_pow₀ h29)
  change NetFit P t B (100*(B^40)^3) H (q.R H U v r) (q.V H U v r)
    (q.W H U v r) (q.N H U v r) (q.Q H U v r)
  cases q <;> simp only [Branch.R,Branch.V,Branch.W,Branch.N,Branch.Q]
  · simpa only [one_pow,mul_one,div_one] using fit_slice hb hh
      (le_refl 1) (le_refl 1) (by rw [mul_one]; exact h40)
      (one_le_mul_of_one_le_of_one_le hw1 hh)
  · have hhU := hreg.2.1.trans (mul_le_mul_of_nonneg_right hw hh'.le)
    simpa only [mul_div_cancel_right₀ (H^2) hu'.ne',
      show H^2*U^2*U = H^2*U^3 by ring] using
      fit_slice hb hh hu hu (le_mul_of_one_le_left hu'.le h40) hhU
  · obtain ⟨hhu,huu,_⟩ := hlong hreg.2.1
    refine fit_ordered hb hh hu (X:=H*U) (by positivity) rfl rfl huu hhu ?_
    rw [ordered_long_cubic hh']
    exact hcost _ (by positivity)
  · have hv := hreg.2.1
    have huv := hreg.2.2
    refine fit_slice hb hh hv hu
      (huv.trans (mul_le_mul_of_nonneg_right h2940 ha.v_nonneg)) ?_
    refine (huv.trans (mul_le_mul_of_nonneg_left ha.v_cap (by positivity))).trans ?_
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hb.large hh'.le
  · exact fit_slice hb hh (hshort rfl) hu (hcap rfl)
      (hreg.2.trans (mul_le_mul_of_nonneg_right hw hh'.le))
  · obtain ⟨hhu,_,hvu,_⟩ := hlong hreg.2.1
    have hv := (div_pos hh' (zero_lt_one.trans_le h29)).trans_le hreg.1
    refine fit_ordered hb hh hu (X:=H*v) (by positivity) (div_mul_cancel₀ _ hu'.ne') rfl
      (hvu v hreg.1) hhu ?_
    obtain ⟨he,hc⟩ := ordered_long_parabolic hh' h29 ha.v_cap hreg.2.1
    exact he.trans_le hc
  · obtain ⟨hhu,_,_,hru⟩ := hlong hreg.2.1
    have hr := hterm rfl
    refine fit_ordered hb hh hu (X:=r*U) (by positivity) rfl (mul_div_cancel₀ _ hh'.ne')
      (hru r hreg.2.2) hhu ?_
    rw [ordered_terminal]
    exact hcost _ (by positivity)

#print axioms branch_layout
end PaperII.FChart
