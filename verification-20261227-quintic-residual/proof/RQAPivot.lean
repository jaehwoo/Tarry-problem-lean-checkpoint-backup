import RQACut

/-! The T_y mode test supplies a first pivot, and the rank bound
supplies the transverse component before division by that pivot. -/
noncomputable section
open PaperI PaperI.ChartSelection PaperI.GlobalChart PaperI.FittedRateErrorStage
namespace PaperII.RAChart

theorem first_ratios {K b : ℝ} {S : AugmentedState 5}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 5 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 5 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (ht : tyTests K b S) (ha : margin 5 K/4 ≤ |fittedRates 4 S 0|) :
    let M := (margin 5 K)^2/8
    M ≤ |weakest S 0| ∧ margin 5 K ≤ |weakest S 4| ∧
      |weakest S 5| ≤ b/2 * margin 5 K ∧ Ratios S 0 (b/2) := by
  intro M
  have hc := fixed_thresholds 5 hK hb hb'
  have h6 := ht.1.1
  have hk := zero_lt_one.trans_le hK
  have hg : augmentedOrbitSingularValues 5 S 5 < augmentedOrbitSingularValues 5 S 4 :=
    ((h6.trans_le hc.eps_small).trans (by linarith only [inv_pos.mpr hk] :
      K⁻¹/4 < K⁻¹)).trans_le h5
  have hd := (inv_mul_lt_iff₀ hk).mp ((pivot_deletion S 3 h5).trans_lt ht.1.2)
  rcases near_cases S hK hstop hn h5 hc h6 hd with h|h
  · exact False.elim (ht.2.1 ((witness_iff hg).mpr h.1))
  have hu := margin_pos 5 hK
  have hE := h.2.1
  have hA : M ≤ |weakest S 0| :=
    first_pivot_size hu hE ha ((h.2.2.2.1 0).trans hc.err_small)
  have hν := (terminal_accuracy hu (margin_small _ hK) hb hcut).2.2.2.2
  have hfit := (fitted_control S 0 hK h5 hc.nu_pos hc.err_pos.le
    (h6.le.trans hc.eps_tol) (hν.trans hA)).2
  exact ⟨hA,hE,h.1.le,fun i => (hfit i).trans hc.err_tol⟩

theorem first_drift {u b A C E F β η γ τ : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/4) (hb : 0 < b) (hcut : b ≤ u^4/4096)
    (hA : u^2/8 ≤ |A|) (hA' : |A| ≤ 1) (hC : |C| ≤ 1)
    (hE : u ≤ |E|) (hF : |F| ≤ b/2*u)
    (hβ : |C/A-β| ≤ 2*b) (hη : |E/A-η| ≤ 2*b) (hγ : |F/A-γ| ≤ 2*b)
    (hτ : |τ| ≤ b) : b ≤ |η+β*γ-τ| := by
  let M := u^2/8
  obtain ⟨hM,hm,hm',hb',_⟩ := terminal_accuracy hu hu' hb hcut
  change 0 < M at hM
  change M ≤ u/8 at hm
  change 64*b ≤ M^2 at hm'
  change b ≤ M at hb'
  have ha := hM.trans_le hA
  have h1 : M ≤ 1/4 := by linarith
  have h2 : b ≤ 1 := by linarith
  have he := ratio_lower ha hA' hη
  have hc : |β| * M ≤ 2 := by
    have hf := (abs_sub_abs_le_abs_sub β (C/A)).trans_eq (abs_sub_comm _ _)
    rw [abs_div] at hf
    have hq := div_le_div_of_nonneg_left (abs_nonneg C) hM hA
    have hp : |β|-2*b ≤ |C|/M := by linarith only [hf,hβ,hq]
    have hm2 := (le_div_iff₀ hM).mp hp
    nlinarith only [hm2,hC,mul_le_mul h2 h1 hM.le (by norm_num)]
  have hf : |γ| * M ≤ b*u := by
    have hf := (abs_sub_abs_le_abs_sub γ (F/A)).trans_eq (abs_sub_comm _ _)
    rw [abs_div] at hf
    have hq := div_le_div_of_nonneg_left (abs_nonneg F) hM hA
    have hp : |γ|-2*b ≤ |F|/M := by linarith only [hf,hγ,hq]
    have hm2 := (le_div_iff₀ hM).mp hp
    nlinarith only [hm2,hF,mul_le_mul_of_nonneg_left hm hb.le,mul_pos hb hu]
  have hx : |β*γ| ≤ u/32 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hM)
    rw [abs_mul]
    calc
      _ = (|β| * M) * (|γ| * M) := by ring
      _ ≤ 2*(b*u) := mul_le_mul hc hf (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hm' hu.le]
  have hsum : |η| ≤ |η+β*γ-τ| + |β*γ| + |τ| := by
    have h := (abs_add_le (η+β*γ-τ) τ)
    rw [sub_add_cancel] at h
    have h' := abs_sub (η+β*γ) (β*γ)
    rw [add_sub_cancel_right] at h'
    linarith only [h,h']
  linarith only [he,hE,hsum,hx,hτ,hm,hb',hu]

#print axioms first_ratios
#print axioms first_drift
end PaperII.RAChart
end
