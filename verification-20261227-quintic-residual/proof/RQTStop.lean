import RQFAssignment
import ChartModeLoss

/-! I1567, II1208. Test the weak direction at the original stopped state.
The lower bound uses the domain exponent and precedes the choice of
accuracy and the losses from interval preparation. -/
noncomputable section
open PaperI PaperI.ChartSelection PaperI.GlobalChart PaperI.FittedRateErrorStage
namespace PaperII.RFChart

theorem margin_anti {L K : ℝ} (hL : 1 ≤ L) (hlk : L ≤ K) : margin 5 K ≤ margin 5 L := by
  have ht := add_nonneg (tailCost_nonneg 5) (shearCost_nonneg 5)
  have hl := zero_lt_one.trans_le hL
  have hk := hl.trans_le hlk
  unfold margin
  apply inv_anti₀ (by positivity)
  gcongr

theorem stopped_fit {L K c : ℝ} {S : AugmentedState 5}
    (hL : 1 ≤ L) (hlk : L ≤ K) (hc : 0 < c) (hc' : c ≤ 1)
    (hstop : AugmentedTranslationStopped L S)
    (h5 : L⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (hs : secondary K c S) (hw : TerminalWitness S (terminalCut 5 K c)) :
    3 * margin 5 L / 4 ≤ |fittedRates 5 S 0| + |fittedRates 5 S 1| := by
  have hK := hL.trans hlk
  have hk := zero_lt_one.trans_le hK
  have hi := inv_anti₀ (zero_lt_one.trans_le hL) hlk
  have ht := fixed_thresholds 5 hK hc hc'
  have h5' := hi.trans h5
  have h6 := hs.1
  have hg : augmentedOrbitSingularValues 5 S 5 < augmentedOrbitSingularValues 5 S 4 :=
    ((h6.trans_le ht.eps_small).trans (by linarith only [inv_pos.mpr hk] :
        K⁻¹ / 4 < K⁻¹)).trans_le h5'
  have hf := (witness_iff hg).mp hw
  have hr := (fitted_control S 5 hK h5' ht.nu_pos ht.err_pos.le
    (h6.le.trans ht.eps_tol) hf).2
  have hm := margin_anti hL hlk
  have hd : |weakest S 3| ≤ margin 5 L := by
    have hp := (pivot_deletion S 3 h5').trans hs.2.le
    exact (((inv_mul_le_iff₀ hk).mp hp).trans ht.mu_small).trans (ht.nu_small.trans hm)
  have hlast := (h6.le.trans ht.eps_small).trans
    (div_le_div_of_nonneg_right hi (by norm_num))
  have hmax := shear_large S hL hstop (weakest S) (unit_last _)
    ((last_image _).le.trans hlast) hd

  have ha : fitCut 5 K c ≤ margin 5 L / 8 :=
    ht.err_small.trans (div_le_div_of_nonneg_right hm (by norm_num))
  have hu := margin_pos 5 hL
  rcases hmax with h | h
  · have h0 : |weakest S 0| ≤ |fittedRates 5 S 0| + fitCut 5 K c :=
      ratio_lower (ht.nu_pos.trans_le hf) (weakest_bound S 5) (hr 0)
    linarith only [hu,h,h0,ha,abs_nonneg (fittedRates 5 S 1)]
  · have h1 : |weakest S 1| ≤ |fittedRates 5 S 1| + fitCut 5 K c :=
      ratio_lower (ht.nu_pos.trans_le hf) (weakest_bound S 5) (hr 1)
    linarith only [hu,h,h1,ha,abs_nonneg (fittedRates 5 S 0)]

theorem choose_accuracy (a : ℕ) : ∃ v₀ : ℕ, ∀ v ≥ v₀,
    ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ margin 5 (P^a) / 8 := by
  obtain ⟨q,_,hq⟩ := mode_floor_power 5 a 0
  refine ⟨q+3, fun v hv P hP => ?_⟩
  have hp : 1 ≤ P := by linarith
  have hk : 1 ≤ P^a := one_le_pow₀ hp
  have hl := hq P hP
  simp only [modeFloor, le_min_iff] at hl
  have hm : (P^q)⁻¹ ≤ margin 5 (P^a) := hl.2.2.2.2.trans
    (mul_le_of_le_one_left (margin_pos 5 hk).le (inv_le_one_of_one_le₀ hk))
  refine (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp hv)).trans ?_
  rw [pow_add, mul_inv, div_eq_mul_inv]
  exact mul_le_mul hm (inv_anti₀ (by norm_num)
    ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP 3))) (by positivity) (margin_pos 5 hk).le

#print axioms margin_anti
#print axioms stopped_fit
#print axioms choose_accuracy
end PaperII.RFChart
