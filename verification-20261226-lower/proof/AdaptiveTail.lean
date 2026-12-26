import TailAssembly
/-!
Paper II, Lemma "Large linear terms after grouping", lines II648–666.
The selected labels retain their own centers, frames, radii and amplitudes.
No grouping by radius and no estimate for the number of labels is needed.
-/
open PaperI
noncomputable section
namespace PaperII.AdaptiveTail

/-- II657–659 at every discarded label, with one constant for all resolutions. -/
theorem single_tail (q : Bounds) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K W P U j}, q.K₀ ≤ K → 1 ≤ W →
      Selected q N K W P U j →
      cutoff K (j.u P) < j.ell P →
      ‖j.value P‖ ≤ C * j.mass / (1 + j.r * j.ell P) ^ N := by
  obtain ⟨C, hC, hg⟩ := amplitudeIntegral_nonstationary_uniform N q.H q.hh
  refine ⟨C * q.Bamp, mul_nonneg hC.le q.hf, ?_⟩
  intro K W P U j hk hw h hcut
  obtain ⟨hK, hh⟩ := max_le_iff.mp hk
  obtain ⟨hD, hT⟩ := max_le_iff.mp hh
  have hr := radius_le_one (zero_lt_one.trans_le hK) hw q.hc q.hd hD h.upper
  have ht : q.fixedJetThreshold ≤ j.ell P :=
    (threshold q.threshold_nonneg hT).trans ((cutoff_min hK _).trans hcut.le)
  exact hg 3 P j.c j.B ((9*q.A)^3*q.M) j.r j.a q.Bamp
    (total_relative P j.c U j.B q.ha h.forward h.jets) h.pos hr ht h.smooth q.hf
    h.support h.deriv

theorem omitted_tail (q : Bounds) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K W P U j}, q.K₀ ≤ K → 1 ≤ W →
      Selected q N K W P U j →
      ‖j.omitted K P‖ ≤ C * j.mass / (target K W) ^ N := by
  obtain ⟨C, hC, hg⟩ := single_tail q N
  have hL := q.loss_pos
  refine ⟨C * q.loss ^ N, mul_nonneg hC (pow_nonneg hL.le N), ?_⟩
  intro K W P U j hk hw h
  have hK := (max_le_iff.mp hk).1
  have hp := target_pos (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hw)
  have hB := mul_nonneg hC h.mass_nonneg
  rw [mul_right_comm C]
  unfold Parent.omitted
  split
  · rename_i hcut
    have hs : 0 < small K := Real.rpow_pos_of_pos (zero_lt_one.trans_le hK) _
    have he := (hs.trans_le (cutoff_min hK _)).trans hcut
    have hy := add_pos zero_lt_one (mul_pos h.pos he)
    have hy' : j.r * cutoff K (j.u P) ≤ 1 + j.r * j.ell P :=
      (mul_le_mul_of_nonneg_left hcut.le h.pos.le).trans (le_add_of_nonneg_left zero_le_one)
    exact transfer hB hp hy
      ((h.comparison hK hw).trans (mul_le_mul_of_nonneg_left hy' hL.le))
      (hg hk hw h hcut)
  · rw [norm_zero]
    exact div_nonneg (mul_nonneg hB (pow_nonneg hL.le _)) (pow_nonneg hp.le _)

/-- The selected set s is the set from II559–577. The zero extension on
    unselected labels makes its fiber sums exactly II629–633. W may be any
    number ≥ 1, in particular log(C_X R). No relation K = R^β is used. -/
theorem large_linear_terms_after_grouping (q : Bounds) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι δ : Type*} [Fintype δ] [DecidableEq δ]
        (s : Finset ι) (shape : ι → δ) (p : ι → Parent)
        (U : PhysicalSpace → PositiveFrame) (a : PhysicalSpace → ℂ)
        (K W : ℝ) (P : CoefficientSpace 3),
      q.K₀ ≤ K → 1 ≤ W →
      (∀ i ∈ s, Selected q N K W P (U (p i).c) (p i)) →
      (∀ x, a x = ∑ i ∈ s, (p i).a x) →
      (∑ i ∈ s, (p i).mass) ≤ q.V →
      ‖amplitudeIntegral a P - groups s shape p K P‖ ≤
        C * (K ^ ((1:ℝ)/12) / W) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hg⟩ := omitted_tail q N
  have hcv := mul_nonneg hC q.hv
  refine ⟨1 + C * q.V, add_pos_of_pos_of_nonneg zero_lt_one hcv, ?_⟩
  intro ι δ _ _ s shape p U a K W P hk hw h hid hm
  have hK := (max_le_iff.mp hk).1
  have hp := target_pos (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hw)
  rw [exact_residual s shape p a K P hid (fun i hi => (h i hi).smooth),
      zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  calc
    _ ≤ ∑ i ∈ s, ‖(p i).omitted K P‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, C * (p i).mass / target K W ^ N :=
      Finset.sum_le_sum (fun i hi => hg hk hw (h i hi))
    _ = C * (∑ i ∈ s, (p i).mass) / target K W ^ N := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hm hC).trans (le_add_of_nonneg_left zero_le_one))
      (pow_nonneg hp.le _)

#print axioms single_tail
#print axioms omitted_tail
#print axioms large_linear_terms_after_grouping
#check large_linear_terms_after_grouping
end PaperII.AdaptiveTail
