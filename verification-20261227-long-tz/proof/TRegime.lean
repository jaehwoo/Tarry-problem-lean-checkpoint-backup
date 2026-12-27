import TSelect
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

variable {B H : ℝ} {p : RefRates}

theorem pick_limits (hB : 8 ≤ B) (hH : B ≤ H) (hp : Valid B p) :
    (pick H B p).Allowed H (B^29) (p.U H) (p.v H) (p.r H) ∧
    (pick H B p = .shortP → 1 ≤ p.v H ∧ p.U H ≤ B^40*p.v H) ∧
    (pick H B p = .paired ∨ pick H B p = .shortP ∨ pick H B p = .longP →
      0 < p.v H ∧ B * |p.a| * p.U H ≤ B^18*p.v H) ∧
    (pick H B p = .shortC ∨ pick H B p = .longC ∨ pick H B p = .terminal →
      0 < p.r H ∧ 0 < p.u H ∧ B*B^5*H*p.v H ≤ p.r H*p.u H) := by
  have b : 1 ≤ B := by linarith
  have h := b.trans hH
  have h0 := zero_lt_one.trans_le h
  have b0 := zero_lt_one.trans_le b
  have b9 := one_le_pow₀ (n:=9) b
  have u0 : 1 ≤ p.U H := le_max_left _ _
  have v0 : 0 ≤ p.v H := by unfold RefRates.v; positivity
  have r0 : 0 ≤ p.r H := by unfold RefRates.r; positivity
  have hr : H/B ≤ p.r H ∨ H/B ≤ p.v H := by
    rcases hp.2.2.2 with h'|h'
    · left; rw [div_le_iff₀ b0, RefRates.r]
      nlinarith only [mul_le_mul_of_nonneg_left h' h0.le]
    · right; rw [div_le_iff₀ b0, RefRates.v]
      nlinarith only [mul_le_mul_of_nonneg_left h' h0.le]
  refine ⟨select_allowed h b b9 (one_le_pow₀ b) (le_self_pow₀ b (by decide))
    (by rw [← pow_add]) ?_ v0 ?_ r0 ?_ hr,?_⟩
  · unfold RefRates.u
    rw [mul_comm B]
    gcongr; exact hp.2.2.1
  · unfold RefRates.v
    rw [mul_comm B]
    gcongr; exact hp.2.1
  · unfold RefRates.r
    rw [mul_comm B]
    gcongr; exact hp.1
  have hp6 : B*B^5 ≤ B^9 := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ b (by decide)
  have core (hm : p.U H ≤ B^9*p.v H) : B * |p.a| * p.U H ≤ B^18*p.v H := by
    calc
      _ ≤ B*B*(B^9*p.v H) := by gcongr; exact hp.1
      _ = B^11*p.v H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) v0
  unfold pick selectBranch
  by_cases ha : H/B ≤ p.r H
  · rw [if_pos ha]
    by_cases hu : B^9*max 1 (p.v H) < p.U H
    · rw [if_pos hu]
      have h1 := (one_le_mul_of_one_le_of_one_le b9 (le_max_left 1 (p.v H))).trans_lt hu
      have he : p.U H = p.u H := max_eq_right (le_of_not_ge fun hx =>
        not_le.mpr h1 (max_le le_rfl hx))
      have hu0 : 0 < p.u H := zero_lt_one.trans (he ▸ h1)
      have hw : B*B^5*H*p.v H ≤ p.r H*p.u H := by
        have h9 := (mul_le_mul_of_nonneg_left (le_max_right 1 (p.v H))
          (zero_le_one.trans b9)).trans (hu.le.trans_eq he)
        calc
          _ = H/B*(B^7*p.v H) := by field_simp; ring
          _ ≤ _ := mul_le_mul ha ((mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ b (by decide : 7 ≤ 9)) v0).trans h9) (by positivity) r0
      have hr0 := (div_pos h0 b0).trans_le ha
      split <;> simp [hr0,hu0,hw]
    rw [if_neg hu]
    by_cases hv : B^20 ≤ p.v H
    · rw [if_pos hv]
      have hv1 := (one_le_pow₀ b).trans hv
      have hh := le_of_not_gt hu
      rw [max_eq_right hv1] at hh
      simp [zero_lt_one.trans_le hv1,core hh]
    rw [if_neg hv]; simp
  rw [if_neg ha]
  have hv := hr.resolve_left ha
  have hv1 := (one_le_div b0 |>.mpr hH).trans hv
  have hv0 := zero_lt_one.trans_le hv1
  by_cases hu : p.U H ≤ H
  · rw [if_pos hu]
    have hm (m : ℕ) (hg : 1 ≤ m) : p.U H ≤ B^m*p.v H := by
      apply hu.trans
      exact ((div_le_iff₀ b0).mp hv).trans (by rw [mul_comm]; gcongr; exact le_self_pow₀ b (by omega))
    simp [hv1,hm 40 (by decide),hv0,core (hm 9 (by decide))]
  rw [if_neg hu]
  by_cases hh : B^9*H*p.v H < p.r H*p.U H
  · rw [if_pos hh]
    have h1 := h.trans_lt (lt_of_not_ge hu)
    have he : p.U H = p.u H := max_eq_right (le_of_not_ge fun hx =>
      not_le.mpr h1 (max_le le_rfl hx))
    rw [he] at hh
    have hu0 : 0 < p.u H := zero_lt_one.trans (he ▸ h1)
    have hr0 := pos_of_mul_pos_left ((show 0 < B^9*H*p.v H by positivity).trans hh) hu0.le
    have hlow : B*B^5*H*p.v H ≤ p.r H*p.u H := le_trans (by gcongr) hh.le
    simp [hu0,hr0,hlow]
  rw [if_neg hh]
  have hprice : B * |p.a| * p.U H ≤ B^18*p.v H := by
    apply le_of_mul_le_mul_left _ h0
    calc
      _ = B*(p.r H*p.U H) := by unfold RefRates.r; ring
      _ ≤ B*(B^9*H*p.v H) := mul_le_mul_of_nonneg_left (le_of_not_gt hh) b0.le
      _ = H*(B^10*p.v H) := by ring
      _ ≤ _ := by gcongr <;> first | exact b | decide
  simp [hv0,hprice]

#print axioms pick_limits
end PaperII.FChart

