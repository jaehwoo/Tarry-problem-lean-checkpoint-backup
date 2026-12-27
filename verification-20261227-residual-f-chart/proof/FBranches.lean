import FBranchData

/-! II916–945. Sum over the original labels. A repeated displacement
band is charged with its multiplicity, while both estimates in the
overlap apply to the same cost. -/
noncomputable section
open Finset PaperII.DChart
namespace PaperII.FChart

variable {ι : Type} {H B D M : ℝ}

theorem raise_price {C : ℝ} {k : ℕ} {x : ℝ}
    (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hc : C ≤ 2^28) (hk : k ≤ 46)
    (hx : x ≤ H^(-(657:ℝ)/17)) (hx0 : 0 ≤ x) :
    C * M * D * B^k * x ≤ 2^28 * M * D * B^46 * H^(-(657:ℝ)/17) := by
  have hb := zero_lt_one.trans_le hB
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM) hD
  exact mul_le_mul (mul_le_mul h (pow_le_pow_right₀ hB hk) (by positivity) (by positivity))
    hx hx0 (by positivity)

theorem one_branch (S : Finset ι) (q : Branch) (U v r cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (ha : ∀ i ∈ S, q.Allowed H B (U i) (v i) (r i))
    (hw : ∀ i ∈ S, cost i ≤ D * q.weight H (U i) (v i) (r i))
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (q.key (U i) (v i) (r i)).2 = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ 2^28 * M * D * B^46 * H^(-(657:ℝ)/17) := by
  have hp := zero_lt_one.trans_le hH
  have hb := zero_lt_one.trans_le hB
  have hu (i) (hi : i ∈ S) := (ha i hi).one
  have hq (i) (hi : i ∈ S) := (ha i hi).regime
  have hs (he : ∀ i ∈ S, (q.key (U i) (v i) (r i)).2 = (index (U i),0)) (n : ℕ) :
      ((S.filter fun i => index (U i) = n).card : ℝ) ≤ M := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hm (n,0))
    intro i hi
    obtain ⟨ha',he'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha',(he i ha').trans (by rw [he'])⟩
  cases q with
  | bounded =>
    have h : (S.card : ℝ) ≤ M := by simpa [Branch.key] using hm (0,0)
    calc
      _ ≤ ∑ _i ∈ S, D * (H^45)⁻¹ := sum_le_sum hw
      _ = (S.card : ℝ) * (D * (H^45)⁻¹) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ M * (D * (H^45)⁻¹) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 * M * D * B^0 * (H^45)⁻¹ := by ring
      _ ≤ _ := raise_price hB hD hM (by norm_num) (by decide) (full_decay (by decide) hH) (by positivity)
  | shortC =>
    exact (short_cubic S U cost hH hD hM hu hw (hs (fun _ _ => rfl))).trans
      (by simpa only [pow_zero,mul_one] using
        (raise_price (C:=5) (k:=0) hB hD hM (by norm_num) (by decide)
          (full_decay (k:=44) (by decide) hH) (by positivity)))
  | longC =>
    exact (long_cubic S U cost hH hB hD hM (fun i hi => (hq i hi).2.1) hw
      (hs (fun _ _ => rfl))).trans
      (raise_price hB hD hM (by norm_num) (by decide) (full_decay (by decide) hH) (by positivity))
  | paired =>
    refine (mixed_sum S U v cost hH hB hD hM hu (fun i hi => (hq i hi).2.1)
      (fun i hi => (hq i hi).2.2) ?_ ?_ hm).trans
      (raise_price hB hD hM (by norm_num) (by decide) le_rfl (by positivity))
    · exact fun i hi => (hw i hi).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hD)
    · exact fun i hi => (hw i hi).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hD)
  | shortP =>
    exact (short_parabolic S U v cost hH hB hD hM hu (fun i hi => (hq i hi).2)
      (fun i hi => (hq i hi).1) hw (hs (fun _ _ => rfl))).trans
      (raise_price hB hD hM (by norm_num) (by decide) (full_decay (by decide) hH) (by positivity))
  | longP =>
    exact (long_parabolic S U v cost hH hB hD hM (fun i hi => zero_le_one.trans (hu i hi))
      (fun i hi => (ha i hi).U_cap) (fun i hi => (hq i hi).1) hw (hs (fun _ _ => rfl))).trans
      (raise_price hB hD hM (by norm_num) (by decide) (full_decay (by decide) hH) (by positivity))
  | terminal =>
    exact (terminal_cubic S r U cost hH hB hD hM (fun i hi => (hq i hi).2.1)
      (fun i hi => (hq i hi).2.2) hw hm).trans
      (raise_price hB hD hM (by norm_num) (by decide) (full_decay (by decide) hH) (by positivity))

theorem branch_sum (S : Finset ι) (q : ι → Branch) (U v r cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (ha : ∀ i ∈ S, (q i).Allowed H B (U i) (v i) (r i))
    (hw : ∀ i ∈ S, cost i ≤ D * (q i).weight H (U i) (v i) (r i))
    (hm : ∀ z, ((S.filter fun i => (q i).key (U i) (v i) (r i) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ 2^31 * M * D * B^46 * H^(-(657:ℝ)/17) := by
  let C := (2:ℝ)^28 * M * D * B^46 * H^(-(657:ℝ)/17)
  have he (t : Branch) : ∑ i ∈ S.filter (fun i => q i = t), cost i ≤ C := by
    refine one_branch _ t U v r cost hH hB hD hM ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi',ht⟩ := mem_filter.mp hi
      rw [← ht]
      exact ha i hi'
    · intro i hi
      obtain ⟨hi',ht⟩ := mem_filter.mp hi
      rw [← ht]
      exact hw i hi'
    · intro z
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hm (t,z))
      intro i hi
      obtain ⟨hi',hz⟩ := mem_filter.mp hi
      obtain ⟨his,ht⟩ := mem_filter.mp hi'
      refine mem_filter.mpr ⟨his,?_⟩
      rw [ht]
      exact Prod.ext rfl hz
  rw [← sum_fiberwise_of_maps_to (fun i _ => mem_univ (q i)) cost]
  have hp := zero_lt_one.trans_le hH
  have hb := zero_lt_one.trans_le hB
  calc
    _ ≤ ∑ _t : Branch, C := sum_le_sum (fun t _ => he t)
    _ = 7 * C := by rw [sum_const,nsmul_eq_mul,branch_card,Nat.cast_ofNat]
    _ ≤ 8 * C := mul_le_mul_of_nonneg_right (by norm_num) (by unfold C; positivity)
    _ = _ := by unfold C; ring

#print axioms raise_price
#print axioms one_branch
#print axioms branch_sum

/-! II914–945. The two significant alternatives need not be disjoint.
Use the first one on their intersection. Equality in a dominance test
belongs to the complementary range. The lower power cutoffs here are
chosen independently of the rates. -/

def selectBranch (H K A V U v r : ℝ) : Branch :=
  if H/K ≤ r then
    if A * max 1 v < U then (if U ≤ H then .shortC else .longC)
    else if V ≤ v then .paired else .bounded
  else if U ≤ H then .shortP
    else if A*H*v < r*U then .terminal else .longP

theorem select_allowed {K A V u v r : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hA : 1 ≤ A) (hV : 1 ≤ V) (hb : K ≤ B) (hb' : A * V ≤ B)
    (hu : u ≤ K*H^2) (hv : 0 ≤ v) (hv' : v ≤ K * H)
    (hr : 0 ≤ r) (hr' : r ≤ K * H) (hs : H/K ≤ r ∨ H/K ≤ v) :
    let U := max 1 u
    (selectBranch H K A V U v r).Allowed H B U v r := by
  intro U
  have hB := hK.trans hb
  have ha := (le_mul_of_one_le_right (zero_le_one.trans hA) hV).trans hb'
  have hw := (le_mul_of_one_le_left (zero_le_one.trans hV) hA).trans hb'
  have hp := zero_lt_one.trans_le hH
  have hm := mul_le_mul_of_nonneg_right hb hp.le
  have hsmall : H / B ≤ H / K := div_le_div_of_nonneg_left hp.le (zero_lt_one.trans_le hK) hb
  have hhb : H / B ≤ H := div_le_self hp.le hB
  have hcap : H ≤ B * H := le_mul_of_one_le_left hp.le hB
  have hU : 1 ≤ U := le_max_left _ _
  refine ⟨hU,hv,hr,max_le (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hH))
    (hu.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))),hv'.trans hm,hr'.trans hm,?_⟩
  unfold selectBranch
  by_cases hα : H/K ≤ r
  · rw [if_pos hα]
    by_cases h : A * max 1 v < U
    · rw [if_pos h]
      have hsub : v ≤ B * U :=
        (le_max_right 1 v).trans ((le_mul_of_one_le_left
          (zero_le_one.trans (le_max_left _ _)) hA).trans (h.le.trans
            (le_mul_of_one_le_left (zero_le_one.trans hU) hB)))
      by_cases hl : U ≤ H
      · rw [if_pos hl]; exact ⟨hsmall.trans hα,hl.trans hcap,hsub⟩
      · rw [if_neg hl]; exact ⟨hsmall.trans hα,hhb.trans (le_of_not_ge hl),hsub⟩
    rw [if_neg h]
    by_cases hl : V ≤ v
    · rw [if_pos hl]
      have hv1 := hV.trans hl
      have hsub := le_of_not_gt h
      rw [max_eq_right hv1] at hsub
      exact ⟨hsmall.trans hα,hv1,hsub.trans (mul_le_mul_of_nonneg_right ha hv)⟩
    rw [if_neg hl]
    exact ⟨hsmall.trans hα,(le_of_not_gt h).trans
      ((mul_le_mul_of_nonneg_left (max_le hV (le_of_not_ge hl)) (zero_le_one.trans hA)).trans hb'),
      (le_of_not_ge hl).trans hw⟩
  rw [if_neg hα]
  have hχ := hsmall.trans (hs.resolve_left hα)
  by_cases hl : U ≤ H
  · rw [if_pos hl]; exact ⟨hχ,hl.trans hcap⟩
  rw [if_neg hl]
  by_cases hd : A*H*v < r*U
  · rw [if_pos hd]
    refine ⟨hχ,hhb.trans (le_of_not_ge hl),?_⟩
    calc
      H^2/B = H*(H/B) := by ring
      _ ≤ H*v := mul_le_mul_of_nonneg_left hχ hp.le
      _ ≤ A*H*v := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le hA) hv
      _ ≤ r*U := hd.le
  rw [if_neg hd]
  exact ⟨hχ,hhb.trans (le_of_not_ge hl),(le_of_not_gt hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hp.le) hv)⟩

theorem parabolic_fraction {A E : ℝ} (hA : 1 ≤ A) (hE : 1 ≤ E) :
    let θ := (2*A*E)⁻¹
    let V := 4*A*E^2
    0 < θ ∧ θ ≤ 1 ∧ 1 ≤ V ∧ ∀ u v : ℝ, u ≤ A*v → V ≤ v →
      θ*u/v + 1/(θ*v) ≤ E⁻¹ := by
  intro θ V
  have ha := zero_lt_one.trans_le hA
  have he := zero_lt_one.trans_le hE
  have ht : 0 < θ := by unfold θ; positivity
  have hv : 1 ≤ V := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hA) (one_le_pow₀ hE)
  refine ⟨ht,inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hA) hE),hv,?_⟩
  intro u v hu h
  have hp := zero_lt_one.trans_le (hv.trans h)
  have h₁ : θ*u/v ≤ θ*A :=
    (div_le_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hu ht.le).trans_eq (mul_assoc _ _ _).symm)
  have h₂ := one_div_le_one_div_of_le (mul_pos ht (zero_lt_one.trans_le hv))
    (mul_le_mul_of_nonneg_left h ht.le)
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold θ V
  field_simp
  ring

#print axioms select_allowed
#print axioms parabolic_fraction
end PaperII.FChart
