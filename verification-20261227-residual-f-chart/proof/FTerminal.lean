import FDyadic

/-! II940–945. Sum the ordered cubic estimate first over r inside a
fixed u band, using the lower bound for the product. The dyadic
convention also handles subunit rates. -/
noncomputable section
open Finset PaperII.DChart
namespace PaperII.FChart

theorem index_dyad (n : ℕ) : index (dyad n) = n := by
  unfold index dyad
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← Nat.cast_pow, Nat.floor_natCast,
    Nat.log_pow (by decide : 1 < 2)]

theorem scaled_band {x B : ℝ} (hb : 1 ≤ B) (hx : 1/B ≤ x) :
    dyad (index x) / B ≤ x ∧ x ≤ 2 * dyad (index x) := by
  rcases le_total 1 x with h|h
  · obtain ⟨hu,hv⟩ := dyad_bounds h
    exact ⟨(div_le_self (dyad_pos _).le hb).trans hu,hv⟩
  rw [index_zero h,show dyad 0 = 1 by simp [dyad]]
  exact ⟨hx,by linarith⟩

variable {ι : Type} {H B D M : ℝ}

theorem terminal_band (S : Finset ι) (r u cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hu : ∀ i ∈ S, H / B ≤ u i)
    (hru : ∀ i ∈ S, H^2 / B ≤ r i * u i)
    (hw : ∀ i ∈ S, cost i ≤ D * ((H^12)⁻¹ * (r i ^ 20)⁻¹ * (u i ^ 23)⁻¹))
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (r i), index (u i)) = z).card : ℝ) ≤ M)
    (n : ℕ) :
    ∑ i ∈ S.filter (fun i => index (u i) = n), cost i ≤
      (5 * 2^20) * M * D * B^43 * (H^52)⁻¹ * (dyad n ^ 3)⁻¹ := by
  have hp := zero_lt_one.trans_le hH
  have bp := zero_lt_one.trans_le hB
  let L := dyad n
  have hl : 0 < L := dyad_pos n
  let s := S.filter (fun i => index (u i) = n)
  have hi (i) (h : i ∈ s) : i ∈ S := (mem_filter.mp h).1
  have hband (i) (h : i ∈ s) : L / B ≤ u i ∧ u i ≤ 2 * L := by
    have he : index (u i) = n := (mem_filter.mp h).2
    unfold L
    rw [← he]
    exact scaled_band hB ((div_le_div_of_nonneg_right hH bp.le).trans (hu i (hi i h)))
  have hr (i) (h : i ∈ s) : (H^2/B)/(2*L) ≤ r i := by
    have hpos := hru i (hi i h)
    have hp' : 0 < r i * u i := lt_of_lt_of_le (by positivity) hpos
    have h₀ : 0 < r i := pos_of_mul_pos_left hp'
      ((div_pos hp bp).le.trans (hu i (hi i h)))
    exact (div_le_iff₀ (by positivity)).mpr
      (hpos.trans (mul_le_mul_of_nonneg_left (hband i h).2 h₀.le))
  have hcnt (z : ℕ) : ((s.filter fun i => index (r i) = z).card : ℝ) ≤ M := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hm (z,n))
    intro i h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi i ha, Prod.ext hb (mem_filter.mp ha).2⟩
  let C := D * ((H^12)⁻¹ * ((L/B)^23)⁻¹)
  have hcost (i) (h : i ∈ s) : cost i ≤ C * (r i ^ 20)⁻¹ := by
    have hr' : 0 < r i := lt_of_lt_of_le (by positivity) (hr i h)
    refine (hw i (hi i h)).trans ?_
    have hb := inv_anti₀ (pow_pos (div_pos hl bp) 23)
      (pow_le_pow_left₀ (div_pos hl bp).le (hband i h).1 23)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ (H^12)⁻¹ * (r i ^ 20)⁻¹)) hD).trans_eq ?_
    unfold C
    ring
  refine (sum_down_power s r cost 19 (by positivity : 0 < (H^2/B)/(2*L))
    (by unfold C; positivity : 0 ≤ C) hM hr hcnt hcost).trans_eq ?_
  change 5 * M * C * (((H^2/B)/(2*L))^20)⁻¹ =
    (5 * 2^20) * M * D * B^43 * (H^52)⁻¹ * (L ^ 3)⁻¹
  unfold C
  field_simp
  ring

theorem terminal_cubic (S : Finset ι) (r u cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hu : ∀ i ∈ S, H / B ≤ u i)
    (hru : ∀ i ∈ S, H^2 / B ≤ r i * u i)
    (hw : ∀ i ∈ S, cost i ≤ D * ((H^12)⁻¹ * (r i ^ 20)⁻¹ * (u i ^ 23)⁻¹))
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (r i), index (u i)) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ (25 * 2^23) * M * D * B^46 * (H^55)⁻¹ := by
  have hp := zero_lt_one.trans_le hH
  have bp := zero_lt_one.trans_le hB
  let f := fun i => index (u i)
  let I := S.image f
  let V := fun n => ∑ i ∈ S.filter (fun i => f i = n), cost i
  let C := (5 * 2^20) * M * D * B^43 * (H^52)⁻¹
  have hl (n) (hn : n ∈ I) : (H / B)/2 ≤ dyad n := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hv := scaled_band hB ((div_le_div_of_nonneg_right hH bp.le).trans (hu i hi))
    exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr ((hu i hi).trans hv.2)
  have hcnt (z : ℕ) : ((I.filter fun n => index (dyad n) = z).card : ℝ) ≤ 1 := by
    simp_rw [index_dyad]
    rw [← Nat.cast_one (R:=ℝ), Nat.cast_le]
    have hs : I.filter (fun n => n = z) ⊆ {z} :=
      fun _ hn => mem_singleton.mpr (mem_filter.mp hn).2
    simpa only [card_singleton] using card_le_card hs
  have hv (n) (_hn : n ∈ I) : V n ≤ C * (dyad n ^ 3)⁻¹ :=
    terminal_band S r u cost hH hB hD hM hu hru hw hm n
  rw [← sum_fiberwise_of_maps_to (t:=I) (g:=f) (fun _ hi => mem_image_of_mem f hi) cost]
  refine (sum_down_power I dyad V 2 (by positivity : 0 < (H / B)/2)
    (by unfold C; positivity : 0 ≤ C) zero_le_one hl hcnt hv).trans_eq ?_
  unfold C
  field_simp
  ring

theorem full_decay {k : ℕ} (hk : 39 ≤ k) (hH : 1 ≤ H) :
    (H^k)⁻¹ ≤ H^(-(657:ℝ)/17) := by
  rw [← Real.rpow_natCast,← Real.rpow_neg (zero_le_one.trans hH)]
  apply Real.rpow_le_rpow_of_exponent_le hH
  have h : (39:ℝ) ≤ k := by exact_mod_cast hk
  linarith

#print axioms index_dyad
#print axioms scaled_band
#print axioms terminal_band
#print axioms terminal_cubic
#print axioms full_decay
end PaperII.FChart
