import DBandDisplacement

/-! II926–935. Finite geometric estimates, with a real cutoff that
need not be an occupied scale, and with multiplicity in each band. -/
noncomputable section
open Finset PaperII.DChart
namespace PaperII.FChart

def dyad (n : ℕ) : ℝ := (2 : ℝ)^n

theorem dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity

theorem dyad_bounds {x : ℝ} (hx : 1 ≤ x) :
    dyad (index x) ≤ x ∧ x ≤ 2 * dyad (index x) := by
  refine ⟨(index_bounds hx).1, ?_⟩
  simpa only [dyad, pow_succ', mul_comm] using (index_bounds hx).2.le

theorem dyad_up (I : Finset ℕ) {T : ℝ} (hT : 0 < T)
    (hc : ∀ i ∈ I, dyad i ≤ T) :
    ∑ i ∈ I, dyad i ≤ 2 * T := by
  rcases I.eq_empty_or_nonempty with rfl|h
  · rw [sum_empty]; positivity
  let m := I.max' h
  let f := fun i => m - i
  have hl (i) (hi : i ∈ I) : i ≤ m := le_max' I i hi
  have hin : Set.InjOn f (↑I : Set ℕ) := by
    intro i hi j hj e
    have := hl i hi
    have := hl j hj
    unfold f at e
    omega
  refine le_trans ?_ (mul_le_mul (geo_sum (I.image f)) (hc m (max'_mem I h))
    (dyad_pos m).le (by norm_num))
  rw [sum_image hin, sum_mul]
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  unfold geo dyad
  rw [← div_eq_inv_mul, eq_div_iff (by positivity), ← pow_add]
  exact congrArg ((2:ℝ)^·) (Nat.add_sub_of_le (hl i hi))

theorem dyad_down (I : Finset ℕ) {T : ℝ} (hT : 0 < T)
    (hc : ∀ i ∈ I, T ≤ dyad i) :
    ∑ i ∈ I, (dyad i)⁻¹ ≤ 2 * T⁻¹ := by
  rcases I.eq_empty_or_nonempty with rfl|h
  · rw [sum_empty]; positivity
  let m := I.min' h
  let f := fun i => i - m
  have hl (i) (hi : i ∈ I) : m ≤ i := min'_le I i hi
  have hin : Set.InjOn f (↑I : Set ℕ) := by
    intro i hi j hj e
    have := hl i hi
    have := hl j hj
    unfold f at e
    omega
  refine le_trans ?_ (mul_le_mul (geo_sum (I.image f))
    (inv_anti₀ hT (hc m (min'_mem I h))) (inv_pos.mpr (dyad_pos m)).le (by norm_num))
  rw [sum_image hin, sum_mul]
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  unfold geo dyad
  rw [← mul_inv, ← pow_add, show f i + m = i from Nat.sub_add_cancel (hl i hi)]

variable {ι : Type}

theorem bands_up (S : Finset ι) (U : ι → ℝ) {T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M)
    (hU : ∀ i ∈ S, 1 ≤ U i) (hc : ∀ i ∈ S, U i ≤ T)
    (hm : ∀ z : ℕ, ((S.filter fun i => index (U i) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, U i ≤ 4 * M * T := by
  let f := fun i => index (U i)
  let I := S.image f
  have htop (n) (hn : n ∈ I) : dyad n ≤ T := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact (dyad_bounds (hU i hi)).1.trans (hc i hi)
  rw [← sum_fiberwise_of_maps_to (t:=I) (g:=f) (fun _ hi => mem_image_of_mem f hi) U]
  calc
    _ ≤ ∑ n ∈ I, M * (2 * dyad n) := by
      refine sum_le_sum fun n _ => ?_
      let s := S.filter fun i => f i = n
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm n) (mul_nonneg (by norm_num) (dyad_pos n).le))
      change ∑ i ∈ s, U i ≤ (s.card : ℝ) * (2 * dyad n)
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi => ?_
      have he : index (U i) = n := (mem_filter.mp hi).2
      rw [← he]
      exact (dyad_bounds (hU i (mem_filter.mp hi).1)).2
    _ = M * (2 * ∑ n ∈ I, dyad n) := by simp only [mul_sum]
    _ ≤ M * (2 * (2*T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dyad_up I hT htop) (by norm_num)) hM
    _ = _ := by ring

#print axioms dyad_pos
#print axioms dyad_bounds
#print axioms dyad_up
#print axioms dyad_down
#print axioms bands_up


def overlap (H v : ℝ) := min ((H^45)⁻¹ * v^12) ((H^27)⁻¹ * (v^22)⁻¹)

theorem crossover {H : ℝ} (hH : 0 < H) :
    let T := H^((9:ℝ)/17)
    (H^45)⁻¹ * T^12 = H^(-(657:ℝ)/17) ∧
    (H^27)⁻¹ * (T^22)⁻¹ = H^(-(657:ℝ)/17) := by
  dsimp only
  constructor
  · rw [← Real.rpow_mul_natCast hH.le, ← Real.rpow_natCast H 45, ← Real.rpow_neg hH.le,
        ← Real.rpow_add hH]
    norm_num
  · rw [← Real.rpow_mul_natCast hH.le, ← Real.rpow_natCast H 27, ← Real.rpow_neg hH.le,
        ← Real.rpow_neg hH.le, ← Real.rpow_add hH]
    norm_num

theorem overlap_sum (I : Finset ℕ) {H : ℝ} (hH : 0 < H) :
    ∑ i ∈ I, overlap H (dyad i) ≤ 4 * H^(-(657:ℝ)/17) := by
  let T := H^((9:ℝ)/17)
  have hT : 0 < T := by unfold T; positivity
  let L := I.filter fun i => dyad i ≤ T
  let R := I.filter fun i => ¬ dyad i ≤ T
  have hL (i) (hi : i ∈ L) : dyad i ≤ T := (mem_filter.mp hi).2
  have hR (i) (hi : i ∈ R) : T ≤ dyad i := le_of_not_ge (mem_filter.mp hi).2
  have h₁ : ∑ i ∈ L, overlap H (dyad i) ≤ 2 * H^(-(657:ℝ)/17) := by
    calc
      _ ≤ ∑ i ∈ L, (H^45)⁻¹ * T^11 * dyad i := by
        apply sum_le_sum
        intro i hi
        refine (min_le_left _ _).trans ?_
        rw [show 12 = 11+1 by rfl, pow_succ (dyad i) 11, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyad_pos i).le (hL i hi) 11)
            (by positivity)) (dyad_pos i).le
      _ = (H^45)⁻¹ * T^11 * ∑ i ∈ L, dyad i := by rw [mul_sum]
      _ ≤ (H^45)⁻¹ * T^11 * (2*T) :=
        mul_le_mul_of_nonneg_left (dyad_up L hT hL) (by positivity)
      _ = 2 * ((H^45)⁻¹ * T^12) := by ring
      _ = _ := congrArg (fun x => 2*x) (crossover hH).1
  have h₂ : ∑ i ∈ R, overlap H (dyad i) ≤ 2 * H^(-(657:ℝ)/17) := by
    calc
      _ ≤ ∑ i ∈ R, (H^27)⁻¹ * (T^21)⁻¹ * (dyad i)⁻¹ := by
        apply sum_le_sum
        intro i hi
        refine (min_le_right _ _).trans ?_
        rw [show 22 = 21+1 by rfl, pow_succ (dyad i) 21, mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hT 21)
            (pow_le_pow_left₀ hT.le (hR i hi) 21)) (by positivity)) (inv_pos.mpr (dyad_pos i)).le
      _ = (H^27)⁻¹ * (T^21)⁻¹ * ∑ i ∈ R, (dyad i)⁻¹ := by rw [mul_sum]
      _ ≤ (H^27)⁻¹ * (T^21)⁻¹ * (2*T⁻¹) :=
        mul_le_mul_of_nonneg_left (dyad_down R hT hR) (by positivity)
      _ = 2 * ((H^27)⁻¹ * (T^22)⁻¹) := by
        rw [show 22 = 21+1 by rfl, pow_succ, mul_inv]
        ring
      _ = _ := congrArg (fun x => 2*x) (crossover hH).2
  rw [← sum_filter_add_sum_filter_not I (fun i => dyad i ≤ T)]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms crossover
#print axioms overlap_sum

open PaperII.DChart
variable {H B D M : ℝ}

theorem mixed_band (S : Finset ι) (U v cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hU : ∀ i ∈ S, 1 ≤ U i) (hv : ∀ i ∈ S, 1 ≤ v i)
    (hcap : ∀ i ∈ S, U i ≤ B * v i)
    (h1 : ∀ i ∈ S, cost i ≤ D * ((H^45)⁻¹ * v i ^ 9 * U i ^ 3))
    (h2 : ∀ i ∈ S, cost i ≤ D * ((H^27)⁻¹ * (v i ^ 24)⁻¹ * U i ^ 2))
    (hcount : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (v i)) = z).card : ℝ) ≤ M)
    (n : ℕ) :
    ∑ i ∈ S.filter (fun i => index (v i) = n), cost i ≤
      16384 * M * D * B^3 * overlap H (dyad n) := by
  have hHp := zero_lt_one.trans_le hH
  have hBp := zero_lt_one.trans_le hB
  let s := S.filter (fun i => index (v i) = n)
  let L := dyad n
  have hL : 0 < L := dyad_pos n
  have hi (i) (h : i ∈ s) : i ∈ S := (mem_filter.mp h).1
  have hbound (i) (h : i ∈ s) : L ≤ v i ∧ v i ≤ 2 * L := by
    have he : index (v i) = n := (mem_filter.mp h).2
    unfold L
    rw [← he]
    exact dyad_bounds (hv i (hi i h))
  have hlim (i) (h : i ∈ s) : U i ≤ B * (2 * L) :=
    (hcap i (hi i h)).trans (mul_le_mul_of_nonneg_left (hbound i h).2 hBp.le)
  have hcnt (z : ℕ) : ((s.filter fun i => index (U i) = z).card : ℝ) ≤ M := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hcount (z,n))
    intro i h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi i ha, Prod.ext hb (mem_filter.mp ha).2⟩
  have hsum := bands_up s U (by positivity : 0 < B * (2 * L)) hM
    (fun i h => hU i (hi i h)) hlim hcnt
  have hu (i) (h : i ∈ s) : 0 ≤ U i := zero_le_one.trans (hU i (hi i h))
  have h₁ : ∑ i ∈ s, cost i ≤ 16384 * M * D * B^3 * ((H^45)⁻¹ * L^12) := by
    let C := D * ((H^45)⁻¹ * (2*L)^9 * (B*(2*L))^2)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum (by unfold C; positivity : 0 ≤ C)).trans_eq
      (by unfold C; ring))
    rw [mul_sum]
    refine sum_le_sum fun i h => (h1 i (hi i h)).trans ?_
    have ha : 0 ≤ v i := zero_le_one.trans (hv i (hi i h))
    unfold C
    rw [show 3 = 2+1 by rfl, pow_succ (U i) 2, ← mul_assoc _ _ (U i), ← mul_assoc _ _ (U i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (hbound i h).2 9)
        (by positivity)) (pow_le_pow_left₀ (hu i h) (hlim i h) 2)
        (sq_nonneg _) (by positivity)) hD) (hu i h)
  have h₂ : ∑ i ∈ s, cost i ≤ 16384 * M * D * B^3 * ((H^27)⁻¹ * (L^22)⁻¹) := by
    let C := D * ((H^27)⁻¹ * (L^24)⁻¹ * (B*(2*L)))
    calc
      _ ≤ C * ∑ i ∈ s, U i := by
        rw [mul_sum]
        refine sum_le_sum fun i h => (h2 i (hi i h)).trans ?_
        unfold C
        rw [sq (U i), ← mul_assoc _ _ (U i), ← mul_assoc _ _ (U i)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hL 24)
            (pow_le_pow_left₀ hL.le (hbound i h).1 24)) (by positivity)) (hlim i h)
            (hu i h) (by positivity)) hD) (hu i h)
      _ ≤ C * (4 * M * (B*(2*L))) := mul_le_mul_of_nonneg_left hsum (by unfold C; positivity)
      _ = 16 * M * D * B^2 * ((H^27)⁻¹ * (L^22)⁻¹) := by
        unfold C
        field_simp
        ring
      _ ≤ _ := by
        have hc : 16 * M * D ≤ 16384 * M * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hM) hD
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hc (pow_le_pow_right₀ hB (by decide : 2 ≤ 3))
            (sq_nonneg _) (by positivity)) (by positivity)
  unfold overlap
  rcases le_total ((H^45)⁻¹ * L^12) ((H^27)⁻¹ * (L^22)⁻¹) with h|h
  · rw [min_eq_left h]; exact h₁
  · rw [min_eq_right h]; exact h₂

theorem mixed_sum (S : Finset ι) (U v cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hU : ∀ i ∈ S, 1 ≤ U i) (hv : ∀ i ∈ S, 1 ≤ v i)
    (hcap : ∀ i ∈ S, U i ≤ B * v i)
    (h1 : ∀ i ∈ S, cost i ≤ D * ((H^45)⁻¹ * v i ^ 9 * U i ^ 3))
    (h2 : ∀ i ∈ S, cost i ≤ D * ((H^27)⁻¹ * (v i ^ 24)⁻¹ * U i ^ 2))
    (hcount : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (v i)) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ 65536 * M * D * B^3 * H^(-(657:ℝ)/17) := by
  let f := fun i => index (v i)
  let I := S.image f
  have hBp := zero_lt_one.trans_le hB
  rw [← sum_fiberwise_of_maps_to (t:=I) (g:=f) (fun _ hi => mem_image_of_mem f hi) cost]
  calc
    _ ≤ 16384 * M * D * B^3 * ∑ n ∈ I, overlap H (dyad n) := by
      rw [mul_sum]
      exact sum_le_sum fun n _ => mixed_band S U v cost hH hB hD hM hU hv hcap h1 h2 hcount n
    _ ≤ 16384 * M * D * B^3 * (4 * H^(-(657:ℝ)/17)) :=
      mul_le_mul_of_nonneg_left (overlap_sum I (zero_lt_one.trans_le hH)) (by positivity)
    _ = _ := by ring

#print axioms mixed_band
#print axioms mixed_sum

/-! The remaining sums use the same physical band indexing. All
positive rates below one lie in band zero. Lower cutoffs in the
decreasing sums can be arbitrarily small. -/

theorem index_zero {x : ℝ} (hx : x ≤ 1) : index x = 0 := by
  have h : index x ≤ index 1 := Nat.log_mono_right (Nat.floor_mono hx)
  simpa [index] using h

theorem bands_down (S : Finset ι) (x : ι → ℝ) {T : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hc : ∀ i ∈ S, T ≤ x i)
    (hm : ∀ z : ℕ, ((S.filter fun i => index (x i) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, (x i)⁻¹ ≤ 5 * M * T⁻¹ := by
  let f := fun i => index (x i)
  let I := S.image f
  let J := I.filter fun n => 0 < n
  have hJ (n) (hn : n ∈ J) : T/2 ≤ dyad n := by
    obtain ⟨hi,hn'⟩ := mem_filter.mp hn
    obtain ⟨i,his,rfl⟩ := mem_image.mp hi
    have hx : 1 ≤ x i := le_of_not_ge (fun h => (Nat.ne_of_gt hn') (index_zero h))
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr
      ((hc i his).trans (dyad_bounds hx).2)
  have hm' (i) (hi : i ∈ S) : f i ∈ insert 0 J := by
    rcases Nat.eq_zero_or_pos (f i) with h|h
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_image_of_mem f hi,h⟩))
  rw [← sum_fiberwise_of_maps_to hm' (fun i => (x i)⁻¹),
      sum_insert (by simp [J] : 0 ∉ J)]
  have h₀ : ∑ i ∈ S.filter (fun i => f i = 0), (x i)⁻¹ ≤ M * T⁻¹ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm 0) (by positivity : 0 ≤ T⁻¹))
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => inv_anti₀ hT (hc i (mem_filter.mp hi).1)
  have h₁ : ∑ n ∈ J, ∑ i ∈ S.filter (fun i => f i = n), (x i)⁻¹ ≤ M * (2 * (T/2)⁻¹) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dyad_down J (by positivity) hJ) hM)
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm n) (inv_pos.mpr (dyad_pos n)).le)
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    have he : index (x i) = n := (mem_filter.mp hi).2
    have hx : 1 ≤ x i := by
      apply le_of_not_ge
      intro h
      exact (Nat.ne_of_gt (mem_filter.mp hn).2) (he.symm.trans (index_zero h))
    apply inv_anti₀ (dyad_pos n)
    rw [← he]
    exact (dyad_bounds hx).1
  exact (add_le_add h₀ h₁).trans_eq (by ring)

theorem sum_up_power (S : Finset ι) (x cost : ι → ℝ) (k : ℕ) {T : ℝ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hc : ∀ i ∈ S, x i ≤ T)
    (hm : ∀ z : ℕ, ((S.filter fun i => index (x i) = z).card : ℝ) ≤ M)
    (hw : ∀ i ∈ S, cost i ≤ D * x i^(k+1)) :
    ∑ i ∈ S, cost i ≤ 4 * M * D * T^(k+1) := by
  let X := fun i => max 1 (x i)
  have ht := zero_lt_one.trans_le hT
  have he (i) : index (X i) = index (x i) := by
    unfold X
    rcases le_total 1 (x i) with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,index_zero h,index_zero le_rfl]
  have hs := bands_up S X ht hM (fun _ _ => le_max_left _ _)
    (fun i hi => max_le hT (hc i hi)) (fun z => by simp_rw [he]; exact hm z)
  calc
    _ ≤ D * T^k * ∑ i ∈ S, X i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => (hw i hi).trans ?_
      rw [pow_succ,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i hi) (hc i hi) k) hD)
        (le_max_right _ _) (hx i hi) (by positivity)
    _ ≤ D * T^k * (4 * M * T) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem sum_down_power (S : Finset ι) (x cost : ι → ℝ) (k : ℕ) {T : ℝ}
    (hT : 0 < T) (hD : 0 ≤ D) (hM : 0 ≤ M) (hc : ∀ i ∈ S, T ≤ x i)
    (hm : ∀ z : ℕ, ((S.filter fun i => index (x i) = z).card : ℝ) ≤ M)
    (hw : ∀ i ∈ S, cost i ≤ D * (x i^(k+1))⁻¹) :
    ∑ i ∈ S, cost i ≤ 5 * M * D * (T^(k+1))⁻¹ := by
  calc
    _ ≤ D * (T^k)⁻¹ * ∑ i ∈ S, (x i)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => (hw i hi).trans ?_
      rw [pow_succ,mul_inv,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hT k) (pow_le_pow_left₀ hT.le (hc i hi) k)) hD)
        (inv_pos.mpr (hT.trans_le (hc i hi))).le
    _ ≤ D * (T^k)⁻¹ * (5 * M * T⁻¹) :=
      mul_le_mul_of_nonneg_left (bands_down S x hT hM hc hm) (by positivity)
    _ = _ := by rw [pow_succ,mul_inv]; ring

#print axioms index_zero
#print axioms bands_down
#print axioms sum_up_power
#print axioms sum_down_power

theorem short_cubic (S : Finset ι) (U cost : ι → ℝ)
    (hH : 1 ≤ H) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hU : ∀ i ∈ S, 1 ≤ U i)
    (hw : ∀ i ∈ S, cost i ≤ D * ((H^44)⁻¹ * (U i ^ 2)⁻¹))
    (hm : ∀ z : ℕ, ((S.filter fun i => index (U i) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ 5 * M * D * (H^44)⁻¹ := by
  have hp := zero_lt_one.trans_le hH
  have h := sum_down_power S U cost 1 one_pos
    (by positivity : 0 ≤ D * (H^44)⁻¹) hM hU hm
    (fun i hi => (hw i hi).trans_eq (mul_assoc _ _ _).symm)
  simpa only [one_pow,inv_one,mul_one,mul_assoc] using h

theorem long_cubic (S : Finset ι) (U cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hU : ∀ i ∈ S, H / B ≤ U i)
    (hw : ∀ i ∈ S, cost i ≤ D * ((H^32)⁻¹ * (U i ^ 23)⁻¹))
    (hm : ∀ z : ℕ, ((S.filter fun i => index (U i) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ 5 * M * D * B^23 * (H^55)⁻¹ := by
  have hp := zero_lt_one.trans_le hH
  have bp := zero_lt_one.trans_le hB
  refine (sum_down_power S U cost 22 (div_pos hp bp)
    (by positivity : 0 ≤ D * (H^32)⁻¹) hM hU hm
    (fun i hi => (hw i hi).trans_eq (mul_assoc _ _ _).symm)).trans_eq ?_
  rw [div_pow,inv_div]
  ring

theorem short_parabolic (S : Finset ι) (U v cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hU : ∀ i ∈ S, 1 ≤ U i) (hcap : ∀ i ∈ S, U i ≤ B * H)
    (hv : ∀ i ∈ S, H / B ≤ v i)
    (hw : ∀ i ∈ S, cost i ≤ D * ((H^27)⁻¹ * (v i ^ 24)⁻¹ * U i ^ 2))
    (hm : ∀ z : ℕ, ((S.filter fun i => index (U i) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ 4 * M * D * B^26 * (H^49)⁻¹ := by
  have hp := zero_lt_one.trans_le hH
  have bp := zero_lt_one.trans_le hB
  have h := sum_up_power S U cost 1 (one_le_mul_of_one_le_of_one_le hB hH)
    (by positivity : 0 ≤ D * ((H^27)⁻¹ * ((H/B)^24)⁻¹)) hM
    (fun i hi => zero_le_one.trans (hU i hi)) hcap hm
  refine le_trans (h ?_) ?_
  · intro i hi
    refine (hw i hi).trans ?_
    rw [← mul_assoc D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (div_pos hp bp) 24)
        (pow_le_pow_left₀ (div_pos hp bp).le (hv i hi) 24)) (by positivity)) hD) (sq_nonneg _)
  apply le_of_eq
  rw [div_pow,inv_div]
  field_simp
  ring

theorem long_parabolic (S : Finset ι) (u v cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hcap : ∀ i ∈ S, u i ≤ B * H^2)
    (hv : ∀ i ∈ S, H / B ≤ v i)
    (hw : ∀ i ∈ S, cost i ≤ D * ((H^32)⁻¹ * (v i ^ 25)⁻¹ * u i ^ 6))
    (hm : ∀ z : ℕ, ((S.filter fun i => index (u i) = z).card : ℝ) ≤ M) :
    ∑ i ∈ S, cost i ≤ 4 * M * D * B^31 * (H^45)⁻¹ := by
  have hp := zero_lt_one.trans_le hH
  have bp := zero_lt_one.trans_le hB
  have h := sum_up_power S u cost 5 (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (n:=2) hH))
    (by positivity : 0 ≤ D * ((H^32)⁻¹ * ((H/B)^25)⁻¹)) hM hu hcap hm
  refine le_trans (h ?_) ?_
  · intro i hi
    refine (hw i hi).trans ?_
    rw [← mul_assoc D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (div_pos hp bp) 25)
        (pow_le_pow_left₀ (div_pos hp bp).le (hv i hi) 25)) (by positivity)) hD)
      (pow_nonneg (hu i hi) 6)
  apply le_of_eq
  rw [div_pow,inv_div]
  field_simp
  ring

#print axioms short_cubic
#print axioms long_cubic
#print axioms short_parabolic
#print axioms long_parabolic
end PaperII.FChart
