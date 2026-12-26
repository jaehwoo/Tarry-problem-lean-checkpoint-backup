import PaidFourDyadic

/-! II5116–5136 and II5156–5165. One geometric constant per independent
scale. The two coordinates of a surface need not range independently. -/
noncomputable section
open PaperI Finset
namespace PaperII.LowDegrees

def aspectExponent (k : ℕ) : ℝ :=
  if k = 4 then 3/2 else if k = 5 ∨ k = 6 then 1/4 else 1/2

def regularBill (k : ℕ) (q : ℝ) (r : Finset ℤ) : ℝ :=
  ∑ i ∈ r, shell i ^ (q-regularExponent k)

def surfaceBill (k : ℕ) (q : ℝ) (s : Finset (ℤ × ℤ)) : ℝ :=
  ∑ z ∈ s, shell z.1 ^ (q-surfaceExponent k) * shell z.2 ^ (-aspectExponent k)

theorem aspect_pos (k : ℕ) : 0 < aspectExponent k := by
  unfold aspectExponent
  split_ifs <;> norm_num

theorem surface_bill_bound (k : ℕ) (q P C : ℝ) (hq : q < surfaceExponent k)
    (hP : 0 < P) (s : Finset (ℤ × ℤ))
    (hs : ∀ z ∈ s, P^(-C) ≤ shell z.1 ∧ P^(-C) ≤ shell z.2) :
    surfaceBill k q s ≤
      (dyadicSummationConstant (surfaceExponent k-q) * dyadicSummationConstant (aspectExponent k)) *
      P^(C*(surfaceExponent k-q+aspectExponent k)) := by
  let u := surfaceExponent k-q
  let v := aspectExponent k
  have hu : 0 < u := sub_pos.mpr hq
  have hv : 0 < v := aspect_pos k
  have hL : 0 < P^(-C) := Real.rpow_pos_of_pos hP _
  have h1 : ∀ i ∈ s.image Prod.fst, P^(-C) ≤ shell i := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hs z hz).1
  have h2 : ∀ i ∈ s.image Prod.snd, P^(-C) ≤ shell i := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hs z hz).2
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd :=
    fun _ hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
  have hnn (i : ℤ) (a : ℝ) : 0 ≤ shell i ^ a := Real.rpow_nonneg (shell_pos _).le _
  calc
    surfaceBill k q s = ∑ z ∈ s, shell z.1 ^ (-u) * shell z.2 ^ (-v) := by
      simp only [surfaceBill,u,v,neg_sub]
    _ ≤ ∑ z ∈ s.image Prod.fst ×ˢ s.image Prod.snd, shell z.1 ^ (-u) * shell z.2 ^ (-v) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (hnn ..) (hnn ..))
    _ = (∑ i ∈ s.image Prod.fst, shell i ^ (-u)) *
        (∑ j ∈ s.image Prod.snd, shell j ^ (-v)) := by
      rw [sum_product, sum_mul]
      simp only [mul_sum]
    _ ≤ (dyadicSummationConstant u * (P^(-C))^(-u)) *
        (dyadicSummationConstant v * (P^(-C))^(-v)) :=
      mul_le_mul (paid_decreasing _ _ _ hu hL h1) (paid_decreasing _ _ _ hv hL h2)
        (sum_nonneg fun _ _ => hnn ..)
        (mul_nonneg (dyadicSummationConstant_pos _ hu).le (Real.rpow_nonneg hL.le _))
    _ = _ := by
      rw [← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le,
        mul_mul_mul_comm, ← Real.rpow_add hP, neg_mul_neg, neg_mul_neg, ← mul_add]

theorem quartic_bill_bound (q P C d : ℝ) (hq : 36 < q) (hP : 0 < P) (hd : 0 < d)
    (r : Finset ℤ) (hr : ∀ i ∈ r, shell i ≤ P^C/d) :
    regularBill 4 q r ≤ dyadicSummationConstant (q-36) * P^(C*(q-36)) * d^(-(q-36)) := by
  have hb := paid_increasing r (q-36) _ (sub_pos.mpr hq)
    (div_pos (Real.rpow_pos_of_pos hP C) hd) hr
  rw [Real.div_rpow (Real.rpow_nonneg hP.le _) hd.le, ← Real.rpow_mul hP.le,
    div_eq_mul_inv, ← Real.rpow_neg hd.le, ← mul_assoc] at hb
  exact hb

#print axioms aspect_pos
#print axioms surface_bill_bound
#print axioms quartic_bill_bound
end PaperII.LowDegrees
