import PaidFourBills

/-! II5156–5165. Joint numerical bound for the unbanded tails.
The cutoff is required only in degree four. The degree-six surface
entry here is for the unbanded estimate, including the zero-rate branch. -/
noncomputable section
open PaperI Finset
namespace PaperII.LowDegrees

theorem regular_bill_bound (k : ℕ) (hk : 4 ≤ k) (q P C d : ℝ)
    (h4 : k = 4 → 36 < q) (h5 : 5 ≤ k → q < regularExponent k)
    (hP : 0 < P) (hd : 0 < d) (r : Finset ℤ) (hlo : ∀ i ∈ r, P^(-C) ≤ shell i)
    (hhi : k = 4 → ∀ i ∈ r, shell i ≤ P^C/d) :
    regularBill k q r ≤ dyadicSummationConstant |q-regularExponent k| *
      P^(C*|q-regularExponent k|) * d^(-middleLoss k q) := by
  by_cases h : k = 4
  · subst k
    have hq := h4 rfl
    rw [show regularExponent 4 = 36 by rfl, abs_of_pos (sub_pos.mpr hq)]
    exact quartic_bill_bound q P C d hq hP hd r (hhi rfl)
  have hq := h5 (by omega)
  have h' := paid_decreasing r (regularExponent k-q) (P^(-C)) (sub_pos.mpr hq)
    (Real.rpow_pos_of_pos hP _) hlo
  rw [← Real.rpow_mul hP.le, neg_mul_neg] at h'
  simp only [regularBill, middleLoss, if_neg h, neg_zero, Real.rpow_zero, mul_one,
    abs_of_neg (sub_neg.mpr hq), neg_sub]
  simpa only [neg_sub] using h'

theorem paid_table (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η C : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η) (hC : 0 ≤ C)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    let q := (1+η)*(p-1)
    ∃ A : ℝ, ∃ B : ℕ, 0 < A ∧ ∀ (P d : ℝ) (r : Finset ℤ) (s : Finset (ℤ × ℤ)),
      1 ≤ P → 0 < d → d ≤ 1 →
      (∀ i ∈ r, P^(-C) ≤ shell i) → (k = 4 → ∀ i ∈ r, shell i ≤ P^C/d) →
      (∀ z ∈ s, P^(-C) ≤ shell z.1 ∧ P^(-C) ≤ shell z.2) →
      1 + regularBill k q r + surfaceBill k q s ≤ A * P^B * d^(-middleLoss k q) := by
  intro q
  have _ := hk'
  let u := |q-regularExponent k|
  let v := surfaceExponent k-q
  let w := aspectExponent k
  let R := dyadicSummationConstant u
  let S := dyadicSummationConstant v * dyadicSummationConstant w
  have h4 : k = 4 → 36 < q := by
    intro he
    subst k
    norm_num [show chi 4 = 35 by decide] at hp
    dsimp [q]
    linarith [mul_pos hη (show 0 < p-1 by linarith)]
  have hu : 0 < u := by
    by_cases he : k = 4
    · have h := h4 he
      rw [show u = |q-36| by simp only [u,he,regularExponent]]
      exact abs_pos.mpr (sub_pos.mpr h).ne'
    exact abs_pos.mpr (sub_neg.mpr (hr (by omega))).ne
  have hv : 0 < v := sub_pos.mpr hs
  have hw : 0 < w := aspect_pos k
  have hR : 0 < R := dyadicSummationConstant_pos _ hu
  have hS : 0 < S := mul_pos (dyadicSummationConstant_pos _ hv)
    (dyadicSummationConstant_pos _ hw)
  have hγ : 0 ≤ middleLoss k q := (physical_powers k p η hp hη hs).2.1
  obtain ⟨B,hB⟩ := exists_nat_gt (C*u + C*(v+w))
  refine ⟨1+R+S,B,by positivity,?_⟩
  intro P d r s hP hd hd1 hlo hhi hs'
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hp1 : 1 ≤ P^B := one_le_pow₀ hP
  have hd' : 1 ≤ d^(-middleLoss k q) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr hγ)
  have hrB : P^(C*u) ≤ P^B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith [mul_nonneg hC (add_pos hv hw).le])
  have hsB : P^(C*(v+w)) ≤ P^B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith [mul_nonneg hC hu.le])
  calc
    _ ≤ 1 + R * P^(C*u) * d^(-middleLoss k q) + S * P^(C*(v+w)) :=
      add_le_add (add_le_add_left (regular_bill_bound k hk q P C d h4 hr hP0 hd r hlo hhi) _)
        (surface_bill_bound k q P C hs hP0 s hs')
    _ ≤ 1 * P^B * d^(-middleLoss k q) + R * P^B * d^(-middleLoss k q) +
          S * P^B * d^(-middleLoss k q) := by
      have h0 : 0 ≤ d^(-middleLoss k q) := zero_le_one.trans hd'
      apply add_le_add
      · apply add_le_add
        · rw [one_mul]
          exact one_le_mul_of_one_le_of_one_le hp1 hd'
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrB hR.le) h0
      · exact (mul_le_mul_of_nonneg_left hsB hS.le).trans
          (le_mul_of_one_le_right (by positivity) hd')
    _ = _ := by ring

theorem paid_table_one (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η C : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η) (hC : 0 ≤ C)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    let q := (1+η)*(p-1)
    ∃ A : ℝ, ∃ B : ℕ, 0 < A ∧ ∀ (P d : ℝ) (r : Finset ℤ) (s : Finset (ℤ × ℤ)),
      1 ≤ P → 0 < d → d ≤ 1 →
      (∀ i ∈ r, 1 ≤ shell i) → (k = 4 → ∀ i ∈ r, shell i ≤ P^C/d) →
      (∀ z ∈ s, 1 ≤ shell z.1 ∧ 1 ≤ shell z.2) →
      1 + regularBill k q r + surfaceBill k q s ≤ A * P^B * d^(-middleLoss k q) := by
  intro q
  obtain ⟨A,B,hA,h⟩ := paid_table k hk hk' p η C hp hη hC hs hr
  refine ⟨A,B,hA,?_⟩
  intro P d r s hP hd hd1 hlo hhi hs'
  have hP1 : P^(-C) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hP (neg_nonpos.mpr hC)
  exact h P d r s hP hd hd1 (fun i hi => hP1.trans (hlo i hi)) hhi
    (fun z hz => ⟨hP1.trans (hs' z hz).1,hP1.trans (hs' z hz).2⟩)

#print axioms regular_bill_bound
#print axioms paid_table
#print axioms paid_table_one
end PaperII.LowDegrees
