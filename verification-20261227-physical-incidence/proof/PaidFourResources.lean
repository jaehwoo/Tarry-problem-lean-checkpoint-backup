import PaidFourDyadic

/-! II5152–5156. Level zero for bounded pieces, a regular length
for curves, and either the width or the area for surfaces.
A bound per level is needed only for pieces receiving a label. -/

noncomputable section
open PaperI Finset
namespace PaperII.LowDegrees

def scalePower (k : ℕ) (j : Fin 3) : ℝ := if j = 2 ∧ k ≤ 5 then 2 else 1

def Resources (I : Finset ℕ) (s : ℕ → ℝ) (t k : ℕ) (P d₁ : ℝ) : Prop :=
  ∃ (tag : ℕ → Fin 3) (level : ℕ → ℤ),
    (∀ i ∈ I, P^(-(t:ℝ)) ≤ shell (level i) ∧ (tag i = 0 → level i = 0) ∧
      shell (level i) ^ scalePower k (tag i) ≤ s i) ∧
    ∀ (j : Fin 3) (n : ℤ), ((I.filter (fun i => tag i = j ∧ level i = n)).card : ℝ) ≤
      P^t * (1+Real.log P+Real.log d₁⁻¹)^t

theorem resource_level (J : Finset ℕ) (s : ℕ → ℝ) (level : ℕ → ℤ)
    (P t a η M : ℝ) (hP : 0 < P) (ha : 0 < a) (hη : 0 < η) (hM : 0 ≤ M)
    (hlo : ∀ i ∈ J, P^(-t) ≤ shell (level i) ∧ shell (level i) ^ a ≤ s i)
    (hc : ∀ n : ℤ, ((J.filter (fun i => level i = n)).card : ℝ) ≤ M) :
    (∑ i ∈ J, s i ^ (-η)) ≤ M * (dyadicSummationConstant (a*η) * P^(t*(a*η))) := by
  have hlow : ∀ n ∈ J.image level, P^(-t) ≤ shell n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact (hlo i hi).1
  have hb := paid_decreasing _ _ _ (mul_pos ha hη) (Real.rpow_pos_of_pos hP (-t)) hlow
  rw [← Real.rpow_mul hP.le, neg_mul_neg] at hb
  calc
    _ = ∑ n ∈ J.image level, ∑ i ∈ J.filter (fun i => level i = n), s i ^ (-η) :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem level hi) _).symm
    _ ≤ ∑ n ∈ J.image level, M * shell n ^ (-(a*η)) := by
      refine sum_le_sum fun n _ => ?_
      calc
        _ ≤ ∑ _i ∈ J.filter (fun i => level i = n), shell n ^ (-(a*η)) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hi',he⟩ := mem_filter.mp hi
          have hs := (hlo i hi').2
          rw [he] at hs
          rw [← mul_neg, Real.rpow_mul (shell_pos n).le]
          exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (shell_pos _) _) hs
            (neg_nonpos.mpr hη.le)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hc n) (Real.rpow_nonneg (shell_pos _).le _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hb hM

theorem resource_bound (k t : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ m : ℕ, ∀ (P d₁ : ℝ) (I : Finset ℕ) (s : ℕ → ℝ),
    2 ≤ P → 0 < d₁ → d₁ ≤ 1 → Resources I s t k P d₁ →
    (∑ i ∈ I, s i ^ (-η)) ≤ P^m*(1+Real.log P+Real.log d₁⁻¹)^m := by
  let C (j : Fin 3) := dyadicSummationConstant (scalePower k j * η)
  have ha (j : Fin 3) : 0 < scalePower k j ∧ scalePower k j ≤ 2 := by
    unfold scalePower
    split_ifs <;> norm_num
  have hc (j) : 0 < C j := dyadicSummationConstant_pos _ (mul_pos (ha j).1 hη)
  obtain ⟨b,hb⟩ := exists_nat_gt ((t:ℝ)*(2*η))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ j, C j) (by norm_num : (1:ℝ)<2)
  refine ⟨t+(n+b), ?_⟩
  intro P d₁ I s hP hd hd' hres
  obtain ⟨tag,level,hlo,hcount⟩ := hres
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  let L := 1+Real.log P+Real.log d₁⁻¹
  have hL : 1 ≤ L := by
    have hdinv : 1 ≤ d₁⁻¹ := (one_le_inv₀ hd).mpr hd'
    unfold L
    linarith [Real.log_nonneg hP1, Real.log_nonneg hdinv]
  let M := P^t*L^t
  have hM : 0 ≤ M := by unfold M; positivity
  have hs (j : Fin 3) :
      (∑ i ∈ I.filter (fun i => tag i = j), s i ^ (-η)) ≤ M * (C j * P^b) := by
    let J := I.filter (fun i => tag i = j)
    have hJ : ∀ i ∈ J, P^(-(t:ℝ)) ≤ shell (level i) ∧
        shell (level i) ^ scalePower k j ≤ s i := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact ⟨(hlo i h1).1, h2 ▸ (hlo i h1).2.2⟩
    have hcard (e : ℤ) : ((J.filter (fun i => level i = e)).card : ℝ) ≤ M := by
      unfold J
      rw [filter_filter]
      exact hcount j e
    refine (resource_level J s level P t (scalePower k j) η M hP0 (ha j).1 hη hM
      hJ hcard).trans ?_
    apply mul_le_mul_of_nonneg_left _ hM
    apply mul_le_mul_of_nonneg_left _ (hc j).le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP1
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha j).2 hη.le)
        (Nat.cast_nonneg t)).trans hb.le)
  calc
    _ = ∑ j : Fin 3, ∑ i ∈ I.filter (fun i => tag i = j), s i ^ (-η) :=
      (sum_fiberwise_of_maps_to (fun i _ => mem_univ (tag i)) _).symm
    _ ≤ ∑ j : Fin 3, M * (C j * P^b) := sum_le_sum fun j _ => hs j
    _ = M * ((∑ j, C j) * P^b) := by rw [← mul_sum, ← sum_mul]
    _ ≤ M * (P^n * P^b) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hP _))
        (pow_nonneg hP0.le _)) hM
    _ = P^(t+(n+b)) * L^t := by unfold M; rw [pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (Nat.le_add_right t (n+b))) (pow_nonneg hP0.le _)

#print axioms resource_level
#print axioms resource_bound
end PaperII.LowDegrees
