import PaidFourTable

/-! II5152–5165. The regular upper cutoff is imposed only at degree four.
The index sets allow all dyadic levels above a polynomial lower limit. -/
noncomputable section
open PaperI PaperII.LowDegrees Finset
open scoped Classical
namespace PaperII.Anchors

abbrev Curve (k t : ℕ) (P d : ℝ) :=
  {i : ℤ // P^(-(t:ℝ)) ≤ shell i ∧ (k = 4 → shell i ≤ P^(t:ℝ)/d)}

abbrev Sheet (t : ℕ) (P : ℝ) :=
  {z : ℤ × ℤ // P^(-(t:ℝ)) ≤ shell z.1 ∧ P^(-(t:ℝ)) ≤ shell z.2}

abbrev Tag (k t : ℕ) (P d : ℝ) := (Unit ⊕ Curve k t P d) ⊕ Sheet t P

variable {k t : ℕ} {P d : ℝ}
def size : Tag k t P d → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr i) => shell i.val
  | .inr z => shell z.val.1

def decay : Tag k t P d → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr i) => shell i.val ^ (-regularExponent k)
  | .inr z => shell z.val.1 ^ (-surfaceExponent k) * shell z.val.2 ^ (-aspectExponent k)

theorem size_pos (x : Tag k t P d) : 0 < size x := by
  rcases x with ((_ | i) | z)
  · exact one_pos
  · exact shell_pos _
  · exact shell_pos _

theorem decay_pos (x : Tag k t P d) : 0 < decay x := by
  rcases x with ((_ | i) | z)
  · exact one_pos
  · exact Real.rpow_pos_of_pos (shell_pos _) _
  · exact mul_pos (Real.rpow_pos_of_pos (shell_pos _) _) (Real.rpow_pos_of_pos (shell_pos _) _)

theorem cost_split (q : ℝ) (I : Finset (Tag k t P d)) :
    ∑ z ∈ I, size z ^ q * decay z ≤
      1 + regularBill k q (I.toLeft.toRight.image Subtype.val) +
        surfaceBill k q (I.toRight.image Subtype.val) := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight, sum_sum_eq_sum_toLeft_add_sum_toRight,
    regularBill,surfaceBill,
    sum_image (fun _ _ _ _ h => Subtype.ext h),sum_image (fun _ _ _ _ h => Subtype.ext h)]
  refine add_le_add (add_le_add ?_ (le_of_eq ?_)) (le_of_eq ?_)
  · simp only [size,decay,Real.one_rpow,mul_one]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le_one)).trans_eq
      (by simp)
  · refine sum_congr rfl fun i _ => ?_
    simp only [size,decay,sub_eq_add_neg,Real.rpow_add (shell_pos _)]
  · refine sum_congr rfl fun z _ => ?_
    simp only [size,decay,sub_eq_add_neg,Real.rpow_add (shell_pos _),mul_assoc]

theorem costs (k t : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    let q := (1+η)*(p-1)
    ∃ A : ℝ, ∃ b : ℕ, 0 < A ∧ ∀ (P d : ℝ), 1 ≤ P → 0 < d → d ≤ 1 →
      ∀ I : Finset (Tag k t P d), ∑ z ∈ I, size z ^ q * decay z ≤
        A * P^b * d^(-middleLoss k q) := by
  intro q
  obtain ⟨A,b,hA,h⟩ := paid_table k hk hk' p η t hp hη (by positivity) hs hr
  refine ⟨A,b,hA,?_⟩
  intro P d hP hd hd1 I
  refine (cost_split q I).trans (h P d _ _ hP hd hd1 ?_ ?_ ?_)
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property.1
  · intro h4 i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property.2 h4
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact w.property

#print axioms size_pos
#print axioms decay_pos
#print axioms cost_split
#print axioms costs
end PaperII.Anchors
