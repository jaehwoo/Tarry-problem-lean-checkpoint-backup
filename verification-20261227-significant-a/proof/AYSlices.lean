import AFixed

/-! Real widths already include any fixed conditioning factors.
The second shear and middle translation require coupled rounding. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.YChart

variable {A R S D E F : ℝ}

def Rect (A R S D E F : ℝ) (x : Gp) :=
  |x 0| ≤ A ∧ |x 1| ≤ R ∧ |x 2| ≤ S ∧ |x 3| ≤ D ∧ |x 4| ≤ E ∧ |x 5| ≤ F

theorem correction {s t u r a : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ a) (hu : |u| ≤ 1) (ha : a ≤ r) :
    |s-t*u| ≤ 2*r := by
  have h : |t*u| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (ht.trans ha)
  exact (abs_sub _ _).trans (by linarith only [hs,h])

theorem fine_error {u t r : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ r) (hu : |u| ≤ r⁻¹) :
    |u| ≤ 1 ∧ |-(t*u)| ≤ 1 := by
  have h : 0 < r := by linarith
  rw [abs_neg,abs_mul]
  exact ⟨hu.trans (inv_le_one_of_one_le₀ hr),
    (mul_le_mul ht hu (abs_nonneg _) h.le).trans_eq (mul_inv_cancel₀ h.ne')⟩

theorem round_last {x : Gp} {a b d e f : ℝ}
    (h : Rect A R S D E F x)
    (har : A ≤ R) (hrs : R ≤ S)
    (ma : |a| ≤ A) (mb : |b| ≤ 2*R)
    (df : |x 5-f| ≤ 1) (de : |x 4-d*(x 5-f)-e| ≤ 1) :
    |x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)| ≤ 4*S := by
  have hraw := correction h.2.2.1 ma de (har.trans hrs)
  simpa only [show (4:ℝ) = 2*2 by norm_num, mul_assoc] using
    correction hraw mb df (mul_le_mul_of_nonneg_left hrs (by norm_num : (0:ℝ) ≤ 2))

theorem rounded {x : Gp} {a b c d e f : ℝ} (N : Finset Gp)
    (hn : ![a,b,c,d,e,f] ∈ N)
    (da : |x 0-a| ≤ 1) (db : |x 1-a*(x 3-d)-b| ≤ 1)
    (dc : |x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)-c| ≤ 1)
    (dd : |x 3-d| ≤ 1) (de : |x 4-d*(x 5-f)-e| ≤ 1) (df : |x 5-f| ≤ 1) :
    Near N x := by
  refine ⟨_,hn,![x 0-a,x 1-a*(x 3-d)-b,x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)-c,
    x 3-d,x 4-d*(x 5-f)-e,x 5-f],?_,?_⟩
  · funext i
    fin_cases i <;> simp [originalUpperAffineComp]; ring
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [da,db,dc,dd,de,df]

#print axioms correction
#print axioms fine_error
#print axioms round_last
#print axioms rounded
end PaperII.YChart

