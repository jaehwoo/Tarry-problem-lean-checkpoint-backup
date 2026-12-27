import DFreeze

/-! II835–845. The signed reference increments a, d, x, z are
the first shear, fourth coordinate, axial and terminal translations,
respectively. All errors are in the physical coordinates. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

private theorem rel_mul_right {u a ε : ℝ} (h : |u-a| ≤ ε*|a|) (b : ℝ) :
    |u*b-a*b| ≤ ε*|a*b| := by
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem raw_L {c : Cert} {v : Gp} {ε a d : ℝ} (hc : c = .L4 ∨ c = .L5)
    (ha : |v 0-a| ≤ ε*|a|) (hb : |v 1| ≤ ε*|a*d|) (hd : |v 3-d| ≤ ε*|d|) :
    RawClose c ε ![a*d,d,1] v := by
  have h0 : |v 0*d-1*(a*d)| ≤ ε*|a*d| := by rw [one_mul]; exact rel_mul_right ha d
  have h1 : |v 1*1| ≤ ε*|a*d| := by rw [mul_one]; exact hb
  have h3 : |v 3*1-d| ≤ ε*|d| := by rw [mul_one]; exact hd
  rcases hc with rfl | rfl
  · exact ⟨h0,h1,h3,fun h => (h rfl).elim⟩
  · exact ⟨h0,h1,h3,fun _ h => (h rfl).elim⟩

theorem raw_Q {c : Cert} {v : Gp} {ε a d z : ℝ} (hc : c = .Q3 ∨ c = .Q4)
    (ha : |v 0-a| ≤ ε*|a|) (hb : |v 1| ≤ ε*|a*d|)
    (hx : |v 2| ≤ ε*|a*(d*z)|) (hd : |v 3-d| ≤ ε*|d|)
    (hy : |v 4| ≤ ε*|d*z|) (hz : |v 5-z| ≤ ε*|z|) :
    RawClose c ε ![a*(d*z),d*z,z] v := by
  have h0 : |v 0*(d*z)-1*(a*(d*z))| ≤ ε*|a*(d*z)| := by
    rw [one_mul]
    exact rel_mul_right ha (d*z)
  have h1 : |v 1*z| ≤ ε*|a*(d*z)| := by
    rw [← mul_assoc a,abs_mul,abs_mul (a*d),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h2 : |v 2-0*(a*(d*z))| ≤ ε*|a*(d*z)| := by rw [zero_mul,sub_zero]; exact hx
  have h3 := rel_mul_right hd z
  have h5 : |v 5-1*z| ≤ ε*|z| := by rw [one_mul]; exact hz
  rcases hc with rfl | rfl <;> exact ⟨h0,h1,h3,fun _ _ => ⟨h2,hy,h5⟩⟩

theorem raw_P {v : Gp} {ε d z : ℝ} (he : 0 ≤ ε)
    (hd : |v 3-d| ≤ ε*|d|) (hy : |v 4| ≤ ε*|d*z|) (hz : |v 5-z| ≤ ε*|z|) :
    RawClose .P4 ε ![1,d*z,z] v := by
  have h0 : |0*(d*z)-0*1| ≤ ε*|1| := by simpa using he
  have h1 : |0*z| ≤ ε*|1| := by simpa using he
  have h2 : |0-0*1| ≤ ε*|1| := by simpa using he
  have h5 : |v 5-1*z| ≤ ε*|z| := by rw [one_mul]; exact hz
  exact ⟨h0,h1,rel_mul_right hd z,fun _ _ => ⟨h2,hy,h5⟩⟩

theorem raw_M {v : Gp} {ε x d : ℝ} (he : 0 ≤ ε) (ha : |v 0*d| ≤ ε*|x|)
    (hb : v 1 = 0) (hx : |v 2-x| ≤ ε*|x|) (hd : |v 3-d| ≤ ε*|d|)
    (hy : v 4 = 0) (hz : |v 5| ≤ ε) :
    RawClose .M5 ε ![x,d,1] v := by
  have h0 : |v 0*d-0*x| ≤ ε*|x| := by rw [zero_mul,sub_zero]; exact ha
  have h1 : |v 1*1| ≤ ε*|x| := by
    rw [hb,zero_mul,abs_zero]
    exact mul_nonneg he (abs_nonneg _)
  have h2 : |v 2-1*x| ≤ ε*|x| := by rw [one_mul]; exact hx
  have h3 : |v 3*1-d| ≤ ε*|d| := by rw [mul_one]; exact hd
  have h4 : |v 4| ≤ ε*|d| := by rw [hy,abs_zero]; exact mul_nonneg he (abs_nonneg _)
  have h5 : |v 5-0*1| ≤ ε*|1| := by simpa using hz
  exact ⟨h0,h1,h3,fun _ _ => ⟨h2,h4,h5⟩⟩

theorem raw_R {v : Gp} {ε x d z : ℝ} (he : 0 ≤ ε) (ha : |v 0*(d*z)| ≤ ε*|x|)
    (hb : v 1 = 0) (hx : |v 2-x| ≤ ε*|x|) (hd : |v 3-d| ≤ ε*|d|)
    (hy : v 4 = 0) (hz : |v 5-z| ≤ ε*|z|) :
    RawClose .R4 ε ![x,d*z,z] v := by
  have h0 : |v 0*(d*z)-0*x| ≤ ε*|x| := by rw [zero_mul,sub_zero]; exact ha
  have h1 : |v 1*z| ≤ ε*|x| := by
    rw [hb,zero_mul,abs_zero]
    exact mul_nonneg he (abs_nonneg _)
  have h2 : |v 2-1*x| ≤ ε*|x| := by rw [one_mul]; exact hx
  have h4 : |v 4| ≤ ε*|d*z| := by rw [hy,abs_zero]; exact mul_nonneg he (abs_nonneg _)
  have h5 : |v 5-1*z| ≤ ε*|z| := by rw [one_mul]; exact hz
  exact ⟨h0,h1,rel_mul_right hd z,fun _ _ => ⟨h2,h4,h5⟩⟩

#print axioms raw_L
#print axioms raw_Q
#print axioms raw_P
#print axioms raw_M
#print axioms raw_R
end PaperII.DChart
