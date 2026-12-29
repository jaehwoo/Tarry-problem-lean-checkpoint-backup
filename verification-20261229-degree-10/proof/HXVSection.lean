import HXVLeftSheet
import HXVMotion
import HXVSlotTrace

section
/-! II1592–1632. The six scalar inequalities use physical,
possibly signed reference scales. The first coordinate block is
projected out for P, and only L forgets the translations. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.XVChart

def RawClose (c : Cert) (ε : ℝ) (s : Fin 3 → ℝ) (v : Gp) : Prop :=
  let z := active c v
  |z 0*s 1 - shearRate c*s 0| ≤ ε*|s 0| ∧
  |z 1*s 2| ≤ ε*|s 0| ∧
  |z 3*s 2 - s 1| ≤ ε*|s 1| ∧
  (c ≠ .L4 → c ≠ .L5 → |z 2 - axisRate c*s 0| ≤ ε*|s 0| ∧
    |z 4| ≤ ε*|s 1| ∧ |z 5 - endRate c*s 2| ≤ ε*|s 2|)

private theorem diag_product (a b : Fin 3 → ℝ) (v : Gp) :
    diagonalState a (diagonalState b v) = diagonalState (fun i => a i * b i) v := by
  funext j
  fin_cases j <;> simp [diagonalState,div_eq_mul_inv] <;> ring

theorem scaled_freeze (r : Row) {H V W : ℝ} (s : Fin 3 → ℝ) (v : Gp)
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) :
    scaled r H V W (fun i => s i / coarse r H V W i) v =
      diagonalState (fun i => (s i)⁻¹) (active r.cert v) := by
  rw [scaled,diag_product]
  have eq : (fun i => (s i / coarse r H V W i)⁻¹ * (coarse r H V W i)⁻¹) =
      (fun i => (s i)⁻¹) := by
    funext i
    rw [← mul_inv,div_mul_cancel₀ _ (coarse_ne r hH hV hW i)]
  rw [eq]

private theorem freeze_error {x y s ε : ℝ} (hs : s ≠ 0) (h : |x-y*s| ≤ ε*|s|) :
    |s⁻¹*x-y| ≤ ε := by
  have hq : s⁻¹*x-y = (x-y*s)/s := by
    rw [sub_div,mul_div_cancel_right₀ _ hs,div_eq_mul_inv,mul_comm]
  rw [hq,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hs)).mpr h

private theorem freeze_ratio {x y s u ε : ℝ} (hs : s ≠ 0)
    (h : |x*u-y*s| ≤ ε*|s|) :
    |s⁻¹/u⁻¹*x-y| ≤ ε := by
  rw [div_inv_eq_mul,mul_assoc,mul_comm u]
  exact freeze_error hs h

theorem RawClose.bound {c : Cert} {s : Fin 3 → ℝ} {v : Gp} {ε : ℝ}
    (hr : RawClose c ε s v) (hs : ∀ i, s i ≠ 0) (j : Fin 6) (hj : keep c j) :
    |diagonalState (fun i => (s i)⁻¹) (active c v) j - rates c j| ≤ ε := by
  obtain ⟨ha,hb,hd,htr⟩ := hr
  let z := active c v
  fin_cases j
  · exact freeze_ratio (hs 0) ha
  · change |(s 0)⁻¹/(s 2)⁻¹*z 1-0| ≤ ε
    exact freeze_ratio (hs 0) (by simpa only [zero_mul,sub_zero] using hb)
  · have h : c ≠ .L4 ∧ c ≠ .L5 := by simpa [keep] using hj
    exact freeze_error (hs 0) (htr h.1 h.2).1
  · change |(s 1)⁻¹/(s 2)⁻¹*z 3-1| ≤ ε
    exact freeze_ratio (hs 1) (by simpa only [one_mul] using hd)
  · have h : c ≠ .L4 ∧ c ≠ .L5 := by simpa [keep] using hj
    change |(s 1)⁻¹*z 4-0| ≤ ε
    exact freeze_error (hs 1) (by simpa only [zero_mul,sub_zero] using (htr h.1 h.2).2.1)
  · have h : c ≠ .L4 ∧ c ≠ .L5 := by simpa [keep] using hj
    exact freeze_error (hs 2) (htr h.1 h.2).2.2

theorem freeze_close {r : Row} {K : ℕ} {P A H V W ε : ℝ} {s : Fin 3 → ℝ} {v : ℝ → Gp}
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    (hs : ∀ i, TwoSidedPowerBound P A (s i / coarse r H V W i))
    (he : 0 ≤ ε) (he1 : ε ≤ 1) (heK : 2000*ε ≤ P^(-(K:ℝ)))
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 4, RawClose r.cert ε s (v t)) :
    RateClose r K P A H V W v := by
  refine ⟨fun i => s i / coarse r H V W i,ε,hs,he,he1,heK,?_⟩
  intro t ht j hj
  rw [scaled_freeze r s (v t) hH hV hW]
  exact (hr t ht).bound (fun i h => (hs i).1 (by rw [h,zero_div])) j hj

#print axioms scaled_freeze
#print axioms RawClose.bound
#print axioms freeze_close
#print axioms diag_product
#print axioms freeze_error
#print axioms freeze_ratio
end PaperII.XVChart
end

/-! II1592–1632. The signed reference increments a, d, x, z are
the first shear, fourth coordinate, axial and terminal translations,
respectively. All errors are in the physical coordinates. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.XVChart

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

theorem raw_Q {c : Cert} {v : Gp} {ε a d z : ℝ} (hc : c = .Q3 ∨ c = .Q4 ∨ c = .Q3T ∨ c = .Q4S)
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
  rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨h0,h1,h3,fun _ _ => ⟨h2,hy,h5⟩⟩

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
#print axioms rel_mul_right
end PaperII.XVChart
end

/-! II1592–1632. Signed diagonal references at a single sample.
Only principal rates enter the conditioning estimate. The residual
conditions measure all other active rates in these same coordinates. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.XVChart

def referenceScale (c : Cert) (v : Gp) : Fin 3 → ℝ :=
  match c with
  | .L4 | .L5 => ![v 0*v 3,v 3,1]
  | .Q3 | .Q4 | .Q3T | .Q4S => ![v 0*(v 3*v 5),v 3*v 5,v 5]
  | .P4 => ![1,v 3*v 5,v 5]
  | .M5 => ![v 2,v 3,1]
  | .R4 => ![v 2,v 3*v 5,v 5]

def Residual (c : Cert) (ε : ℝ) (v : Gp) : Prop :=
  match c with
  | .L4 | .L5 => |v 1| ≤ ε*|v 0*v 3|
  | .Q3 | .Q4 | .Q3T | .Q4S => |v 1| ≤ ε*|v 0*v 3| ∧ |v 2| ≤ ε*|v 0*(v 3*v 5)| ∧
      |v 4| ≤ ε*|v 3*v 5|
  | .P4 => |v 4| ≤ ε*|v 3*v 5|
  | .M5 => |v 0*v 3| ≤ ε*|v 2| ∧ v 1 = 0 ∧ v 4 = 0 ∧ |v 5| ≤ ε
  | .R4 => |v 0*(v 3*v 5)| ≤ ε*|v 2| ∧ v 1 = 0 ∧ v 4 = 0

theorem residual_close {c : Cert} {ε : ℝ} {v : Gp} (he : 0 ≤ ε) (hr : Residual c ε v) :
    RawClose c ε (referenceScale c v) v := by
  have self (i : Fin 6) : |v i - v i| ≤ ε*|v i| := by
    rw [sub_self,abs_zero]
    exact mul_nonneg he (abs_nonneg _)
  cases c
  · exact raw_L (Or.inl rfl) (self 0) hr (self 3)
  · exact raw_Q (Or.inl rfl) (self 0) hr.1 hr.2.1 (self 3) hr.2.2 (self 5)
  · exact raw_P he (self 3) hr (self 5)
  · exact raw_M he hr.1 hr.2.1 (self 2) (self 3) hr.2.2.1 hr.2.2.2
  · exact raw_L (Or.inr rfl) (self 0) hr (self 3)
  · exact raw_R he hr.1 hr.2.1 (self 2) (self 3) hr.2.2 (self 5)
  · exact raw_Q (Or.inr (Or.inl rfl)) (self 0) hr.1 hr.2.1 (self 3) hr.2.2 (self 5)
  · exact raw_Q (Or.inr (Or.inr (Or.inl rfl))) (self 0) hr.1 hr.2.1 (self 3) hr.2.2 (self 5)
  · exact raw_Q (Or.inr (Or.inr (Or.inr rfl))) (self 0) hr.1 hr.2.1 (self 3) hr.2.2 (self 5)

/-- Denominators of the principal rates. In the small-u cubic branch
the first denominator is u itself, even though its original width is one. -/
def referenceUnit (r : Row) (H u w : ℝ) : Gp :=
  match r with
  | .shear | .shearQ => ![H,0,H,H,0,max 1 w]
  | .terminal => ![max 1 u,0,H,H,0,H]
  | .mixedR => ![max 1 u,0,H,H,0,w]
  | .mixedQ | .mixedSmall => ![u,0,H,H,0,w]
  | .terminalQ | .mixed | .mixedL => ![max 1 u,0,H,H,0,max 1 w]

def PrincipalSize (c : Cert) (P B : ℝ) (v : Gp) : Prop :=
  let ok := TwoSidedPowerBound P B
  match c with
  | .L4 | .L5 => ok (v 0) ∧ ok (v 3)
  | .Q3 | .Q4 | .Q3T | .Q4S => ok (v 0) ∧ ok (v 3) ∧ ok (v 5)
  | .P4 => ok (v 3) ∧ ok (v 5)
  | .M5 => ok (v 2) ∧ ok (v 3)
  | .R4 => ok (v 2) ∧ ok (v 3) ∧ ok (v 5)

def ReferenceSize (r : Row) (P B H u w : ℝ) (v : Gp) : Prop :=
  PrincipalSize r.cert P B (v / referenceUnit r H u w)

theorem reference_unit {r : Row} {H u w C : ℝ} (hr : r.regime C H u w) :
    coarse r H (r.band u w) (max 1 w) = referenceScale r.cert (referenceUnit r H u w) := by
  cases r <;> simp only [Row.regime] at hr
  case' mixedR => rw [max_eq_right hr.1]
  case' mixedQ => simp only [Row.band,max_eq_right hr.1,max_eq_right hr.2]
  case' mixedSmall => rw [max_eq_right hr.2.1]
  all_goals
    ext i
    fin_cases i <;>
      simp [referenceUnit,referenceScale,Row.cert,coarse,Row.sx,Row.sy,Row.sz,Row.band] <;> ring

theorem reference_div (c : Cert) (v p : Gp) (i : Fin 3) :
    referenceScale c v i / referenceScale c p i = referenceScale c (v/p) i := by
  cases c <;> fin_cases i <;> simp [referenceScale,div_eq_mul_inv,mul_inv] <;> ring

theorem principal_size {c : Cert} {P B : ℝ} {v : Gp} (hP : 2 ≤ P) (hB : 0 ≤ B)
    (hs : PrincipalSize c P B v) (i : Fin 3) :
    TwoSidedPowerBound P (B+B+B) (referenceScale c v i) := by
  have hp : 1 ≤ P := one_le_two.trans hP
  have hp' := zero_lt_one.trans_le hp
  let ok := TwoSidedPowerBound P B
  let goal := TwoSidedPowerBound P (B+B+B)
  have single {x : ℝ} (h : ok x) : goal x :=
    TwoSidedPowerBound.mono h hp (by linarith only [hB])
  have pair {x y : ℝ} (h : ok x) (k : ok y) : goal (x*y) :=
    (TwoSidedPowerBound.mul hp' h k).mono hp (by linarith only [hB])
  have triple {x y z : ℝ} (h : ok x) (k : ok y) (l : ok z) : goal (x*(y*z)) := by
    rw [← mul_assoc]
    exact (TwoSidedPowerBound.mul hp' h k).mul hp' l
  have unit : goal 1 := single ((TwoSidedPowerBound.one P).mono hp hB)
  cases c <;> simp only [PrincipalSize] at hs
  · fin_cases i
    · exact pair hs.1 hs.2
    · exact single hs.2
    · exact unit
  · fin_cases i
    · exact triple hs.1 hs.2.1 hs.2.2
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2
  · fin_cases i
    · exact unit
    · exact pair hs.1 hs.2
    · exact single hs.2
  · fin_cases i
    · exact single hs.1
    · exact single hs.2
    · exact unit
  · fin_cases i
    · exact pair hs.1 hs.2
    · exact single hs.2
    · exact unit
  · fin_cases i
    · exact single hs.1
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2
  · fin_cases i
    · exact triple hs.1 hs.2.1 hs.2.2
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2
  · fin_cases i
    · exact triple hs.1 hs.2.1 hs.2.2
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2
  · fin_cases i
    · exact triple hs.1 hs.2.1 hs.2.2
    · exact pair hs.2.1 hs.2.2
    · exact single hs.2.2

theorem reference_size {r : Row} {P B H u w C : ℝ} {v : Gp} (hP : 2 ≤ P) (hB : 0 ≤ B)
    (hreg : r.regime C H u w) (hs : ReferenceSize r P B H u w v) :
    ∀ i, TwoSidedPowerBound P (B+B+B)
      (referenceScale r.cert v i / coarse r H (r.band u w) (max 1 w) i) := by
  intro i
  rw [reference_unit hreg,reference_div]
  exact principal_size hP hB hs i

#print axioms residual_close
#print axioms reference_unit
#print axioms reference_div
#print axioms principal_size
#print axioms reference_size
end PaperII.XVChart
end

/-! II1592–1632. Relative variation on the rescaled interval, with the
reference comparison imposed only at time zero. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.XVChart

def Rel (ε a b : ℝ) : Prop := |a-b| ≤ ε*|b|

theorem Rel.mul {ε a b : ℝ} (h : Rel ε a b) (c : ℝ) : Rel ε (c*a) (c*b) := by
  unfold Rel
  rw [← mul_sub,abs_mul,abs_mul,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

theorem Rel.bound {ε a b : ℝ} (h : Rel ε a b) (he : ε ≤ 1) : |a| ≤ 2*|b| := by
  have ha := abs_add_le (a-b) b
  rw [sub_add_cancel] at ha
  unfold Rel at h
  linarith only [ha,h,mul_le_mul_of_nonneg_right he (abs_nonneg b)]

theorem rel_of_jet {f d : ℝ → ℝ} {D H U ε : ℝ}
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt f (D*d t) (Set.Icc 0 4) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ (2*U/H)*(U*|f 0|))
    (hsmall : 8*|D| *U^2 ≤ ε*H) (hH : 0 < H) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, Rel ε (f t) (f 0) := by
  let C := |D| *((2*U/H)*(U*|f 0|))
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _)
    ((abs_nonneg (d 0)).trans (hb 0 ⟨le_rfl,by norm_num⟩))
  have hD (t : ℝ) (ht : t ∈ Set.Ico 0 4) : ‖D*d t‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t (Set.Ico_subset_Icc_self ht)) (abs_nonneg _)
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f':=fun y => D*d y) hd hD t ht
  rw [Real.norm_eq_abs,sub_zero] at h
  refine (h.trans (mul_le_mul_of_nonneg_left ht.2 hC)).trans ?_
  calc
    C*4 = (8*|D| *U^2/H)*|f 0| := by unfold C; ring
    _ ≤ ε*|f 0| := mul_le_mul_of_nonneg_right ((div_le_iff₀ hH).mpr hsmall) (abs_nonneg _)

private theorem rel_diagonal {ε : ℝ} {a b : Gp} (c : Cert) (s : Fin 3 → ℝ)
    (h : ∀ j, Rel ε (a j) (b j)) (j : Fin 6) :
    Rel ε (diagonalState s (active c a) j) (diagonalState s (active c b) j) := by
  have ha (i : Fin 6) : Rel ε (active c a i) (active c b i) := by
    by_cases hc : c = .P4
    · have hz : Rel ε 0 0 := by simp [Rel]
      fin_cases i <;> simp only [active,if_pos hc]
      · exact hz
      · exact hz
      · exact hz
      · exact h 3
      · exact h 4
      · exact h 5
    · simpa only [active,if_neg hc] using h i
  fin_cases j
  · exact (ha 0).mul (s 0 / s 1)
  · exact (ha 1).mul (s 0 / s 2)
  · exact (ha 2).mul (s 0)
  · exact (ha 3).mul (s 1 / s 2)
  · exact (ha 4).mul (s 1)
  · exact (ha 5).mul (s 2)

theorem reference_close {r : Row} {K : ℕ} {P A H V W ε : ℝ} {s : Fin 3 → ℝ} {v : ℝ → Gp}
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    (hs : ∀ i, TwoSidedPowerBound P A (s i / coarse r H V W i))
    (he : 0 ≤ ε) (he1 : 3*ε ≤ 1) (heK : 6000*ε ≤ P^(-(K:ℝ)))
    (hr : RawClose r.cert ε s (v 0))
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, Rel ε (v t j) (v 0 j)) :
    RateClose r K P A H V W v := by
  refine ⟨fun i => s i / coarse r H V W i,3*ε,hs,by positivity,he1,by linarith only [heK],?_⟩
  intro t ht j hj
  rw [scaled_freeze r s (v t) hH hV hW]
  let z := fun y => diagonalState (fun i => (s i)⁻¹) (active r.cert (v y)) j
  have h0 : |z 0 - rates r.cert j| ≤ ε :=
    hr.bound (fun i h => (hs i).1 (by rw [h,zero_div])) j hj
  have hz : |z 0| ≤ 2 := by
    have ha := abs_add_le (z 0 - rates r.cert j) (rates r.cert j)
    rw [sub_add_cancel] at ha
    linarith only [ha,h0,he1,model_rate_bound r.cert j]
  have hvar : |z t - z 0| ≤ ε*|z 0| :=
    rel_diagonal r.cert (fun i => (s i)⁻¹) (hv t ht) j
  change |z t - rates r.cert j| ≤ 3*ε
  exact (abs_sub_le (z t) (z 0) (rates r.cert j)).trans
    (by linarith only [h0,hvar,mul_le_mul_of_nonneg_left hz he])

#print axioms Rel.mul
#print axioms Rel.bound
#print axioms rel_of_jet
#print axioms reference_close
#print axioms rel_diagonal
end PaperII.XVChart
end
end

section
/-! II1592–1632. Ratios of coarse scales on one key are at most four.
In the last row the first active index belongs to the product uw. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.XVChart.Tag

def scale (r : Row) (H V W : ℝ) : Fin 3 → ℝ :=
  ![r.sx H V W,r.sy H W,r.sz H W]

theorem twice {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : index x = index y) : x ≤ 2*y := by
  have h := (index_bounds hx).2
  change DChart.index x = DChart.index y at he
  rw [he,pow_succ,mul_comm] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (index_bounds hy).1 (by norm_num))

theorem active_scale (r : Row) {H V W V' W' : ℝ}
    (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (h1 : first r V = first r V') (h2 : second r W = second r W') :
    ∀ j, scale r H V W j ≤ 4 * scale r H V' W' j := by
  have hh := zero_le_one.trans hH
  have hw := zero_le_one.trans hW
  have hv' := zero_le_one.trans hV'
  have hw' := zero_le_one.trans hW'
  have h1' (h : index V = index V') : H*V ≤ 4*(H*V') := by
    linarith only [mul_le_mul_of_nonneg_left (twice hV hV' h) hh,show 0 ≤ H*V' by positivity]
  have h2' (h : index W = index W') : H*W ≤ 4*(H*W') ∧ H^2*W ≤ 4*(H^2*W') ∧ W ≤ 4*W' := by
    have ht := twice hW hW' h
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ht hh,show 0 ≤ H*W' by positivity],
      by linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg H),show 0 ≤ H^2*W' by positivity],
      by linarith only [ht,hw']⟩
  have h12 (h : index V = index V') (k : index W = index W') :
      H*V*W ≤ 4*(H*V'*W') := by
    calc
      _ ≤ H*(2*V')*(2*W') :=
        mul_le_mul (mul_le_mul_of_nonneg_left (twice hV hV' h) hh)
          (twice hW hW' k) hw (by positivity)
      _ = _ := by ring
  have h00 : (1:ℝ) ≤ 4*1 := by norm_num
  have h01 : H ≤ 4*H := by linarith
  have h02 : H^2 ≤ 4*H^2 := by linarith [sq_nonneg H]
  intro j
  cases r <;> norm_num [first,second,Row.a,Row.b] at h1 h2 <;>
    fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h1' h1 | exact (h2' h2).1
          | exact (h2' h2).2.1 | exact (h2' h2).2.2 | exact h12 h1 h2

private theorem scale_pos (r : Row) {H V W : ℝ} (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) :
    ∀ j, 0 < scale r H V W j := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos (zero_lt_one.trans_le hH)
    (zero_lt_one.trans_le hV) (zero_lt_one.trans_le hW)
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · exact hz

private theorem ratio_bound {P x y : ℝ} (hP : 2 ≤ P) (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ 4*y) (h₂ : y ≤ 4*x) : TwoSidedPowerBound P 2 (x/y) := by
  have hp : (4:ℝ) ≤ P^(2:ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  refine ⟨by positivity,?_,?_⟩
  · rw [abs_of_pos (by positivity)]
    exact ((div_le_iff₀ hy).mpr h₁).trans hp
  · rw [inv_div,abs_of_pos (by positivity)]
    exact ((div_le_iff₀ hx).mpr h₂).trans hp

private theorem diag_mul (s t : Fin 3 → ℝ) (x : Gp) :
    diagonalState s (diagonalState t x) = diagonalState (fun j => s j * t j) x := by
  funext i
  fin_cases i <;> simp [diagonalState,div_eq_mul_inv] <;> ring

theorem retarget (r : Row) {K : ℕ} {P A H V W V' W' : ℝ} {p : Fin r.cert.m → Gp}
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (h1 : first r V = first r V') (h2 : second r W = second r W')
    (hn : Normal r K P A H V W p) :
    Normal r K P (A+2) H V' W' p := by
  obtain ⟨s,h,hs,hh,he⟩ := hn
  let x := scale r H V W
  let y := scale r H V' W'
  have hx : ∀ j, 0 < x j := scale_pos r hH hV hW
  have hy : ∀ j, 0 < y j := scale_pos r hH hV' hW'
  have hr (j) : TwoSidedPowerBound P 2 (x j / y j) := ratio_bound hP (hx j) (hy j)
    (active_scale r hH hV hW hV' hW' h1 h2 j)
    (active_scale r hH hV' hW' hV hW h1.symm h2.symm j)
  let t := fun j => s j * (x j / y j)
  have ht : ∀ j, TwoSidedPowerBound P (A+2) (t j) :=
    fun j => (hs j).mul (by linarith) (hr j)
  have heq : (fun j => y j * t j) = (fun j => x j * s j) := by
    funext j
    change y j * (s j * (x j / y j)) = x j * s j
    rw [mul_left_comm,mul_div_cancel₀ _ (hy j).ne',mul_comm]
  refine ⟨t,h,ht,hh,?_⟩
  change LinearAgreement r.cert p (fun i => diagonalState y (diagonalState t (h i)))
  change LinearAgreement r.cert p (fun i => diagonalState x (diagonalState s (h i))) at he
  simp only [diag_mul,heq] at he ⊢
  exact he

#print axioms twice
#print axioms active_scale
#print axioms retarget
#print axioms diag_mul
#print axioms ratio_bound
#print axioms scale_pos
end PaperII.XVChart.Tag
end

/-! II1592–1632. The unindexed first-shear width can cost H, as can
the unindexed terminal width. Set those widths to H. On mixedSmall
keep an actual pair, even when the two dyadic indices are equal. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.XVChart.Tag

def fixedU (r : Row) (H u : ℝ) : ℝ := match r with
  | .shear | .shearQ => H
  | _ => u

def fixedW (r : Row) (H w : ℝ) : ℝ := match r with
  | .terminal => H
  | _ => w

def adjust (H : ℝ) (d : Choice) : Choice :=
  ⟨d.row,fixedU d.row H d.u,fixedW d.row H d.w,d.q⟩

theorem same_key (H : ℝ) (d : Choice) : (adjust H d).key = d.key := by
  rcases d with ⟨r,u,w,q⟩
  cases r <;> norm_num [adjust,Choice.key,bandKey,Choice.V,Choice.W,Row.band,
    fixedU,fixedW,first,second,Row.a,Row.b,show Row.terminal ≠ Row.mixedR by decide,
    show Row.terminal ≠ Row.mixedSmall by decide]

theorem same_regime {C D H : ℝ} (hH : 1 ≤ H) (hc : 1 ≤ C) (hcd : C ≤ D)
    (d : Choice) (h : d.row.regime C H d.u d.w) :
    (adjust H d).row.regime D H (adjust H d).u (adjust H d).w := by
  have hd : 1 ≤ D := hc.trans hcd
  have hh := le_mul_of_one_le_left (zero_le_one.trans hH) hd
  rcases d with ⟨r,u,w,q⟩
  cases r <;> simp only [adjust,Row.regime,fixedU,fixedW,max_eq_right hH] at h ⊢
  · exact ⟨hh,h.2.trans hcd⟩
  · exact hh
  · exact ⟨h.1.trans hcd,hh⟩
  · exact h.trans (mul_le_mul_of_nonneg_right hcd (le_trans zero_le_one (le_max_left _ _)))
  · exact ⟨h.1.trans hcd,h.2.trans hcd⟩
  · exact h.trans hcd
  · exact ⟨h.1,h.2.trans hcd⟩
  · exact h
  · exact h

private theorem widths (r : Row) {C H u w v z : ℝ}
    (hc : 2 ≤ C) (hH : 1 ≤ H) (hu : 0 ≤ u) (hr : r.regime C H u w)
    (h1 : first r (r.band u w) = first r (r.band v z))
    (h2 : second r (max 1 w) = second r (max 1 z)) :
    max 1 u ≤ C * max 1 (fixedU r H v) ∧ max 1 w ≤ C * max 1 (fixedW r H z) := by
  have hc0 : 0 ≤ C := by linarith
  have h₁ (x : ℝ) : C ≤ C * max 1 x :=
    le_mul_of_one_le_right hc0 (le_max_left _ _)
  have h₂ (x y : ℝ) (he : index (max 1 x) = index (max 1 y)) :
      max 1 x ≤ C * max 1 y :=
    (twice (le_max_left _ _) (le_max_left _ _) he).trans
      (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (le_max_left _ _)))
  cases r <;> norm_num [first,second,Row.a,Row.b,Row.band] at h1 h2 <;>
    simp only [Row.regime,fixedU,fixedW,max_eq_right hH] at hr ⊢
  · exact ⟨hr.1,hr.2.trans (h₁ _)⟩
  · exact ⟨hr,h₂ _ _ h2⟩
  · exact ⟨hr.1.trans (h₁ _),hr.2⟩
  · exact ⟨h₂ _ _ h1,h₂ _ _ h2⟩
  · exact ⟨hr.1.trans (h₁ _),hr.2.trans (h₁ _)⟩
  · exact ⟨h₂ _ _ h1,hr.trans (h₁ _)⟩
  · have hu' : u ≤ C := (le_mul_of_one_le_right hu hr.1).trans hr.2
    exact ⟨(max_le (by linarith) hu').trans (h₁ _),h₂ _ _ h2⟩
  · exact ⟨h₂ _ _ h1,h₂ _ _ h2⟩
  · have h : max 1 u ≤ C := max_le (by linarith) (hr.1.le.trans (by linarith))
    exact ⟨h.trans (h₁ _),h₂ _ _ h2⟩

theorem wider_box {P H U W V Z : ℝ} {b c : ℕ} {x : Gp}
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hW : 1 ≤ W) (hV : 1 ≤ V) (hZ : 1 ≤ Z)
    (hu : U ≤ P^c*V) (hw : W ≤ P^c*Z)
    (h : Fits (P^b) (DBox H U W) x) : Fits (P^(b+c+c)) (DBox H V Z) x := by
  have hp : 0 < P := by linarith
  have hc : 1 ≤ P^c := one_le_pow₀ (by linarith)
  have hH0 := zero_le_one.trans hH
  have hW0 := zero_le_one.trans hW
  have hV0 := zero_le_one.trans hV
  have hZ0 := zero_le_one.trans hZ
  have hu' := hu.trans (le_mul_of_one_le_left (by positivity) hc)
  have hw' := hw.trans (le_mul_of_one_le_left (by positivity) hc)
  have hh : H ≤ P^c*(P^c*H) := (le_mul_of_one_le_left hH0 hc).trans
    (le_mul_of_one_le_left (by positivity) hc)
  intro i
  apply (h i).trans
  rw [pow_add,pow_add,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  fin_cases i
  · exact hu'
  · change H*U ≤ P^c*(P^c*(H*V))
    exact (mul_le_mul_of_nonneg_left hu' hH0).trans_eq (by ring)
  · change H*U*W ≤ P^c*(P^c*(H*V*Z))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu hH0) hw hW0
      (by positivity)).trans_eq (by ring)
  · exact hh
  · change H*W ≤ P^c*(P^c*(H*Z))
    exact (mul_le_mul_of_nonneg_left hw' hH0).trans_eq (by ring)
  · exact hw'

def levels (spacing : Row → ℝ) (k : Fin 2) (d : Choice) : Prop :=
  ∀ i, d.q i = (if k = 0 then (1:ℝ) else -1) * ((i.val:ℝ)+1) * spacing d.row

theorem transfer {P H A : ℝ} {b c a K f : ℕ} {x : CoefficientSpace 10}
    {d d' : Choice} {spacing : Row → ℝ} {k : Fin 2}
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hc : 2 ≤ P^c)
    (hr : d.row.regime (P^c) H d.u d.w) (hr' : d'.row.regime (P^c) H d'.u d'.w)
    (hu : 0 ≤ d.u) (hq : levels spacing k d) (hq' : levels spacing k d')
    (hk : d.key = d'.key) (ht : LeftWitness d K f b a A P H x) :
    LeftWitness (adjust H d') K f (b+c+c) a (A+2) P H x := by
  have hc' : 1 ≤ P^c := by linarith
  have hk' := hk.trans (same_key H d').symm
  have hr₀ := same_regime hH hc' le_rfl d' hr'
  rcases d with ⟨r,u,w,q⟩
  rcases d' with ⟨r',v,z,l⟩
  have he : r = r' := congrArg Prod.fst hk
  subst r'
  have heq : q = l := funext fun i => (hq i).trans (hq' i).symm
  subst l
  have h1 : first r (r.band u w) = first r (r.band v z) :=
    congrArg (fun k : Row × ℕ × ℕ => k.2.1) hk
  have h2 : second r (max 1 w) = second r (max 1 z) :=
    congrArg (fun k : Row × ℕ × ℕ => k.2.2) hk
  obtain ⟨hu',hw'⟩ := widths r hc hH hu hr h1 h2
  obtain ⟨g,h,p,hwin,hzero,hfit,⟨p₀,hn,hcmp⟩,h0,hm⟩ := ht
  refine ⟨g,h,p,hwin,hzero,?_,⟨p₀,?_,hcmp⟩,h0,hm⟩
  · exact fun i => ⟨wider_box hP hH (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      hu' hw' (hfit i).1,(hfit i).2⟩
  · exact retarget r hP hH (r.band_one hr) (le_max_left _ _) (r.band_one hr₀)
      (le_max_left _ _) (congrArg (fun k : Row × ℕ × ℕ => k.2.1) hk')
      (congrArg (fun k : Row × ℕ × ℕ => k.2.2) hk') hn

#print axioms same_key
#print axioms same_regime
#print axioms wider_box
#print axioms transfer
#print axioms widths
end PaperII.XVChart.Tag
end

/-! II1592–1632. The active dyadic indices, one spacing per row and
the sign of the section suffice to assemble the sampling cover. -/
noncomputable section
open PaperI
namespace PaperII.XVChart

def PointwiseLeft (K f b c a : ℕ) (A P H : ℝ) (U : Set (CoefficientSpace 10)) : Prop :=
  ∃ spacing : Row → ℝ, ∀ Z ∈ U, ∃ (d : Choice) (σ : ℝ),
    σ*σ = 1 ∧ (∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing d.row) ∧
    0 ≤ d.u ∧ 0 ≤ d.w ∧ d.u ≤ P^c*H ∧ d.w ≤ P^c*H ∧
    d.row.regime (P^c) H d.u d.w ∧ LeftWitness d K f b a A P H Z

namespace Tag
variable {K f b c a : ℕ} {A P H : ℝ} {U : Set (CoefficientSpace 10)}

def Good (spacing : Row → ℝ) (C H : ℝ) (k : Fin 2) (d : Choice) : Prop :=
  levels spacing k d ∧ 0 ≤ d.u ∧ 0 ≤ d.w ∧ d.u ≤ C*H ∧ d.w ≤ C*H ∧
    d.row.regime C H d.u d.w

theorem sign_code (spacing : Row → ℝ) (d : Choice) (σ : ℝ) (hs : σ*σ = 1)
    (hq : ∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing d.row) :
    ∃ k : Fin 2, levels spacing k d := by
  have h : (σ-1)*(σ+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h|h
  · have hr : σ = 1 := by linarith
    subst σ
    exact ⟨0,hq⟩
  · have hr : σ = -1 := by linarith
    subst σ
    refine ⟨1,fun i => ?_⟩
    simpa only [if_neg (by decide : (1:Fin 2) ≠ 0)] using hq i

private theorem index_mono {x y : ℝ} (h : x ≤ y) : index x ≤ index y :=
  Nat.log_mono_right (Nat.floor_mono h)

private theorem size {C H : ℝ} {k : Fin 2} {d : Choice} {s : Row → ℝ}
    (hc : 1 ≤ C) (hH : 1 ≤ H) (hg : Good s C H k d) :
    d.key.2.1 ≤ index (C*H) ∧ d.key.2.2 ≤ index (C*H) := by
  obtain ⟨_,_,hw,hu',hw',hr⟩ := hg
  have h₁ := one_le_mul_of_one_le_of_one_le hc hH
  have hW : d.W ≤ C*H := max_le h₁ hw'
  have hV : d.V ≤ C*H := by
    rcases d with ⟨r,u,w,q⟩
    cases r <;> simp only [Choice.V,Row.band] <;> try exact max_le h₁ hu'
    have h : u < 1 := hr.1
    exact (mul_le_of_le_one_left hw h.le).trans hw'
  constructor
  · change first d.row d.V ≤ _
    unfold first
    split
    · exact index_mono hV
    · exact Nat.zero_le _
  · change second d.row d.W ≤ _
    unfold second
    split
    · exact index_mono hW
    · exact Nat.zero_le _

abbrev Code := (Row × ℕ × ℕ) × Fin 2

def occupied (s : Row → ℝ) (K f b c a : ℕ) (A P H : ℝ)
    (U : Set (CoefficientSpace 10)) : Set Code :=
  {z | ∃ d : Choice, d.key = z.1 ∧ Good s (P^c) H z.2 d ∧
    ∃ Z ∈ U, LeftWitness d K f b a A P H Z}

theorem finite_occupied (s : Row → ℝ) (hc : 1 ≤ P^c) (hH : 1 ≤ H) :
    (occupied s K f b c a A P H U).Finite := by
  let R := Finset.range (index (P^c*H) + 1)
  let T : Finset Code := (Finset.univ ×ˢ (R ×ˢ R)) ×ˢ Finset.univ
  refine T.finite_toSet.subset ?_
  rintro ⟨z,k⟩ ⟨d,hk,hg,_⟩
  change d.key = z at hk
  subst z
  obtain ⟨h1,h2⟩ := size hc hH hg
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
      Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩⟩,Finset.mem_univ _⟩

#print axioms size
#print axioms index_mono
end Tag
open Tag

theorem left_cover_of_pointwise {K f b c e a : ℕ} {A P Q H : ℝ} {U : Set (CoefficientSpace 10)}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hH : 1 ≤ H) (hc : 1 ≤ c) (he : c ≤ e)
    (h : PointwiseLeft K f b c a A P H U) :
    LeftCover K f (b+c+c) e a (A+2) P Q H U := by
  classical
  obtain ⟨s,hpoint⟩ := h
  have h2 : 2 ≤ P^c := hP.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ P) hc)
  have h1 : 1 ≤ P^c := by linarith
  have hPQ : P^c ≤ Q^e := (pow_le_pow_left₀ (by linarith) hQ c).trans
    (pow_le_pow_right₀ (by linarith) he)
  let S := occupied s K f b c a A P H U
  have hf : S.Finite := finite_occupied s h1 hH
  letI := hf.fintype
  let n := Fintype.card ↥S
  let φ : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
  have rep (i : Fin n) : ∃ d : Choice, d.key = (φ i).val.1 ∧ Good s (P^c) H (φ i).val.2 d := by
    obtain ⟨d,hd,hg,_⟩ := (φ i).property
    exact ⟨d,hd,hg⟩
  choose D hk hg using rep
  refine ⟨n,2,fun i => adjust H (D i),fun i => (φ i).val.2,?_,?_,?_,?_,?_⟩
  · simpa using h2.trans hPQ
  · intro i j hkey htag
    apply φ.injective
    apply Subtype.ext
    refine Prod.ext ?_ htag
    exact ((same_key H (D i)).trans (hk i)).symm.trans
      (hkey.trans ((same_key H (D j)).trans (hk j)))
  · intro i
    exact same_regime hH h1 hPQ _ (hg i).2.2.2.2.2
  · intro i _
    have hw := (hg i).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hPQ (zero_le_one.trans hH))
    have hH' := le_mul_of_one_le_left (zero_le_one.trans hH) (h1.trans hPQ)
    change fixedW (D i).row H (D i).w ≤ Q^e*H
    cases (D i).row <;> first | exact hw | exact hH'
  · intro Z hZ
    obtain ⟨d,σ,hσ,hq,hu,hw,hu',hw',hr,ht⟩ := hpoint Z hZ
    obtain ⟨k,hk'⟩ := sign_code s d σ hσ hq
    have hz : (d.key,k) ∈ S := ⟨d,rfl,⟨hk',hu,hw,hu',hw',hr⟩,Z,hZ,ht⟩
    obtain ⟨i,hi⟩ := φ.surjective ⟨(d.key,k),hz⟩
    have heq : (D i).key = d.key := (hk i).trans (congrArg (fun x : ↥S => x.val.1) hi)
    have htag : (φ i).val.2 = k := congrArg (fun x : ↥S => x.val.2) hi
    have hlevels := (hg i).1
    rw [htag] at hlevels
    exact ⟨i,transfer hP hH h2 hr (hg i).2.2.2.2.2 hu hk' hlevels heq.symm ht⟩

#print axioms Tag.sign_code
#print axioms Tag.finite_occupied
#print axioms left_cover_of_pointwise
end PaperII.XVChart
end

/-! II1592–1632. In sample time the velocity includes the signed spacing.
The section is measured from the unchanged original frame, even at time
zero. Only the determinant comparison is made on the moved relative path. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.XVChart

def gridChoice (r : Row) (u w σ δ : ℝ) : Choice :=
  ⟨r,u,w,fun i => σ*((i.val:ℝ)+1)*δ⟩

def SampleRates (K c : ℕ) (A P H : ℝ) (r : Row) (u w : ℝ) (x : ℝ → Gp) : Prop :=
  ∃ (v : ℝ → Gp) (b e db de : ℝ → ℝ),
    (∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 4,
      |v t 0| ≤ P^c*max 1 u ∧ |v t 1| ≤ P^c*H ∧ |v t 2| ≤ P^c*H ∧
      |v t 3| ≤ P^c*H ∧ |v t 4| ≤ P^c*H ∧ |v t 5| ≤ P^c*max 1 w) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 4, |b t| ≤ P^c ∧ |e t| ≤ P^c ∧
      HasDerivWithinAt b (db t) (Set.Icc (0:ℝ) 4) t ∧
      HasDerivWithinAt e (de t) (Set.Icc (0:ℝ) 4) t) ∧
    RateClose r K P A H (r.band u w) (max 1 w)
      (fun t => movedRate (v t) (b t) (e t) (db t) (de t))

def ShortRates (K c : ℕ) (A P H : ℝ) (spacing : Row → ℝ) (f : ℝ → Gp) : Prop :=
  ∃ (r : Row) (u w : ℝ), 0 < spacing r ∧ spacing r * 4 ≤ H/2 ∧
    0 ≤ u ∧ 0 ≤ w ∧ u ≤ P^c*H ∧ w ≤ P^c*H ∧ r.regime (P^c) H u w ∧
    SampleRates K c A P H r u w (fun t => f (spacing r * t))

theorem node_room (r : Row) (i : Fin (r.cert.m - 1)) :
    (i.val:ℝ)+1 ∈ Set.Icc (0:ℝ) 4 := by
  have h := Cert.arities r.cert
  exact ⟨by positivity,by exact_mod_cast (show i.val+1 ≤ 4 by omega)⟩

theorem gauge_bound {b e C : ℝ} (hb : |b| ≤ C) (he : |e| ≤ C) : ‖gauge b e‖ ≤ C := by
  have hc := (abs_nonneg _).trans hb
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  fin_cases i <;> simp [gauge,Real.norm_eq_abs,hb,he,hc]

theorem moving_bound {b e P : ℝ} {c : ℕ} {z : Gp} (hP : 2 ≤ P)
    (hz : ‖z‖ ≤ 1/2) (hb : |b| ≤ P^c) (he : |e| ≤ P^c) : ‖moving z b e‖ ≤ P^(c+2) := by
  have h1 : 1 ≤ P^c := one_le_pow₀ (by linarith)
  have h2 : 4*P^c ≤ P^(c+2) := by
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hg := gauge_bound (b:=-b) (e:=-e) ((abs_neg b).le.trans hb) ((abs_neg e).le.trans he)
  exact (prod_bound hz hg).trans (by linarith)

theorem at_zero (Z : CoefficientSpace 10) : originalUpperCoefficientPullback Z 0 = Z := by
  exact congrArg Prod.fst (RegularCorrectionDerivative.augmentedPullback_zero
    (show AugmentedState 10 from (Z,0)))

def originalGrid (r : Row) (x : ℝ → Gp) : Tuple (r.cert.m - 1) :=
  Fin.cases 0 (fun i => x ((i.val:ℝ)+1))

theorem original_window {Z : CoefficientSpace 10} {f : ℝ → Gp} {R H σ δ : ℝ}
    (h : DTrace R H Z σ f) (r : Row) (hd : 0 < δ) (hroom : δ*4 ≤ H/2) :
    Window R Z (originalGrid r (fun t => f (δ*t))) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change ∀ α, |originalUpperCoefficientPullback Z 0 α| ≤ 2*R
    rw [at_zero]
    exact h.fixed
  · intro j
    have hj := node_room r j
    exact h.window _ ⟨mul_nonneg hd.le hj.1,(mul_le_mul_of_nonneg_left hj.2 hd.le).trans hroom⟩

#print axioms node_room
#print axioms gauge_bound
#print axioms moving_bound
#print axioms at_zero
#print axioms original_window
end PaperII.XVChart
end
end
