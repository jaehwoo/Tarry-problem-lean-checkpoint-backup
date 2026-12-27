import SXVRateNodes

/-! II1339–1360 and II1339–1360. The six scalar inequalities use physical,
possibly signed reference scales. The first coordinate block is
projected out for P, and only L forgets the translations. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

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
end PaperII.SVChart
end

/-! II1339–1360. The signed reference increments a, d, x, z are
the first shear, fourth coordinate, axial and terminal translations,
respectively. All errors are in the physical coordinates. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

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
#print axioms rel_mul_right
end PaperII.SVChart
end

/-! II1339–1360. Signed diagonal references at a single sample.
Only principal rates enter the conditioning estimate. The residual
conditions measure all other active rates in these same coordinates. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

def referenceScale (c : Cert) (v : Gp) : Fin 3 → ℝ :=
  match c with
  | .L4 | .L5 => ![v 0*v 3,v 3,1]
  | .Q3 | .Q4 => ![v 0*(v 3*v 5),v 3*v 5,v 5]
  | .P4 => ![1,v 3*v 5,v 5]
  | .M5 => ![v 2,v 3,1]
  | .R4 => ![v 2,v 3*v 5,v 5]

def Residual (c : Cert) (ε : ℝ) (v : Gp) : Prop :=
  match c with
  | .L4 | .L5 => |v 1| ≤ ε*|v 0*v 3|
  | .Q3 | .Q4 => |v 1| ≤ ε*|v 0*v 3| ∧ |v 2| ≤ ε*|v 0*(v 3*v 5)| ∧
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
  · exact raw_Q (Or.inr rfl) (self 0) hr.1 hr.2.1 (self 3) hr.2.2 (self 5)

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
  | .Q3 | .Q4 => ok (v 0) ∧ ok (v 3) ∧ ok (v 5)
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
end PaperII.SVChart
end

/-! II1339–1360. Relative variation on the rescaled interval, with the
reference comparison imposed only at time zero. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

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
end PaperII.SVChart
end
