import RWVSampleData
import RWVStability
import RWVChartCost
import RWVMinor

section
/-! I1672–1685, II1425–1562. Polynomial paths through the identity in
the original upper-affine coordinate order. The linear certificates
discard all three translations, even at the perturbation stage. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.WVChart

def keep (c : Cert) (j : Fin 6) : Prop :=
  j = 0 ∨ j = 1 ∨ j = 3 ∨ (c ≠ .L4 ∧ c ≠ .L5)

def shearRate : Cert → ℝ
  | .L4 | .L5 | .Q3 | .Q4 | .Q3T | .Q4S => 1
  | _ => 0

def axisRate : Cert → ℝ
  | .M5 | .R4 => 1
  | _ => 0

def endRate : Cert → ℝ
  | .Q3 | .Q4 | .Q3T | .Q4S | .P4 | .R4 => 1
  | _ => 0

def rates (c : Cert) : Gp := ![shearRate c,0,axisRate c,1,0,endRate c]

def modelPath (c : Cert) (t : ℝ) : Gp :=
  ![shearRate c * t, shearRate c * t^2 / 2,
    axisRate c * t + shearRate c * endRate c * t^3 / 6,
    t, endRate c * t^2 / 2, endRate c * t]

theorem model_zero (c : Cert) : modelPath c 0 = 0 := by
  ext j
  fin_cases j <;> norm_num [modelPath]

theorem model_derivative (c : Cert) (t : ℝ) :
    HasDerivAt (modelPath c) (originalUpperBodyVelocity (modelPath c t) (rates c)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  have ht := hasDerivAt_id' t
  fin_cases j
  · simpa [originalUpperBodyVelocity,rates,modelPath] using ht.const_mul (shearRate c)
  · change HasDerivAt (fun x => shearRate c*x^2/2) (0 + shearRate c*t*1) t
    convert ((ht.pow 2).const_mul (shearRate c)).div_const 2 using 1
    norm_num
    ring
  · change HasDerivAt (fun x => axisRate c*x + shearRate c*endRate c*x^3/6)
      (axisRate c + shearRate c*t*0 + shearRate c*t^2/2*endRate c) t
    convert (ht.const_mul (axisRate c)).add
      (((ht.pow 3).const_mul (shearRate c * endRate c)).div_const 6) using 1
    norm_num
    ring
  · exact ht
  · change HasDerivAt (fun x => endRate c*x^2/2) (0 + t*endRate c) t
    convert ((ht.pow 2).const_mul (endRate c)).div_const 2 using 1
    norm_num
    ring
  · simpa [originalUpperBodyVelocity,rates,modelPath] using ht.const_mul (endRate c)

theorem model_nodes (c : Cert) (i : Fin c.m) :
    modelPath c i.val = modelStates c i := by
  cases c <;> ext j <;> fin_cases j <;>
    norm_num [modelStates,modelStatesQ,normalizedStateQ,Cert.rowId,Finite78.modelQ,Finite78.model,modelPath,shearRate,axisRate,endRate]

theorem model_rate_bound (c : Cert) (j : Fin 6) : |rates c j| ≤ 1 := by
  cases c <;> fin_cases j <;> norm_num [rates,shearRate,axisRate,endRate]

theorem model_prefix_bound (c : Cert) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 4) :
    |modelPath c t 0| ≤ 4 ∧ |modelPath c t 1| ≤ 8 ∧ |modelPath c t 3| ≤ 4 := by
  have hs : |shearRate c| ≤ 1 := model_rate_bound c 0
  have hv : |t| ≤ 4 := (abs_of_nonneg ht.1).trans_le ht.2
  have ht2 : |t|^2 ≤ 4^2 := pow_le_pow_left₀ (abs_nonneg t) hv 2
  change |shearRate c*t| ≤ 4 ∧ |shearRate c*t^2/2| ≤ 8 ∧ |t| ≤ 4
  rw [abs_mul,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨?_,?_,hv⟩
  · linarith only [mul_le_mul hs hv (abs_nonneg t) zero_le_one]
  · linarith only [mul_le_mul hs ht2 (sq_nonneg _) zero_le_one]

theorem node_time (c : Cert) (i : Fin c.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have hm : c.m ≤ 5 := by cases c <;> decide
  have hi : i.val ≤ 4 := by omega
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩

#print axioms model_zero
#print axioms model_derivative
#print axioms model_nodes
#print axioms model_rate_bound
#print axioms model_prefix_bound
#print axioms node_time
end PaperII.WVChart
end

/-! II1425–1562. Stability of normalized samples on a closed, one-sided
interval. Integrating the triangular equations by the mean value
bound reproduces each layer of the ordered exponential. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.WVChart

private theorem flow_coord (c : Cert) {g b : ℝ → Gp} (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) (b t)) (Set.Icc (0:ℝ) 4) t)
    (j : Fin 6) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |originalUpperBodyVelocity (g t) (b t) j -
        originalUpperBodyVelocity (modelPath c t) (rates c) j| ≤ D) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - modelPath c t j| ≤ 4*D := by
  let f := fun t => g t j - modelPath c t j
  let v := fun t => originalUpperBodyVelocity (g t) (b t) j -
    originalUpperBodyVelocity (modelPath c t) (rates c) j
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt f (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (hg t ht) j).sub
      (hasDerivAt_pi.mp (model_derivative c t) j).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ D :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : f 0 = 0 := by simp [f,h0,model_zero]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hD)

private theorem flow_product {a A b B r R ε : ℝ}
    (he : ε ≤ 1) (ha : |a-A| ≤ r) (hA : |A| ≤ R)
    (hb : |b-B| ≤ ε) (hB : |B| ≤ 1) :
    |a*b-A*B| ≤ r*2 + R*ε := by
  have h : |b| ≤ 2 := by
    calc
      _ = |(b-B)+B| := by rw [sub_add_cancel]
      _ ≤ |b-B| + |B| := abs_add_le _ _
      _ ≤ 2 := by linarith only [hb,hB,he]
  rw [show a*b-A*B = (a-A)*b + A*(b-B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha h (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA))

private theorem diff_pair {a b u v r s : ℝ} (ha : |a-u| ≤ r) (hb : |b-v| ≤ s) :
    |a+b-(u+v)| ≤ r+s := by
  rw [show a+b-(u+v) = (a-u)+(b-v) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem flow_stability (c : Cert) (g b : ℝ → Gp) {ε : ℝ}
    (he : 0 ≤ ε) (hε : ε ≤ 1) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) (b t)) (Set.Icc (0:ℝ) 4) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep c j → |b t j - rates c j| ≤ ε) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep c j → |g t j - modelPath c t j| ≤ 500*ε := by
  have hk0 : keep c 0 := Or.inl rfl
  have hk1 : keep c 1 := Or.inr (Or.inl rfl)
  have hk3 : keep c 3 := Or.inr (Or.inr (Or.inl rfl))
  have ha := flow_coord c h0 hg 0 he (fun t ht => hb t ht 0 hk0)
  have hd := flow_coord c h0 hg 3 he (fun t ht => hb t ht 3 hk3)
  have hlin := flow_coord c h0 hg 1 (D := 13*ε) (by positivity) (by
    intro t ht
    have h := flow_product hε (ha t ht) (model_prefix_bound c ht).1
      (hb t ht 3 hk3) (model_rate_bound c 3)
    exact (diff_pair (hb t ht 1 hk1) h).trans_eq (by ring))
  intro t ht j hj
  rcases hj with h|h|h|hc
  · subst j
    exact (ha t ht).trans (by linarith only [he])
  · subst j
    exact (hlin t ht).trans (by linarith only [he])
  · subst j
    exact (hd t ht).trans (by linarith only [he])
  have hk (k : Fin 6) : keep c k := Or.inr (Or.inr (Or.inr hc))
  have hf := flow_coord c h0 hg 5 he (fun u hu => hb u hu 5 (hk 5))
  have hy := flow_coord c h0 hg 4 (D := 13*ε) (by positivity) (by
    intro u hu
    have h := flow_product hε (hd u hu) (model_prefix_bound c hu).2.2
      (hb u hu 5 (hk 5)) (model_rate_bound c 5)
    exact (diff_pair (hb u hu 4 (hk 4)) h).trans_eq (by ring))
  have hx := flow_coord c h0 hg 2 (D := 125*ε) (by positivity) (by
    intro u hu
    have h := flow_product hε (ha u hu) (model_prefix_bound c hu).1
      (hb u hu 4 (hk 4)) (model_rate_bound c 4)
    have h' := flow_product hε (hlin u hu) (model_prefix_bound c hu).2.1
      (hb u hu 5 (hk 5)) (model_rate_bound c 5)
    exact (diff_pair (diff_pair (hb u hu 2 (hk 2)) h) h').trans_eq (by ring))
  fin_cases j
  · exact (ha t ht).trans (by linarith only [he])
  · exact (hlin t ht).trans (by linarith only [he])
  · exact (hx t ht).trans_eq (by ring)
  · exact (hd t ht).trans (by linarith only [he])
  · exact (hy t ht).trans (by linarith only [he])
  · exact (hf t ht).trans (by linarith only [he])

theorem flow_nodes (c : Cert) (g b : ℝ → Gp) {ε : ℝ}
    (he : 0 ≤ ε) (hε : ε ≤ 1) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) (b t)) (Set.Icc (0:ℝ) 4) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep c j → |b t j - rates c j| ≤ ε) :
    ∀ i : Fin c.m, ∀ j, keep c j → |g i.val j - modelStates c i j| ≤ 2000*ε := by
  intro i j hj
  rw [← model_nodes c i]
  exact (flow_stability c g b he hε h0 hg hb _ (node_time c i) j hj).trans
    (by linarith only [he])

#print axioms flow_stability
#print axioms flow_nodes
#print axioms flow_coord
#print axioms flow_product
#print axioms diff_pair
end PaperII.WVChart
end
end

section
/-! II1425–1562. A scalar dilation multiplies all translations by the same
scalar but leaves each linear part unchanged. Total degree gives
zero total exponent on the two selected L minors. Pass to scalar zero. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.WVChart

theorem character (c : Cert) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : Fin c.m → Gp) :
    (minorMatrix c (fun t => diagonalState ![x,y,z] (h t))).det =
        c.factor x y z * (minorMatrix c h).det := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  rw [minorMatrix_diagonal_det c h _ hs]
  have hq (i : Fin 3) :
      (![x,y,z] : Fin 3 → ℝ) i ^ ((330:ℤ) - (exponents c i : ℤ)) =
        (![x,y,z] : Fin 3 → ℝ) i ^ (330:ℕ) / (![x,y,z] : Fin 3 → ℝ) i ^ exponents c i :=
    zpow_natCast_sub_natCast₀ (hs i) 330 (exponents c i)
  simp only [hq,Fin.prod_univ_three,div_mul_div_comm]
  rfl

def shrink (g : Gp) (a : ℝ) : Gp :=
  ![g 0,g 1,a*g 2,g 3,a*g 4,a*g 5]

theorem shrink_eq (g : Gp) {a : ℝ} (ha : a ≠ 0) :
    shrink g a = diagonalState ![a,a,a] g := by
  simp [diagonalState,shrink,ha]

theorem continuous_shrink (g : Gp) : Continuous (shrink g) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [shrink] <;> fun_prop

private theorem value_zero {f : ℝ → ℝ} {b : ℝ}
    (hf : Continuous f) (he : ({(0:ℝ)}ᶜ : Set ℝ) ⊆ {x | f x = b}) : f 0 = b := by
  have hc : IsClosed {x | f x = b} := isClosed_eq hf continuous_const
  exact closure_minimal he hc ((dense_compl_singleton (0:ℝ)) 0)

private theorem collapse {n : ℕ} (F : (Fin n → Gp) → ℝ) (hc : Continuous F)
    (h : Fin n → Gp) (he : ∀ a : ℝ, a ≠ 0 → F (fun t => shrink (h t) a) = F h) :
    F (fun t => shrink (h t) 0) = F h := by
  have hg : Continuous (fun a : ℝ => fun t => shrink (h t) a) :=
    continuous_pi fun t => continuous_shrink (h t)
  exact value_zero (hc.comp hg) (b := F h) (fun a ha => he a ha)

attribute [local irreducible] minorMatrix literalRows inputEquiv inputIndex
theorem linear_translation_zero {c : Cert} (hc : c = .L4 ∨ c = .L5)
    (h : Fin c.m → Gp) :
    (minorMatrix c (fun t => shrink (h t) 0)).det = (minorMatrix c h).det := by
  refine collapse (n:=sampleCount c) (fun g => (minorMatrix c g).det)
    (continuous_minorDet c) h ?_
  intro a hn
  have hm : c.factor a a a = 1 := by
    rcases hc with rfl|rfl <;> simp only [Cert.factor,Cert.rx,Cert.ry,Cert.rz] <;>
      rw [div_eq_iff (by simp [hn])] <;> ring
  simp only [shrink_eq _ hn,character c hn hn hn h,hm,one_mul]

theorem linear_translation {c : Cert} (hc : c = .L4 ∨ c = .L5)
    (h h' : Fin c.m → Gp) (hl : ∀ i, h i 0 = h' i 0 ∧ h i 1 = h' i 1 ∧ h i 3 = h' i 3) :
    (minorMatrix c h).det = (minorMatrix c h').det := by
  have he : (fun t => shrink (h t) 0) = fun t => shrink (h' t) 0 := by
    funext i
    obtain ⟨h0,h1,h3⟩ := hl i
    simp [shrink,h0,h1,h3]
  rw [← linear_translation_zero hc h,he,linear_translation_zero hc h']

#print axioms character
#print axioms linear_translation
#print axioms linear_translation_zero
#print axioms collapse
#print axioms value_zero
#print axioms continuous_shrink
#print axioms shrink_eq
end PaperII.WVChart
end

/-! II1425–1562. The comparison hypotheses are on actual normalized
coordinates, with independent translations allowed on the L rows.
The determinant threshold and sample count are conclusions. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.WVChart

def Table := ∀ c : Cert, |(minorMatrix c (modelStates c)).det| = expected c

theorem exact_table : Table := exact_expected

#print axioms exact_table

def Stable (K : ℕ) : Prop :=
  ∀ P : ℝ, 2 ≤ P → ∀ (c : Cert) (h : Fin c.m → Gp),
    (∀ i j, |h i j - modelStates c i j| ≤ P^(-(K:ℝ))) →
    P^(-(K:ℝ)) ≤ |(minorMatrix c h).det|

theorem stable_of_table (ht : Table) : ∃ K : ℕ, Stable K := by
  obtain ⟨K,h⟩ := model_neighborhood_from_table ht
  exact ⟨K,fun P hp c a ha => (h P hp c a ha).2⟩

def LinearAgreement (c : Cert) (p g : Fin c.m → Gp) : Prop :=
  p = g ∨ (c = .L4 ∨ c = .L5) ∧
    ∀ i, p i 0 = g i 0 ∧ p i 1 = g i 1 ∧ p i 3 = g i 3

def Normal (r : Row) (K : ℕ) (P A H V W : ℝ) (p : Fin r.cert.m → Gp) : Prop :=
  ∃ (s : Fin 3 → ℝ) (h : Fin r.cert.m → Gp),
    (∀ i, TwoSidedPowerBound P A (s i)) ∧
    (∀ i j, |h i j - modelStates r.cert i j| ≤ P^(-(K:ℝ))) ∧
    LinearAgreement r.cert p (fun i =>
      diagonalState ![r.sx H V W,r.sy H W,r.sz H W] (diagonalState s (h i)))

theorem gain_pos (r : Row) {H V W : ℝ} (h : 0 < H) (v : 0 < V) (w : 0 < W) :
    0 < r.gain H V W := by
  cases r <;> simp only [Row.gain] <;> positivity

attribute [local irreducible] minorMatrix literalRows inputEquiv inputIndex

theorem equal_det {c : Cert} {p g : Fin c.m → Gp} (he : LinearAgreement c p g) :
    (minorMatrix c p).det = (minorMatrix c g).det := by
  rcases he with rfl|⟨hc,hl⟩
  · rfl
  exact linear_translation hc _ _ hl

theorem pass_scale (r : Row) {H V W : ℝ} (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    (p z : Fin r.cert.m → Gp) (b : ℝ)
    (hp : LinearAgreement r.cert p (fun i =>
       diagonalState ![r.sx H V W,r.sy H W,r.sz H W] (z i)))
    (hl : b ≤ |(minorMatrix r.cert z).det|) :
    r.gain H V W * b ≤ |(minorMatrix r.cert p).det| := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos hH hV hW
  rw [equal_det hp,character r.cert hx.ne' hy.ne' hz.ne' z,r.factor_scale hH hV hW,
    abs_mul,abs_of_pos (gain_pos r hH hV hW)]
  exact mul_le_mul_of_nonneg_left hl (gain_pos r hH hV hW).le

theorem normal_det {K : ℕ} (st : Stable K) (r : Row) {P A H V W : ℝ}
    (hP : 2 ≤ P) (hA : 0 ≤ A) (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    {p : Fin r.cert.m → Gp} (hp : Normal r K P A H V W p) :
    r.gain H V W / P^(990*A + K) ≤ |(minorMatrix r.cert p).det| := by
  obtain ⟨s,h,hs,hh,hp⟩ := hp
  have hP0 : 0 < P := by linarith
  have h0 := minorMatrix_diagonal_lower r.cert h P A _ (by linarith) hA
    (Real.rpow_nonneg hP0.le _) s hs (st P hP r.cert h hh)
  have hv : r.gain H V W / P^(990*A + K) =
      r.gain H V W * (P^(-(990*A)) * P^(-(K:ℝ))) := by
    rw [div_eq_mul_inv,← Real.rpow_neg hP0.le,neg_add,Real.rpow_add hP0]
  rw [hv]
  exact pass_scale r hH hV hW p
    (fun t : Fin (sampleCount r.cert) => diagonalState s (h t)) _ hp h0

theorem normal_minor {K e : ℕ} (st : Stable K) (r : Row) {P Q A H V W : ℝ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A) (he : 990*A + K ≤ (e:ℝ))
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) {p : Fin r.cert.m → Gp}
    (hp : Normal r K P A H V W p) :
    Minor 8 (r.gain H V W / Q^e) (asTuple r.cert p) := by
  apply minor_of_det
  refine le_trans ?_ (normal_det st r hP hA hH hV hW hp)
  apply div_le_div_of_nonneg_left (gain_pos r hH hV hW).le
    (Real.rpow_pos_of_pos (by linarith) _)
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P) he).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by linarith) hQ _

#print axioms stable_of_table
#print axioms pass_scale
#print axioms normal_det
#print axioms normal_minor
#print axioms equal_det
#print axioms gain_pos
end PaperII.WVChart
end
end
