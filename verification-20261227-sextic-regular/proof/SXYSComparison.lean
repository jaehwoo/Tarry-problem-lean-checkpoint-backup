import SXYPhysicalBudget
import SXYSAssigned

/-! I1660. The reference systems use a=1 (Q) or a=0 (R).
The coefficients are homogeneous rows with the right action. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.SYChart.Swap

def model (a t : ℝ) (x : Row) : Row :=
  ![x 0, x 1+t*a*x 0, x 2+t*x 1+t^2/2*a*x 0,
    x 3+t*x 2+t^2/2*x 1+(t^3/6*a+t*(1-a))*x 0]

theorem inverse (a t : ℝ) (x : Row) : model a t (model a (-t) x) = x := by
  ext i
  fin_cases i <;> simp [model] <;> ring

theorem additive (a t : ℝ) (x y : Row) :
    model a t x - model a t y = model a t (x-y) := by
  ext i
  fin_cases i <;> simp [model] <;> ring

@[simp] theorem at_zero (a : ℝ) (x : Row) : model a 0 x = x := by
  ext i
  fin_cases i <;> simp [model]

theorem comparison_deriv {g : ℝ → Row} {p q u d f y t : ℝ} {I : Set ℝ}
    (a : ℝ) (h : HasDerivWithinAt g (field p q u d f y (g t)) I t) :
    HasDerivWithinAt (fun s => model a (-s) (g s))
      (model a (-t) (field p (q-a) u (d-1) (f-1) (y-(1-a)) (g t))) I t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  have dt := ((hasDerivAt_id' t).neg).hasDerivWithinAt (s:=I)
  have x := hasDerivWithinAt_pi.mp h
  have d1 := (x 1).add ((dt.mul_const a).mul (x 0))
  have d2 := ((x 2).add (dt.mul (x 1))).add
    ((((dt.pow 2).div_const 2).mul_const a).mul (x 0))
  have d3 := (((x 3).add (dt.mul (x 2))).add
    (((dt.pow 2).div_const 2).mul (x 1))).add
    (((((dt.pow 3).div_const 6).mul_const a).add (dt.mul_const (1-a))).mul (x 0))
  fin_cases i
  · exact x 0
  · convert d1 using 1
    simp [field,model]
    ring
  · convert d2 using 1
    simp [field,model]
    ring
  · convert d3 using 1
    simp [field,model]
    ring

#print axioms inverse
#print axioms additive
#print axioms at_zero
#print axioms comparison_deriv
end PaperII.SYChart.Swap
end

noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.SYChart.Swap

variable {p q u d f y a t ε : ℝ}
theorem component (x : Row) (i : Fin 4) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

theorem pairs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem matrix_bound (x : Row) (ha : a = 0 ∨ a = 1) (ht : |t| ≤ 4) :
    ‖model a t x‖ ≤ 64*‖x‖ := by
  have ha₁ : |a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have ha₂ : |1-a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have hs : |t^2/2| ≤ 8 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by norm_num)).trans
      (by norm_num)
  have hc : |t^3/6| ≤ 11 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by norm_num)).trans
      (by norm_num)
  have hk : |t^3/6*a+t*(1-a)| ≤ 15 :=
    (abs_add_le _ _).trans ((add_le_add (pairs hc ha₁) (pairs ht ha₂)).trans (by norm_num))
  have hm {u v A B : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) : |u+v| ≤ A+B :=
    (abs_add_le _ _).trans (add_le_add hu hv)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hh := norm_nonneg x
  fin_cases i
  · exact (component x 0).trans (by linarith)
  · exact (hm (component x 1) (pairs (pairs ht ha₁) (component x 0))).trans (by linarith)
  · exact (hm (hm (component x 2) (pairs ht (component x 1)))
      (pairs (pairs hs ha₁) (component x 0))).trans (by linarith)
  · exact (hm (hm (hm (component x 3) (pairs ht (component x 2)))
      (pairs hs (component x 1))) (pairs hk (component x 0))).trans (by linarith)

def Errors (ε p q u d f y : ℝ) : Prop :=
  |p| ≤ ε ∧ |q| ≤ ε ∧ |u| ≤ ε ∧ |d| ≤ ε ∧ |f| ≤ ε ∧ |y| ≤ ε

theorem field_bound (x : Row) (h : Errors ε p q u d f y) :
    ‖field p q u d f y x‖ ≤ 2*ε*‖x‖ := by
  obtain ⟨hp,hq,hu,hd,hf,hy⟩ := h
  have hε := (abs_nonneg _).trans hp
  have sum {a b : ℝ} (i j : Fin 4) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
      |a*x i+b*x j| ≤ 2*ε*‖x‖ :=
    (abs_add_le _ _).trans ((add_le_add (pairs ha (component x i))
      (pairs hb (component x j))).trans_eq (by ring))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact sum 0 1 (by rw [abs_neg];exact hp : |-p| ≤ ε) hu
  · exact sum 0 1 hq hp
  · exact (pairs hd (component x 1)).trans (by nlinarith [mul_nonneg hε (norm_nonneg x)])
  · exact sum 0 2 hy hf

#print axioms component
#print axioms pairs
#print axioms matrix_bound
#print axioms field_bound
end PaperII.SYChart.Swap
end

/-! I1660–1665. Apply the interval estimate to the actual moving
coordinates G G₀⁻¹. For the smallness range used here it suffices
to absorb the uniform maximum of the position into the left side. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.SYChart.Swap

variable {ε a : ℝ} {g : ℝ → Row} {x : Row}

def Compared (a ε : ℝ) (g : ℝ → Row) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 4, ∃ p q u d f y : ℝ,
    HasDerivWithinAt g (field p q u d f y (g t)) (Icc (0:ℝ) 4) t ∧
    Errors ε p (q-a) u (d-1) (f-1) (y-(1-a))

theorem absorb (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (h : ∀ t ∈ Icc (0:ℝ) 4, ∃ v : Row,
      HasDerivWithinAt g v (Icc (0:ℝ) 4) t ∧ ‖v‖ ≤ 8192*ε*‖g t‖) :
    ∀ t ∈ Icc (0:ℝ) 4, ‖g t-g 0‖ ≤ 65536*ε*‖g 0‖ := by
  choose! v hv using h
  have hc : ContinuousOn g (Icc (0:ℝ) 4) := fun t ht => (hv t ht).1.continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 4))
    hc.norm
  have hder (t : ℝ) (ht : t ∈ Ico (0:ℝ) 4) : ‖v t‖ ≤ 8192*ε*‖g s‖ :=
    (hv t ⟨ht.1,ht.2.le⟩).2.trans
      (mul_le_mul_of_nonneg_left (hm ⟨ht.1,ht.2.le⟩) (by positivity))
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) :
      ‖g t-g 0‖ ≤ 32768*ε*‖g s‖ := by
    have hw := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hv u hu).1) hder t ht
    rw [sub_zero] at hw
    exact (hw.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))).trans_eq (by ring)
  have hmax : ‖g s‖ ≤ 2*‖g 0‖ := by
    have hs' := norm_sub_norm_le (g s) (g 0)
    linarith only [hs',hbound s hs,mul_le_mul_of_nonneg_right hle (norm_nonneg (g s))]
  intro t ht
  exact (hbound t ht).trans
    ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by ring))

theorem propagator (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (h : Compared a ε g) (hz : g 0 = x) :
    ∀ t ∈ Icc (0:ℝ) 4, ‖g t-model a t x‖ ≤ 4194304*ε*‖x‖ := by
  let Z := fun s => model a (-s) (g s)
  have hz' : Z 0 = x := by simp [Z,hz]
  have ht' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : |t| ≤ 4 := by rw [abs_of_nonneg ht.1];exact ht.2
  have hw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : ∃ v : Row,
      HasDerivWithinAt Z v (Icc (0:ℝ) 4) t ∧ ‖v‖ ≤ 8192*ε*‖Z t‖ := by
    obtain ⟨p,q,u,d,f,y,hder,hb⟩ := h t ht
    refine ⟨_,comparison_deriv a hder,?_⟩
    have hm : ‖g t‖ ≤ 64*‖Z t‖ := by
      have hm' := matrix_bound (Z t) ha (ht' t ht)
      simpa only [Z,inverse] using hm'
    exact (matrix_bound _ ha (show |-t| ≤ 4 by rw [abs_neg]; exact ht' t ht)).trans
      ((mul_le_mul_of_nonneg_left ((field_bound (g t) hb).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))) (by norm_num)).trans_eq (by ring))
  intro t ht
  have hb := absorb he hle hw t ht
  rw [hz'] at hb
  have hcmp := matrix_bound (Z t-x) ha (ht' t ht)
  rw [← additive] at hcmp
  have heq : model a t (Z t) = g t := inverse _ _ _
  rw [heq] at hcmp
  exact hcmp.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

#print axioms absorb
#print axioms propagator
end PaperII.SYChart.Swap
end

/-! I1643–1658. Explicit polynomial comparison fractions chosen before x.
The two tests include the common endpoint and permit a smaller time
step within a fixed factor by absorbing that factor into conditioning. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.SYChart.Swap

def localX (θ x : ℝ) := max 1 (θ^2*x)
def budget (ρ σ θ : ℝ) := ρ/σ + θ*ρ + θ^2*ρ*(1+ρ)

def thetaQ (B : ℝ) := 1/B^9
def cutoff (B : ℝ) := B^27
def thetaR (B : ℝ) := 1/B^18

variable {B x ρ σ θ : ℝ}

theorem order_Q (hB : 8 ≤ B) (hx : cutoff B ≤ x) :
    0 < thetaQ B ∧ localX (thetaQ B) x = (thetaQ B)^2*x ∧
    1/((thetaQ B)^2*x) ≤ 1/B^9 := by
  have hp : 0 < B := by linarith
  have hpos : 0 < thetaQ B := by unfold thetaQ;positivity
  have hl : B^9 ≤ (thetaQ B)^2*x := by
    calc
      _ = (thetaQ B)^2 * cutoff B := by unfold thetaQ cutoff; field_simp;ring
      _ ≤ _ := by gcongr
  have h1 : 1 ≤ B^9 := one_le_pow₀ (by linarith)
  exact ⟨hpos,max_eq_right (h1.trans hl),one_div_le_one_div_of_le (by positivity) hl⟩

theorem order_R (hB : 8 ≤ B) (hx : x ≤ cutoff B) :
    0 < thetaR B ∧ thetaR B ≤ thetaQ B ∧ localX (thetaR B) x = 1 ∧
    (thetaR B)^2*x ≤ 1/B^9 := by
  have hp : 0 < B := by linarith
  have hpos : 0 < thetaR B := by unfold thetaR;positivity
  have hl : (thetaR B)^2*x ≤ 1/B^9 := by
    calc
      _ ≤ (thetaR B)^2 * cutoff B := by gcongr
      _ = _ := by unfold thetaR cutoff; field_simp;ring
  have h1 : 1 ≤ B^9 := one_le_pow₀ (by linarith)
  have hθ : thetaR B ≤ thetaQ B :=
    one_div_le_one_div_of_le (by positivity : 0 < B^9)
      (pow_le_pow_right₀ (by linarith) (by norm_num : 9 ≤ (18:ℕ)))
  exact ⟨hpos,hθ,max_eq_left (hl.trans (one_div_le_one_div_of_le
    (by norm_num) h1 |>.trans_eq (by norm_num))),hl⟩

theorem order_budget (hB : 8 ≤ B) (hr : 0 ≤ ρ) (hρ : ρ ≤ B)
    (hs : B^9 ≤ σ) (hp : 0 ≤ θ) (ht : θ ≤ thetaQ B) :
    budget ρ σ θ + θ + 1/B^9 ≤ 1/B^6 := by
  have h1 : 1 ≤ B := by linarith
  have h : 0 < B := by linarith
  have h9 : 1 ≤ B^9 := one_le_pow₀ h1
  have hB9 : B ≤ B^9 := le_self_pow₀ h1 (by norm_num)
  have hθ : θ ≤ 1/B^9 := ht
  have hfirst : ρ/σ ≤ B/B^9 := by gcongr
  have hsecond : θ*ρ ≤ B/B^9 :=
    (mul_le_mul hθ hρ hr (by positivity)).trans_eq (by ring)
  have hthird : θ^2*ρ*(1+ρ) ≤ 2*(B/B^9) := by
    calc
      _ ≤ (1/B^9)^2*B*(2*B) := by gcongr;linarith
      _ = 2*(B/B^9)*(B/B^9) := by ring
      _ ≤ 2*(B/B^9)*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_one (by positivity)).mpr hB9
      _ = _ := mul_one _
  have hother : 1/B^9 ≤ B/B^9 := by gcongr
  calc
    _ ≤ 6*(B/B^9) := by unfold budget;linarith
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : 6 ≤ B^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B^7)]

#print axioms order_Q
#print axioms order_R
#print axioms order_budget
end PaperII.SYChart.Swap
end

/-! I1649–1653. Account separately for the lower shear and the diagonal.
The scale ratio allows signed axes and conditioning factors. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.SYChart.Swap

variable {B H U V W w θ α D β X Y m : ℝ}

theorem aspect (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (hB : 1 ≤ B) (hm0 : 0 ≤ m) (hm : m ≤ B*(V/H)*(1+U*V/H)) :
    U*localX θ (m*W)/W ≤ B*(U*V/H/(V*W/H)+θ^2*(U*V/H)*(1+U*V/H)) := by
  have h0 : 0 ≤ U*V/H/(V*W/H) := by positivity
  have h1 : U*localX θ (m*W)/W ≤ U*V/H/(V*W/H)+θ^2*U*m := by
    have hh : localX θ (m*W) ≤ 1+θ^2*(m*W) := by
      unfold localX
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by norm_num))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hU) hW.le).trans_eq
      (by field_simp;ring)
  refine h1.trans ?_
  rw [mul_add B]
  apply add_le_add (le_mul_of_one_le_left h0 hB)
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ θ^2*U)).trans_eq (by ring)

theorem nontriangular (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (hB : 1 ≤ B) (ht : 0 < θ) (hw : |w| ≤ θ*H) (ha : H*|α| ≤ U)
    (hd : H*|D| ≤ V) (hb : 1 ≤ B*|β|) (hm0 : 0 ≤ m)
    (hm : m ≤ B*(V/H)*(1+U*V/H))
    (hxy : |X/Y| ≤ B*localX θ (m*W)/(θ*W)) :
    |w*(D/β)*α| + |w*α*X/Y| ≤ B^2*budget (U*V/H) (V*W/H) θ := by
  have hp : 0 < B := by linarith
  have hβ : 0 < |β| := pos_of_mul_pos_right (by linarith : 0 < B*|β|) hp.le
  have had : |α| ≤ U/H := (le_div_iff₀ hH).mpr (by rwa [mul_comm])
  have hdd : |D/β| ≤ B*(V/H) := by
    rw [abs_div,div_eq_mul_one_div]
    calc
      _ ≤ V/H*B := mul_le_mul ((le_div_iff₀ hH).mpr (by rwa [mul_comm]))
        ((div_le_iff₀ hβ).mpr hb) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hdiag : |w*(D/β)*α| ≤ B^2*(θ*(U*V/H)) := by
    calc
      _ ≤ θ*H*(B*(V/H))*(U/H) := pairs (pairs hw hdd) had
      _ = B*(θ*(U*V/H)) := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hshear : |w*α*X/Y| ≤ B^2*(U*V/H/(V*W/H)+θ^2*(U*V/H)*(1+U*V/H)) := by
    rw [mul_div_assoc]
    calc
      _ ≤ θ*H*(U/H)*(B*localX θ (m*W)/(θ*W)) := pairs (pairs hw had) hxy
      _ = B*(U*localX θ (m*W)/W) := by field_simp;ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (aspect hH hU hV hW hB hm0 hm) hp.le).trans_eq (by ring)
  unfold budget
  linarith only [hdiag,hshear]

#print axioms aspect
#print axioms nontriangular
end PaperII.SYChart.Swap
end

/-! I1645, I1660–1665. Signed diagonal conjugation for the actual
row path. No component of its generator is discarded. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def scale (X Y Z : ℝ) (p : Row) : Row := ![X*p 0,Y*p 1,Z*p 2,p 3]

theorem scaled_zero {X Y Z : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (p : Row) : scale X Y Z (scale X⁻¹ Y⁻¹ Z⁻¹ p) = p := by
  ext i
  fin_cases i <;> simp [scale,← mul_assoc,hX,hY,hZ]

theorem scaled_deriv {X Y Z p q u d g k y : ℝ} {F : ℝ → Row}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (h : HasDerivWithinAt F (field p q u d g k (F y)) (Icc (0:ℝ) 4) y) :
    HasDerivWithinAt (fun a => scale X Y Z (F a))
      (field p (q*Y/X) (u*X/Y) (d*Z/Y) (g/Z) (k/X) (scale X Y Z (F y)))
        (Icc (0:ℝ) 4) y := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · convert ((hasDerivWithinAt_pi.mp h 0).const_mul X) using 1
    simp [scale,field]
    field_simp
    ring
  · convert ((hasDerivWithinAt_pi.mp h 1).const_mul Y) using 1
    simp [scale,field]
    field_simp
    ring
  · convert ((hasDerivWithinAt_pi.mp h 2).const_mul Z) using 1
    simp [scale,field]
    field_simp
    ring
  · convert (hasDerivWithinAt_pi.mp h 3) using 1
    simp [scale,field]
    field_simp
    ring

def normalized (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ X Y Z : ℝ) (p : Row) (s : ℝ) :=
  scale X Y Z (swPath A j h x f ψ δ (scale X⁻¹ Y⁻¹ Z⁻¹ p) s)

def localError (a ε X Y Z w α β γ D m : ℝ) : Prop :=
  Errors ε (w*(D/β)*α) (w*β*m*Y/X-a) (w*α*X/Y)
    (w*β*Z/Y-1) (w*γ/Z-1) (w/X-(1-a))

theorem compared_actual {X Y Z a : ℝ}
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hc : b.1.index = 4)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (hb : ∀ y ∈ Icc (0:ℝ) 4,
      let W := gaugeRate A j h x (ψ (δ*y))
      W 1 ≠ 0 ∧ localError a ε X Y Z (σ*δ) (W 0) (W 1) (W 5) (W 3)
        (uRate A j h x (ψ (δ*y))))
    (p : Row) (s : ℝ) (hs : s ∈ Icc 0 4) :
    ‖normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*ε*‖p‖ := by
  refine propagator ha he hle (g := normalized A j h x f ψ δ X Y Z p)
    ?_ ?_ s hs
  · intro y hy
    obtain ⟨hn,hu⟩ := hb y hy
    refine ⟨_,_,_,_,_,_,scaled_deriv hX hY hZ
      (actual_field S hc y hy hn (scale X⁻¹ Y⁻¹ Z⁻¹ p)),?_⟩
    let W := gaugeRate A j h x (ψ (δ*y))
    have hn' : W 1 ≠ 0 := hn
    have compress (u : ℝ) : σ*δ*W 1*(u/W 1) = σ*δ*u := by field_simp;ring
    have hp : σ*δ*W 1*(W 3/W 1*W 0/W 1) = σ*δ*(W 3/W 1)*W 0 := by
      rw [compress,mul_assoc (σ*δ) (W 3/W 1)]
    change Errors ε (σ*δ*W 1*(W 3/W 1*W 0/W 1)) _ (σ*δ*W 1*(W 0/W 1)*X/Y) _
      (σ*δ*W 1*(W 5/W 1)/Z-1) (σ*δ*W 1*(1/W 1)/X-(1-a))
    simp only [hp,compress,mul_one]
    exact hu
  · simp only [normalized,swPath_zero,scaled_zero hX hY hZ]

#print axioms scaled_zero
#print axioms scaled_deriv
#print axioms compared_actual
end PaperII.SYChart.Swap
end

/-! Normalization at the anchor and variation of all core entries.
The mixed branch can have zero A coefficient throughout. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.SYChart.Swap

variable {B H U V W w θ α D β X Y Z m γ b g u a ε E : ℝ}

theorem ratio {a b : ℝ} (h : Rel ε a b) (hb : b ≠ 0) :
    |a/b-1| ≤ ε := by
  rw [div_sub_one hb,abs_div,div_le_iff₀ (abs_pos.mpr hb)]
  exact h

theorem jointly (hs : Rel ε β b) (hu : Rel (64*ε) m u) (he' : ε ≤ 1) :
    Rel (129*ε) (β*m) (b*u) := by
  change |β*m-b*u| ≤ _
  rw [show β*m-b*u = β*(m-u)+(β-b)*u by ring,abs_mul b]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (pairs (hs.bound he') hu)
    (pairs hs (le_refl |u|))).trans_eq (by ring)

theorem core (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hY' : Y = w*b*Z) (hZ' : Z = w*g)
    (hs : Rel ε β b) (hu : Rel (64*ε) m u) (hg : Rel ε γ g)
    (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (herr : 259*ε ≤ E)
    (hA : |w*b*u*Y/X-a| ≤ ε)
    (hT : |w/X-(1-a)| ≤ E)
    (hlo : |w*(D/β)*α| + |w*α*X/Y| ≤ E) :
    localError a E X Y Z w α β γ D m := by
  have hF : |w*γ/Z-1| ≤ ε := ratio (show Rel ε (w*γ) Z by rw [hZ']; exact hg.mul w) hZ
  have hD : |w*β*Z/Y-1| ≤ ε := by
    have hh := (hs.mul w).mul Z
    rw [mul_comm Z, mul_comm Z,← hY'] at hh
    exact ratio hh hY
  have hma : |a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have h0 : |w*b*u*Y/X| ≤ 2 := by
    have ht := (abs_sub_abs_le_abs_sub _ _).trans hA
    linarith
  have hr : Rel (129*ε) (w*β*m*Y/X) (w*b*u*Y/X) := by
    have h1 := (jointly hs hu he').mul (w*Y/X)
    rw [show w*Y/X*(β*m) = w*β*m*Y/X by ring,
      show w*Y/X*(b*u) = w*b*u*Y/X by ring] at h1
    exact h1
  have hv : |w*β*m*Y/X-a| ≤ E := by
    refine (abs_sub_le _ (w*b*u*Y/X) _).trans ?_
    exact (add_le_add (show |w*β*m*Y/X-w*b*u*Y/X| ≤ 129*ε*2 from
      le_trans hr (mul_le_mul_of_nonneg_left h0 (by positivity))) hA).trans (by linarith)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hlo,hv,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hlo,hD.trans (by linarith),
    hF.trans (by linarith),hT⟩

#print axioms ratio
#print axioms jointly
#print axioms core
end PaperII.SYChart.Swap
end


/-! The exact supremum, including the zero case, is comparable to
its anchor value without any significance assumption on the numerator. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem span_ratio {C v β a b : ℝ} (hC : 0 ≤ C)
    (hb : b ≠ 0) (hβ : β ≠ 0)
    (h1 : |a| ≤ C*|v|) (h2 : |b| ≤ C*|β|) :
    |a/β^3| ≤ C^4*|v/b^3| := by
  rw [abs_div,abs_div,abs_pow,abs_pow,← mul_div_assoc,
    div_le_div_iff₀ (pow_pos (abs_pos.mpr hβ) _) (pow_pos (abs_pos.mpr hb) _)]
  exact (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 _) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem AllJets.exact_span (hj : AllJets A j h x r U e I)
    {C : ℝ} (hU : 0 ≤ U) (hc : U^4 ≤ C)
    (hb : ∀ y ∈ I, gaugeRate A j h x y 1 ≠ 0) (p : ℝ) (hp : p ∈ I) :
    Span C ((2:ℝ)^e) (uRate A j h x p) (exactSize A j h x e I) := by
  let g := fun s => uRate A j h x s
  let S := (fun s => |g s|) '' I
  have hu : C*|g p| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    apply span_ratio hU (hb _ hp) (hb _ hs) _ (hj.toY.gauge_bound _ hp _ hs 1 (.inr (.inl rfl)))
    simpa only [pow_zero,one_mul] using hj.joint 9 p hp 0 (Nat.zero_le _) s hs
  have hm : |g p| ∈ S := ⟨p,hp,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) (by positivity),?_⟩
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) (by positivity)

#print axioms span_ratio
#print axioms AllJets.exact_span
end PaperII.SYChart.Swap
end

/-! I1658. Signed coordinate choices for Q and R at the anchor. The
quantities scaled here are w β₀ γ₀ and w β₀ m₀ where m₀ is the exact
signed quotient. The bounds compare their sizes to θW and θu_*. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Span)
namespace PaperII.SYChart.Swap

variable {B C H U V W m w θ b g u Y Z X a : ℝ}

theorem anchored (hC : 1 ≤ C) (hc : C^3 ≤ B) (hH : 0 < H) (ht : 0 < θ)
    (hw : |w| ≤ θ*H) (hw' : θ*H ≤ C*|w|)
    (hb : |b| ≤ C) (hb' : 1 ≤ C*|b|) (hg : Span C H g W) :
    |w*b*g| ≤ B*(θ*W) ∧ θ*W ≤ B*|w*b*g| := by
  have hp : 0 < C := by linarith
  have hCB : C ≤ B := (le_self_pow₀ hC (by norm_num)).trans hc
  have hn : 0 ≤ W := (by positivity : 0 ≤ H*|g|).trans hg.lo
  constructor
  · calc
      _ ≤ θ*H*B*|g| := pairs (pairs hw (hb.trans hCB)) le_rfl
      _ = B*(θ*(H*|g|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg.lo ht.le) (by linarith)
  calc
    _ ≤ θ*(C*(H*|g|)) := by have := hg.hi;gcongr
    _ = C*(θ*H)*1*|g| := by ring
    _ ≤ C*(C*|w|)*(C*|b|)*|g| := by gcongr
    _ = C^3*|w*b*g| := by rw [abs_mul,abs_mul];ring
    _ ≤ _ := by gcongr

structure Axes (B θ W m w b g u a X Y Z : ℝ) : Prop where
  nonzero : X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0
  yz : Y = w*b*Z ∧ Z = w*g
  model : a = 0 ∨ a = 1
  ratio : |X/Y| ≤ B*localX θ (m*W)/(θ*W)
  drift : |w/X-(1-a)| ≤ 1/B^7
  shear : |w*b*u*Y/X-a| ≤ 1/B^7

theorem build_axes (hB : 8 ≤ B) (hW : 0 < W) (ht : 0 < θ) (hw : w ≠ 0)
    (hg : |w*b*g| ≤ B*(θ*W) ∧ θ*W ≤ B*|w*b*g|)
    (hu : |w*b*u| ≤ B*(θ*m) ∧ θ*m ≤ B*|w*b*u|)
    (ha : (a = 1 ∧ θ = thetaQ B ∧ cutoff B ≤ m*W) ∨
          (a = 0 ∧ θ = thetaR B ∧ m*W ≤ cutoff B)) :
    ∃ X, Axes B θ W m w b g u a X (w*b*(w*g)) (w*g) := by
  have h : 0 < B := by linarith
  let l := w*b*g
  let k := w*b*u
  let Y := w*b*(w*g)
  have hl : l ≠ 0 := abs_pos.mp (pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity : 0 < θ*W) hg.2) h.le)
  have ey : Y = w*l := by unfold Y l;ring
  have hY : Y ≠ 0 := ey.symm ▸ mul_ne_zero hw hl
  have hZ : w*g ≠ 0 := right_ne_zero_of_mul hY
  have hh : B^2*(1/B^9) = 1/B^7 := by field_simp;ring
  have hpos : 0 < |l| := abs_pos.mpr hl
  rcases ha with ⟨rfl,rfl,hq⟩|⟨rfl,rfl,hr⟩
  · obtain ⟨_,hx,hx'⟩ := order_Q hB hq
    have hm : 0 < m*W := lt_of_lt_of_le (by unfold cutoff; positivity) hq
    have hk : k ≠ 0 := abs_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le
      (mul_pos ht (pos_of_mul_pos_left hm hW.le)) hu.2) h.le)
    have he : k*Y = w*(k*l) := by rw [ey];ring
    refine ⟨k*Y,⟨mul_ne_zero hk hY,hY,hZ⟩,⟨rfl,rfl⟩,.inr rfl,?_,?_,?_⟩
    · change |k*Y/Y| ≤ _
      rw [mul_div_cancel_right₀ _ hY,hx]
      exact hu.1.trans_eq (by field_simp;ring)
    · change |w/(k*Y)-(1-1)| ≤ _
      rw [sub_self,sub_zero,he,← div_div,div_self hw,abs_div,abs_one]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hx' (sq_nonneg B)).trans_eq hh)
      rw [← mul_div_assoc,div_le_div_iff₀ (abs_pos.mpr (mul_ne_zero hk hl))
        (by positivity),one_mul,mul_one,abs_mul]
      exact (show (thetaQ B)^2*(m*W) = (thetaQ B*m)*(thetaQ B*W) by ring).le.trans
        ((mul_le_mul hu.2 hg.2 (by positivity) (by positivity)).trans_eq (by unfold k l; ring))
    · change |k*Y/(k*Y)-1| ≤ _
      rw [div_self (mul_ne_zero hk hY),sub_self,abs_zero]
      positivity
  · obtain ⟨_,_,hx,hx'⟩ := order_R hB hr
    refine ⟨w,⟨hw,hY,hZ⟩,⟨rfl,rfl⟩,.inl rfl,?_,?_,?_⟩
    · change |w/Y| ≤ _
      rw [ey,← div_div,div_self hw,abs_div,abs_one,hx,mul_one,
        div_le_div_iff₀ hpos (by positivity),one_mul]
      exact hg.2
    · rw [div_self hw,sub_zero,sub_self,abs_zero]
      positivity
    · change |k*Y/w-0| ≤ _
      rw [sub_zero,ey,← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ hw]
      refine (pairs hu.1 hg.1).trans ?_
      exact (show B*(thetaR B*m)*(B*(thetaR B*W)) = B^2*((thetaR B)^2*(m*W))
        by ring).le.trans ((mul_le_mul_of_nonneg_left hx' (sq_nonneg B)).trans_eq hh)

#print axioms anchored
#print axioms build_axes
end PaperII.SYChart.Swap
end

/-! I1653–1665. One uniform perturbation bound on all six components,
with the choice of branch made only from the exact displacement. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.SYChart.Swap

variable {B H U V W m w θ b g u Y Z X a α β γ D v : ℝ}

theorem small (hB : 256 ≤ B) :
    1/B^7 ≤ 1/2 ∧ 259*(1/B^7) ≤ 1/B^4 ∧ 65536*(1/B^4) ≤ 1 := by
  have h1 : 1 ≤ B := by linarith
  have h : 0 < B := by linarith
  have h2 : 2 ≤ B^7 := (by linarith : 2 ≤ B).trans (le_self_pow₀ h1 (by norm_num))
  have h3 : 259 ≤ B^3 := by
    calc
      _ ≤ (256:ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  have h4 : 65536 ≤ B^4 := by
    calc
      _ ≤ (256:ℝ)^4 := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨one_div_le_one_div_of_le (by norm_num) h2,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1/B^7)).trans_eq
      (by field_simp;ring)
  · exact (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 1/B^4)).trans_eq
      (by field_simp)

theorem Axes.error (axes : Axes B θ W m w b g u a X Y Z)
    (hB : 256 ≤ B) (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (ht : 0 < θ) (ht' : θ ≤ thetaQ B)
    (hw : |w| ≤ θ*H) (ha : H*|α| ≤ U) (hd : H*|D| ≤ V) (hb : 1 ≤ B*|β|)
    (hm0 : 0 ≤ m) (hm : m ≤ B*(V/H)*(1+U*V/H))
    (hr : U*V/H ≤ B) (hs : B^9 ≤ V*W/H)
    (hβ : Rel (1/B^7) β b) (hγ : Rel (1/B^7) γ g) (hu : Rel (64*(1/B^7)) v u) :
    localError a (1/B^4) X Y Z w α β γ D v := by
  have h : 0 < B := by linarith
  obtain ⟨he,he',_⟩ := small hB
  have hh : 1/B^7 ≤ 1/B^4 := by linarith [show 0 ≤ 1/B^7 by positivity]
  refine core axes.nonzero.2.1 axes.nonzero.2.2 axes.yz.1 axes.yz.2
    hβ hu hγ axes.model (by positivity) (by linarith) he' axes.shear
    (axes.drift.trans hh) ?_
  have h1 := nontriangular hH hU hV hW (by linarith : 1 ≤ B) ht hw ha hd hb hm0 hm axes.ratio
  have he'' := order_budget (by linarith : 8 ≤ B) (by positivity) hr hs ht.le ht'
  have h2 : budget (U*V/H) (V*W/H) θ ≤ 1/B^6 := by
    linarith only [he'',ht,show 0 ≤ 1/B^9 by positivity]
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by field_simp;ring))

#print axioms small
#print axioms Axes.error
end PaperII.SYChart.Swap
end

/-! I1641–1665, II1368–1405. Apply the comparison to the actual swap
path on the same prepared slot. The rate, jet and axis bounds enter
before the path estimate and no propagator estimate is a hypothesis. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C θ a : ℝ}

theorem freeze_cost (hB : 256 ≤ B) (hu : 8*U^2 ≤ B^2)
    (ht : θ ≤ thetaQ B) (hw : |σ*δ| ≤ θ*(2:ℝ)^e) :
    8*|σ*δ| *U^2 ≤ 1/B^7*(2:ℝ)^e := by
  have hb : 0 < B := by linarith
  have hw' := hw.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  calc
    _ = |σ*δ| *(8*U^2) := by ring
    _ ≤ thetaQ B*(2:ℝ)^e*B^2 := mul_le_mul hw' hu (by positivity)
      (by unfold thetaQ; positivity)
    _ = _ := by unfold thetaQ;field_simp;ring

theorem beta_upper (hest : SlotEstimate A j h t x r U e I)
    (hK : 1 ≤ K) (y : ℝ) (hy : y ∈ I) :
    let D := 1+5*(Wbound 6 b.1 K)^2
    |gaugeRate A j h x y 1| ≤ D+D^2 := by
  intro D
  let s := slotRate A j h x y
  have hs : ∀ i, |s i| ≤ D := PaperII.SVChart.signed_rate_bound hest hK y hy
  change |s 1-s 2*s 3| ≤ _
  exact (abs_sub _ _).trans (add_le_add (hs 1) ((pairs (hs 2) (hs 3)).trans_eq (by ring)))

theorem AllJets.normalized (hj : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hB : 256 ≤ B) (hCB : C ≤ B) (hU : U ≤ C) (hu : 8*U^2 ≤ B^2)
    (ht : 0 < θ) (ht' : θ ≤ thetaQ B)
    (hw : |σ*δ| ≤ θ*(2:ℝ)^e)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let m := exactSize A j h x e I
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    0 < W → R*V/H ≤ B → B^9 ≤ V*W/H → 0 ≤ m → m ≤ B*(V/H)*(1+R*V/H) →
    ∀ X Y Z, Axes B θ W m (σ*δ) (G 1) (G 5) v a X Y Z →
    ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
      ‖Swap.normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro H R V W m G v hW hR hσ hm0 hm X Y Z axes p s hs
  have hp : 0 < B := by linarith
  have h0 : ψ 0 ∈ I := by
    simpa using S.member 0 ⟨le_rfl,by norm_num⟩
  have hn (y : ℝ) (hy : y ∈ I) : gaugeRate A j h x y 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb y hy)) (by linarith))
  have hsmall := freeze_cost hB hu ht' hw
  refine compared_actual S hc axes.nonzero.1 axes.nonzero.2.1 axes.nonzero.2.2
    axes.model (by positivity) (small hB).2.2 ?_ p s hs
  intro y hy
  have hmem := S.member y hy
  refine ⟨hn _ hmem,axes.error hB (by positivity)
    (zero_le_one.trans (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
    hW ht ht' hw ?_ ?_ ?_ hm0 hm hR hσ (hj.toY.freeze S hr hsmall y hy 1)
    (hj.toY.freeze S hr hsmall y hy 5) (hj.frozen_u S hr hsmall (small hB).1 (hn _ h0) y hy)⟩
  · exact (hj.toY.gauge_span hU _ hmem 0 (.inl rfl)).lo.trans (le_max_right _ _)
  · exact (hj.toY.gauge_span hU _ hmem 3 (.inr (.inr (.inl rfl)))).lo.trans (le_max_right _ _)
  · exact (hb _ hmem).trans (mul_le_mul_of_nonneg_right hCB (abs_nonneg _))

#print axioms freeze_cost
#print axioms beta_upper
#print axioms AllJets.normalized
end PaperII.SYChart.Swap
end

/-! II1368–1405. Compare every row of the complete transformed path
with its model on a scaled portion of the actual prepared interval.
The assumptions are the stopped data, conditioning inequalities, the
two product tests and the prescribed comparison fraction. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C θ a : ℝ}

def Branch (B x a θ : ℝ) :=
  (a = 1 ∧ θ = thetaQ B ∧ cutoff B ≤ x) ∨ (a = 0 ∧ θ = thetaR B ∧ x ≤ cutoff B)

theorem branch_exists (B x : ℝ) : ∃ a θ, Branch B x a θ := by
  rcases le_total (cutoff B) x with h|h
  · exact ⟨1,thetaQ B,.inl ⟨rfl,rfl,h⟩⟩
  · exact ⟨0,thetaR B,.inr ⟨rfl,rfl,h⟩⟩

theorem Branch.step {u : ℝ} (ha : Branch B u a θ) (hB : 256 ≤ B) :
    0 < θ ∧ θ ≤ thetaQ B := by
  have h : 8 ≤ B := by linarith
  rcases ha with ⟨_,rfl,hx⟩|⟨_,rfl,hx⟩
  · exact ⟨(order_Q h hx).1,le_rfl⟩
  · exact ⟨(order_R h hx).1,(order_R h hx).2.1⟩

structure Conditioning (b : Five 6) (K U C B : ℝ) : Prop where
  speed : 1 ≤ K
  width : 0 ≤ U
  size : 1 ≤ C
  lower : U ≤ C
  fourth : U^4 ≤ C
  anchor : let D := 1+5*(Wbound 6 b.1 K)^2
           D+D^2 ≤ C
  step : 8*U^2 ≤ B^2
  compare : C^3 ≤ B
  coefficient : 4*C^6 ≤ B
  enough : 256 ≤ B

theorem AllJets.full_comparison (hj : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hc : b.1.index = 4) (hr : 1 ≤ r) (k : Conditioning b K U C B)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let m := exactSize A j h x e I
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    let w := σ*δ
    R*V/H ≤ B → B^9 ≤ V*W/H → Branch B (m*W) a θ → |w| ≤ θ*H → θ*H ≤ C*|w| →
    ∃ X Y Z, Axes B θ W m w (G 1) (G 5) v a X Y Z ∧
      ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
        ‖Swap.normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro H R V W m G v w hR hσ ha hw hw'
  have hH : 0 < H := by unfold H;positivity
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) k.enough
  have hC : 0 < C := zero_lt_one.trans_le k.size
  have hVW := (le_div_iff₀ hH).mp hσ
  have hW : 0 < W := pos_of_mul_pos_right
    ((by positivity : 0 < B^9*H).trans_le hVW) hV.le
  have h0 : ψ 0 ∈ I := by simpa using S.member 0 ⟨le_rfl,by norm_num⟩
  have hn (y : ℝ) (hy : y ∈ I) : gaugeRate A j h x y 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb y hy)) hC.le)
  obtain ⟨ht,ht'⟩ := ha.step k.enough
  have hw0 := abs_pos.mp (pos_of_mul_pos_right ((mul_pos ht hH).trans_le hw') hC.le)
  have hb0 : |G 1| ≤ C := (beta_upper hest k.speed _ h0).trans k.anchor
  have hg := hj.toY.gauge_span k.lower _ h0 5 (.inr (.inr (.inr rfl)))
  have hv := hj.exact_span k.width k.fourth hn _ h0
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ H*|v|).trans hv.lo
  have hs : 1+5*(Wbound 6 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have hm : m ≤ B*(V/H)*(1+R*V/H) := by
    have h1 := hj.displacement hest hr k.size k.width k.lower ⟨_,h0⟩ k.speed hs hb
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      k.coefficient (by positivity)) (by positivity))
  have hCB : C ≤ B := (le_self_pow₀ k.size (by norm_num)).trans k.compare
  obtain ⟨X,axes⟩ := build_axes (by linarith [k.enough] : 8 ≤ B) hW ht hw0
    (anchored k.size k.compare hH ht hw hw' hb0 (hb _ h0) hg)
    (anchored k.size k.compare hH ht hw hw' hb0 (hb _ h0) hv) ha
  exact ⟨X,_,_,axes,hj.normalized S hc hr k.size k.enough hCB k.lower k.step ht ht'
    hw hb hW hR hσ hm0 hm _ _ _ axes⟩

#print axioms branch_exists
#print axioms Branch.step
#print axioms AllJets.full_comparison
end PaperII.SYChart.Swap
end


/-! Uniform conditioning before the two comparison fractions are chosen.
The matrix-entry tolerance is independent of the final size parameter. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
namespace PaperII.SYChart.Swap

structure Powers (K U N C B L ε : ℝ) : Prop where
  n8 : 8 ≤ N
  nc : N^10 ≤ C
  nb : N^100 ≤ B
  cond : ∀ b, Conditioning b K U C B
  bl : B^12 ≤ L
  pos : 0 < ε
  unit : ε ≤ 1
  small : 8388608*(1/B^4) ≤ ε
  cb : C+1 ≤ B
  b8 : 8 ≤ B
  nl : N^60 ≤ L

variable {N C B K U : ℝ}

private theorem cond_scalars (hn : 8 ≤ N) (hb : N^100 ≤ B) (hc : C = N^10) :
    1 ≤ C ∧ N ≤ C ∧ N^4 ≤ C ∧ N+N^2 ≤ C ∧ 8*N^2 ≤ B^2 ∧
    C^3 ≤ B ∧ 4*C^6 ≤ B ∧ 256 ≤ B ∧ C+1 ≤ B := by
  subst C
  have h1 : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have hg (i : ℕ) (hi : i ≤ 100) : N^i ≤ B := (pow_le_pow_right₀ h1 hi).trans hb
  have h10 : N ≤ N^10 := by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 10 by decide)
  have h3 : 256 ≤ B := ((by norm_num : (256:ℝ) ≤ 8^3).trans
    (pow_le_pow_left₀ (by norm_num) hn 3)).trans (hg 3 (by decide))
  refine ⟨one_le_pow₀ h1,h10,pow_le_pow_right₀ h1 (by decide),?_,?_,?_,?_,h3,?_⟩
  · refine le_trans ?_ (pow_le_pow_right₀ h1 (show 3 ≤ 10 by decide))
    nlinarith only [hn,mul_le_mul_of_nonneg_right hn hp.le,
      mul_le_mul_of_nonneg_right hn (sq_nonneg N)]
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hg 2 (by decide)) 2)
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 8 ≤ N^2 by nlinarith) (sq_nonneg N)]
  · rw [← pow_mul]
    exact hg _ (by decide)
  · rw [← pow_mul]
    refine le_trans ?_ (hg 61 (by decide))
    rw [pow_succ' N 60]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine le_trans ?_ (hg 11 (by decide))
    rw [pow_succ']
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ N^10 by positivity),h10,hn]

theorem condition_model {r : ℕ} {D : Five 6 → ℝ} {M : ℝ}
    (hK : 1 ≤ K) (hU : 0 ≤ U) (hM : 1 ≤ M)
    (hc : ComparisonBound 6 r K U D M) (hN : M ≤ N)
    (hn : 8 ≤ N) (hb : N^100 ≤ B) (hC : C = N^10) :
    (∀ b, Conditioning b K U C B) ∧ C+1 ≤ B ∧ 8 ≤ B := by
  obtain ⟨h1,h₂,h4,h₃,hs,hc3,hc6,hb',hcb⟩ := cond_scalars hn hb hC
  have hu : U ≤ N := (show U ≤ M by linarith only [hc.comparison,hM]).trans hN
  refine ⟨?_,hcb,by linarith only [hb']⟩
  intro b
  refine ⟨hK,hU,h1,hu.trans h₂,(pow_le_pow_left₀ hU hu 4).trans h4,?_,?_,hc3,hc6,hb'⟩
  · have hbound := (hc.speed b).trans hN
    exact (add_le_add hbound (pow_le_pow_left₀ (by positivity) hbound 2)).trans h₃
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hu 2) (by norm_num)).trans hs

#print axioms cond_scalars
#print axioms condition_model
end PaperII.SYChart.Swap
end

/-! Choose a single pair of powers for all slots, before the final
short-scale exponent. Include a freely imposed lower bound on b. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
namespace PaperII.SYChart.Swap

private theorem precision_power (P : ℝ) (hP : 2 ≤ P) (k b : ℕ) (h : 23+k ≤ b) :
    8388608*(1/(P^b)^4) ≤ (P^k)⁻¹ := by
  have hp : 1 ≤ P := by linarith
  have h23 : 8388608 ≤ P^23 :=
    (show (8388608:ℝ) = 2^23 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) hP _)
  have hgoal : 8388608*P^k ≤ (P^b)^4 := by
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right h23 (by positivity)).trans
      ((pow_add P 23 k).ge.trans (pow_le_pow_right₀ hp (by omega)))
  rw [← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hgoal

theorem power_choice (n k b₀ : ℕ) (hn : 3 ≤ n) :
    ∃ c b : ℕ, b₀ ≤ b ∧ ∀ l : ℕ, 12*b + 60*n ≤ l →
      ∀ P : ℝ, 2 ≤ P → ∀ {g r : ℕ} {K U : ℝ} {D : Five 6 → ℝ},
        1 ≤ K → 0 ≤ U → ComparisonBound 6 r K U D (P^g) → 5*g ≤ n →
        Powers K U (P^n) (P^c) (P^b) (P^l) (P^k)⁻¹ := by
  let b := b₀+100*n+k+23
  refine ⟨n*10,b,by unfold b;omega,?_⟩
  intro l hl P hP g r K U D hK hU hc hg
  have hp : 1 ≤ P := by linarith
  have h8 : 8 ≤ P^n := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 3
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans (h.trans (pow_le_pow_right₀ hp hn))
  have hnB : (P^n)^100 ≤ P^b := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by unfold b;omega)
  obtain ⟨hcond,hcb,hb⟩ := condition_model hK hU (one_le_pow₀ hp) hc
    (pow_le_pow_right₀ hp (by omega)) h8 hnB (pow_mul P n 10)
  refine ⟨h8,(pow_mul P n 10).ge,hnB,hcond,?_,by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ hp),precision_power P hP k b (by unfold b;omega),
    hcb,hb,?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)

#print axioms precision_power
#print axioms power_choice
end PaperII.SYChart.Swap
end
