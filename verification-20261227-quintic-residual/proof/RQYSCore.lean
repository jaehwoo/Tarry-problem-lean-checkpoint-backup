import RQYSSlope
import RQYSFreeze

/-! I1660. The reference systems use a=1 (Q) or a=0 (R).
The coefficients are homogeneous rows with the right action. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

/-! I1660–1665. Apply the interval estimate to the actual moving
coordinates G G₀⁻¹. For the smallness range used here it suffices
to absorb the uniform maximum of the position into the left side. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

/-! I1643–1658. Explicit polynomial comparison fractions chosen before x.
The two tests include the common endpoint and permit a smaller time
step within a fixed factor by absorbing that factor into conditioning. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

/-! I1649–1653. Account separately for the lower shear and the diagonal.
The scale ratio allows signed axes and conditioning factors. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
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
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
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
    (x : Base 5) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ X Y Z : ℝ) (p : Row) (s : ℝ) :=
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
end PaperII.RYChart.Swap
end

/-! Normalization at the anchor and variation of all core entries.
The mixed branch can have zero A coefficient throughout. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end
