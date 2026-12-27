import RQYFrames
import QuarticLog

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

open PaperII.Quartic (lg budget lg_one budget_ge)

theorem log_bound (n e : ℕ) :
    ∃ b : ℕ, ∀ {P H d B L : ℝ}, 2 ≤ P → 0 < d → d ≤ 1 →
      1 ≤ H → H ≤ P^e/d → 1 ≤ B → B ≤ P^n → 1 ≤ L → L ≤ B →
      0 ≤ logFactor B L H ∧ logFactor B L H ≤ (budget P d)^b := by
  let D := 4*(n:ℝ)+e+2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (D / Real.log 2 + 1) (by norm_num : (1:ℝ) < 2)
  refine ⟨b+1,?_⟩
  intro P H d B L hP hd hd' hh hH hB hb' hL hl
  have hp : 0 < P := by linarith
  have hp' := Real.log_nonneg (by linarith : 1 ≤ P)
  have hdi := Real.log_nonneg ((one_le_inv₀ hd).mpr hd')
  have hg := lg_one hP hd hd'
  have h1 : 0 < lg P d := zero_lt_one.trans_le hg
  have hbp := hP.trans (budget_ge hP hd hd')
  have hl' : 1+L ≤ P*B := by
    linarith only [mul_le_mul_of_nonneg_right hP (zero_le_one.trans hB),hl,hB]
  have hlogB := Real.log_le_log (by positivity) hb'
  have hlogH := Real.log_le_log (by positivity) hH
  have hlogL := Real.log_le_log (by positivity) hl'
  rw [Real.log_pow] at hlogB
  rw [div_eq_mul_inv,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlogH
  rw [Real.log_mul (by positivity) (by positivity)] at hlogL
  have hlog : 3*Real.log B+Real.log H+Real.log (1+L) ≤ D*lg P d := by
    unfold D lg
    linarith only [hlogB,hlogH,hlogL, hp',hdi,
      show 0 ≤ (n:ℝ)*Real.log d⁻¹ by positivity,
      show 0 ≤ (e:ℝ)*Real.log d⁻¹ by positivity,
      Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) n]
  constructor
  · unfold logFactor
    have hb0 := Real.log_nonneg hB
    have hh0 := Real.log_nonneg hh
    have hl0 := Real.log_nonneg (show 1 ≤ 1+L by linarith)
    positivity
  calc
    _ ≤ D*lg P d / Real.log 2 + lg P d := add_le_add
      (div_le_div_of_nonneg_right hlog h₂.le) hg
    _ = (D / Real.log 2+1)*lg P d := by ring
    _ ≤ (budget P d)^b*budget P d := mul_le_mul
      (hb.le.trans (pow_le_pow_left₀ (by norm_num) hbp _))
      (le_mul_of_one_le_left h1.le (by linarith)) h1.le (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ _ _).symm

#print axioms log_bound

end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

variable {H U V W B L A Z T t : ℝ}

private theorem inflated {x y : ℝ} (hB : 8 ≤ B)
    (hy : 0 ≤ y) (hx : x ≤ B*y) : y+x ≤ B^2*y := by
  have h : 1+B ≤ B^2 := by nlinarith
  linarith only [hx,mul_le_mul_of_nonneg_right h hy]

private theorem inflated3 {x y z : ℝ} (hB : 8 ≤ B)
    (hy : 0 ≤ y) (hx : x ≤ B*y) (hz : z ≤ B*y) : x+y+z ≤ B^2*y := by
  have h : B+1+B ≤ B^2 := by nlinarith
  linarith only [hx,hz,mul_le_mul_of_nonneg_right h hy]

private theorem mixed_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) :
    fullCost H U V W .mixed ≤ B^8 * sliceCost H U V W .mixed := by
  let M := max U W
  have hb : 1 ≤ B := by linarith
  have hm : 1 ≤ M := hu.trans (le_max_left _ _)
  have hR := inflated hB (by positivity) h₁
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*M) := by
    have hU : U ≤ M := le_max_left _ _
    have hW : W ≤ M := le_max_right _ _
    have hx : U*V*W ≤ B*H*M := mul_le_mul h₁ hW (by positivity) (by positivity)
    have h : 2+B ≤ B^2 := by nlinarith
    linarith only [hx,mul_le_mul_of_nonneg_left (add_le_add hU hW) (show 0 ≤ H by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ H*M by positivity)]
  calc
    _ ≤ U*(B^2*H)*(B^2*(H*M))*V*W*V := by
      simp only [fullCost]
      gcongr
    _ = B^4 * sliceCost H U V W .mixed := by simp only [sliceCost,M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide))
      (by simp only [sliceCost]; positivity)

private theorem chain_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : H ≤ V*W) :
    fullCost H U V W .chain ≤ B^8 * sliceCost H U V W .chain := by
  have hb : 1 ≤ B := by linarith
  have hR : H+U*V ≤ 2*(U*V) := by linarith only [h₁]
  have hS : H*(U+W)+U*V*W ≤ 3*(U*V*W) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ W),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ U)]
  have hE : H+V*W ≤ 2*(V*W) := by linarith only [h₂]
  calc
    _ ≤ U*(2*(U*V))*(3*(U*V*W))*(2*(V*W))*W := by simp only [fullCost]; gcongr
    _ = 12 * sliceCost H U V W .chain := by simp only [sliceCost]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((by norm_num : (12:ℝ) ≤ 8^8).trans (pow_le_pow_left₀ (by norm_num) hB _))
      (by simp only [sliceCost]; positivity)

private theorem linear_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : V*W ≤ B*H) :
    fullCost H U V W .linear ≤ B^8 * sliceCost H U V W .linear := by
  have hb : 1 ≤ B := by linarith
  have hR : H+U*V ≤ 2*(U*V) := by linarith only [h₁]
  have hE := inflated hB (by positivity) h₂
  have hF : W ≤ B*(H/V) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact h₂
  have hu' : U*V*W ≤ B*(H*U) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U by positivity)]
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*U) := by
    rw [mul_add,add_comm (H*U)]
    exact inflated3 hB (by positivity)
      ((mul_le_mul_of_nonneg_right h₁ (show 0 ≤ W by positivity)).trans hu') hu'
  calc
    _ ≤ U*(2*(U*V))*(B^2*(H*U))*(B^2*H)*(B*(H/V)) := by simp only [fullCost]; gcongr
    _ = 2*B^5 * sliceCost H U V W .linear := by simp only [sliceCost];ring
    _ ≤ _ := by
      have h : 2 ≤ B^3 := (by linarith : 2 ≤ B).trans (le_self_pow₀ hb (by decide))
      have h' : 2*B^5 ≤ B^8 := by
        rw [show 8 = 3+5 by decide,pow_add]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      exact mul_le_mul_of_nonneg_right h' (by simp only [sliceCost]; positivity)

private theorem swap_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) (h₂ : H ≤ V*W) :
    fullCost H U V W .swapMixed ≤ B^8 * sliceCost H U V W .swapMixed := by
  have hb : 1 ≤ B := by linarith
  have hE : H+V*W ≤ 2*(V*W) := by linarith only [h₂]
  have hw' : U*V*W ≤ B*(H*W) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ W by positivity)]
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*W) := by
    rw [mul_add]
    apply inflated3 hB (by positivity) _ hw'
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U by positivity),hw']
  calc
    _ ≤ U*(B^2*(H*W))*V*(2*(V*W))*W*U := by simp only [fullCost]; gcongr
    _ = 2*B^2 * sliceCost H U V W .swapMixed := by simp only [sliceCost];ring
    _ ≤ _ := by
      have h : 2 ≤ B^6 := (by linarith : 2 ≤ B).trans (le_self_pow₀ hb (by decide))
      have h' : 2*B^2 ≤ B^8 := by
        rw [show 8 = 6+2 by decide,pow_add]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      exact mul_le_mul_of_nonneg_right h' (by simp only [sliceCost]; positivity)

theorem full_le (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hL : 1 ≤ L) (ha : L ≤ A) (hz : L ≤ Z) (ha' : A ≤ B) (_hz' : Z ≤ B)
    {r : Regime} (hr : Allowed L A Z T H U V W t r) :
    fullCost H U V W r ≤ B^8 * sliceCost H U V W r := by
  have h1 := (le_mul_of_one_le_left (show 0 ≤ H by positivity) hL)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ H by positivity)
  have h3 := mul_le_mul_of_nonneg_right hz (show 0 ≤ H by positivity)
  have h4 := mul_le_mul_of_nonneg_right ha' (show 0 ≤ H by positivity)
  have h6 := h2.trans h4
  cases r <;> simp only [Allowed] at hr
  · exact mixed_full hB hh hu hv hw (hr.1.trans h4)
  · exact linear_full hB hh hu hv hw (h1.trans (h2.trans hr.1)) (hr.2.le.trans h6)
  · exact chain_full hB hh hu hv hw (h1.trans hr.1) (h1.trans hr.2)
  · exact swap_full hB hh hu hv hw (hr.2.1.le.trans h6) (h1.trans (h3.trans hr.1))
  · exact swap_full hB hh hu hv hw (hr.2.1.le.trans h6) (h1.trans (h3.trans hr.1))

#print axioms inflated
#print axioms inflated3
#print axioms mixed_full
#print axioms linear_full
#print axioms chain_full
#print axioms swap_full
#print axioms full_le

end PaperII.RYChart
end

/-! Allow a unit level discrepancy. Translate on the right to the
exact slice before rounding, retaining the induced error in b or c. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

variable {A R S D E F q : ℝ} {x : Gp}

theorem shift_level {j : Fin 6}
    (ha : 1 ≤ A) (hd : 1 ≤ D) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E)
    (hj : j = 1 ∨ j = 3 ∨ j = 4) (h : Rect A R S D E F x)
    (he : |x j-q| ≤ 1) :
    ∃ y u : Gp, Rect (2*A) (2*R) (2*S) (2*D) (2*E) (2*F) y ∧
      y j = q ∧ x = originalUpperAffineComp y u ∧ ‖u‖ ≤ 1 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have grow {s r : ℝ} (h : |s| ≤ r) := h.trans (le_mul_of_one_le_left
    ((abs_nonneg _).trans h) (by norm_num : (1:ℝ) ≤ 2))
  have level {s r : ℝ} (h : |s| ≤ r) (hr : 1 ≤ r) (h' : |s-q| ≤ 1) : |q| ≤ 2*r := by
    rw [show q = s-(s-q) by ring]
    exact (abs_sub _ _).trans (by linarith only [h,h',hr])
  rcases hj with rfl|rfl|rfl
  · refine ⟨![x 0,q,x 2,x 3,x 4,x 5],![0,x 1-q,0,0,0,0],
      ⟨grow a,level b (ha.trans har) he,grow c,grow d,grow e,grow f⟩,rfl,?_,?_⟩
    · ext i
      fin_cases i <;> simp [originalUpperAffineComp]
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs,he]
  · refine ⟨![x 0,x 1-x 0*(x 3-q),x 2,q,x 4,x 5],![0,0,0,x 3-q,0,0],
      ⟨grow a,correction b a he har,grow c,level d hd he,grow e,grow f⟩,rfl,?_,?_⟩
    · ext i
      fin_cases i <;> simp [originalUpperAffineComp]
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs,he]
  · refine ⟨![x 0,x 1,x 2-x 0*(x 4-q),x 3,q,x 5],![0,0,0,0,x 4-q,0],
      ⟨grow a,grow b,correction c a he (har.trans hrs),grow d,level e (hd.trans hde) he,grow f⟩,
      rfl,?_,?_⟩
    · ext i
      fin_cases i <;> simp [originalUpperAffineComp]
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs,he]

theorem thicken {j : Fin 6} {N : Finset Gp}
    (ha : 1 ≤ A) (hd : 1 ≤ D) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E)
    (hj : j = 1 ∨ j = 3 ∨ j = 4)
    (hn : ∀ y, Rect (2*A) (2*R) (2*S) (2*D) (2*E) (2*F) y → y j = q → Near N y)
    (h : Rect A R S D E F x) (he : |x j-q| ≤ 1) : Approx N x := by
  obtain ⟨y,u,hy,hq,hxu,hu⟩ := shift_level ha hd har hrs hde hj h he
  obtain ⟨g,hg,v,hvy,hv⟩ := hn y hy hq
  refine ⟨g,hg,originalUpperAffineComp v u,?_,(prod_bound hv hu).trans (by norm_num)⟩
  rw [hxu,hvy,originalUpperAffineComp_assoc]

#print axioms shift_level
#print axioms thicken

end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

variable {H U V W B : ℝ}

def CommonNet (r : Regime) (q cost : ℝ) (H U V W B : ℝ) :=
  ∃ N : Finset Gp, (N.card : ℝ) ≤ cost ∧
    ∀ x, Inside H U V W B x → |x (cutAxis r)-q| ≤ 1 → Approx N x

theorem full_cover (r : Regime) (q : ℝ)
    (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (hb : 1 ≤ B) :
    CommonNet r q (3888*(2*B)^6*fullCost H U V W r) H U V W B := by
  let A := B*U
  let R := B*(H+U*V)
  let S := B*(H*(U+W)+U*V*W)
  let D := B*V
  let E := B*(H+V*W)
  let F := B*W
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hb hu
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hb hv
  have hf : 1 ≤ F := one_le_mul_of_one_le_of_one_le hb hw
  have har : A ≤ R := mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (by positivity) hv).trans (le_add_of_nonneg_left (by positivity))) (by positivity)
  have hrs : R ≤ S := mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right (by positivity) (by linarith))
    (le_mul_of_one_le_right (by positivity) hw)) (by positivity)
  have hde : D ≤ E := mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (by positivity) hw).trans (le_add_of_nonneg_left (by positivity))) (by positivity)
  have to_rect {x : Gp} (h : Inside H U V W B x) : Rect A R S D E F x :=
    ⟨h.a,h.b,h.c,h.d,h.e,h.f⟩
  have ha' : 1 ≤ 2*A := by linarith
  have hr' : 1 ≤ 2*R := by linarith
  have hs' : 1 ≤ 2*S := by linarith
  have hd' : 1 ≤ 2*D := by linarith
  have he' : 1 ≤ 2*E := by linarith
  have hf' : 1 ≤ 2*F := by linarith
  have scale {s t : ℝ} (h : s ≤ t) := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have thick {j : Fin 6} {N : Finset Gp} (hj : j = 1 ∨ j = 3 ∨ j = 4)
      (hn : ∀ y, Rect (2*A) (2*R) (2*S) (2*D) (2*E) (2*F) y → y j = q → Near N y)
      (x : Gp) (h : Inside H U V W B x) (hx : |x j-q| ≤ 1) : Approx N x :=
    thicken ha hd har hrs hde hj hn (to_rect h) hx
  have hM : CommonNet .mixed q (3888*(2*B)^6*fullCost H U V W .mixed) H U V W B := by
    obtain ⟨N,hN,_,hn⟩ := mesh_e ha' hr' hs' hd' he' hf' (scale har) (scale hrs) q
    refine ⟨N,hN.trans ?_,thick (j:=4) (by simp) hn⟩
    calc
      _ = 1944*(2*B)^6*fullCost H U V W .mixed := by simp only [A,R,S,D,F,fullCost];ring
      _ ≤ _ := by simp only [fullCost]; gcongr;norm_num
  have hL : CommonNet .linear q (3888*(2*B)^6*fullCost H U V W .linear) H U V W B := by
    obtain ⟨N,hN,_,hn⟩ := mesh_d ha' hr' hs' hd' he' hf' (scale har) (scale hrs) (scale hde) q
    refine ⟨N,hN.trans ?_,thick (j:=3) (by simp) hn⟩
    calc
      _ = 3888*(2*B)^5*fullCost H U V W .linear := by simp only [A,R,S,E,F,fullCost];ring
      _ ≤ _ := by
        have hh' : 1 ≤ 2*B := by linarith
        simp only [fullCost]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hh' (by decide)) (by positivity)) (by positivity)
  have hS : CommonNet .swapMixed q (3888*(2*B)^6*fullCost H U V W .swapMixed) H U V W B := by
    obtain ⟨N,hN,_,hn⟩ := mesh_b ha' hr' hs' hd' he' hf' (scale har) (scale hrs) (scale hde) q
    refine ⟨N,hN.trans ?_,thick (j:=1) (by simp) hn⟩
    calc
      _ = 1944*(2*B)^6*fullCost H U V W .swapMixed := by simp only [A,S,D,E,F,fullCost];ring
      _ ≤ _ := by simp only [fullCost]; gcongr; norm_num
  cases r
  · exact hM
  · exact hL
  · exact hL
  · exact hS
  · exact hS

#print axioms full_cover

end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

variable {P K C H U V W B L A Z T t β : ℝ}

theorem net_loss (hB : 8 ≤ B) (hc : B^40 ≤ C) :
    3888*(2*B)^6*B^8 ≤ C := by
  have hb : 1 ≤ B := by linarith
  calc
    _ = (3888*2^6)*B^14 := by ring
    _ ≤ B^6*B^14 := mul_le_mul_of_nonneg_right
      ((by norm_num : (3888:ℝ)*2^6 ≤ 8^6).trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ hb (by decide : 6+14 ≤ 40)).trans hc

theorem frame_cover {G z : ℝ} {m : ℕ} {Y : Set (CoefficientSpace 5)}
    (hB : 8 ≤ B) (hb : B ≤ P^z) (hC : B^40 ≤ C) (hG : 0 < G)
    (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hL : 1 ≤ L) (ha : L ≤ A) (hz : L ≤ Z) (ha' : A ≤ B) (hz' : Z ≤ B)
    {r : Regime} (hr : Allowed L A Z T H U V W t r)
    (hf : Frames m P K β C G H U V W B (cutAxis r) Y) :
    RFChart.SampleCover m P K z β C G (sliceCost H U V W r) 1 Y := by
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ C := (one_le_pow₀ h1).trans hC
  have hN : 0 ≤ sliceCost H U V W r := by cases r <;> simp only [sliceCost] <;> positivity
  obtain ⟨levels,hl⟩ := hf
  choose S hs hs' using fun i => full_cover r (levels i) hh hu hv hw h1
  refine ⟨hG,hN,zero_le_one,{0},⌊C*sliceCost H U V W r⌋₊,fun _ => S,
    ?_,Nat.floor_le (by positivity),?_,?_⟩
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using h2
  · intro _ i
    apply Nat.le_floor
    refine (hs i).trans ?_
    calc
      _ ≤ 3888*(2*B)^6 * (B^8 * sliceCost H U V W r) := mul_le_mul_of_nonneg_left
        (full_le hB hh hu hv hw hL ha hz ha' hz' hr) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (net_loss hB hC) hN
  intro J hJ
  obtain ⟨h,hwin,halt,h0,hbox⟩ := hl J hJ
  refine ⟨0,Finset.mem_singleton_self _,h,hwin,⟨h0.trans hb,?_⟩,halt⟩
  intro i
  obtain ⟨a,b⟩ := hbox i
  obtain ⟨g,hg,u,hgu,hu'⟩ := hs' i _ a b
  exact ⟨g,hg,u,hgu,hu'.trans ((by linarith : 4 ≤ B).trans hb)⟩

theorem price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {P K C H U V W B L A Z T t : ℝ} {Y : Set (CoefficientSpace 5)} (r : Regime),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C →
    1 ≤ H → 1 ≤ U → 1 ≤ V → 1 ≤ W → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B →
    1 ≤ T → Allowed L A Z T H U V W t r →
    Frames (additional r) P K β C (gain H U V W t r) H U V W B (cutAxis r) Y →
    coefficientMeasure 5 Y ≤ ENNReal.ofReal
      (P^E*C^6 * ((gain H U V W t r)⁻¹ * (sliceCost H U V W r)^additional r)) := by
  obtain ⟨E,hE,he⟩ := RAChart.common_law f n β
  refine ⟨E,hE,?_⟩
  intro P K C H U V W B L A Z T t Y r hP hK hk hB hb hC hh hu hv hw hL ha hz ha' hz' hT hr hf
  have ht : B ≤ P^(n:ℝ) := by rw [Real.rpow_natCast]; exact hb
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ C := (one_le_pow₀ h1).trans hC
  have hG : 0 < gain H U V W t r := by
    cases r <;> simp only [gain] <;> try positivity
    have ht' := pos_of_mul_pos_left (zero_lt_one.trans (lt_of_le_of_lt hT hr.2.2)) (show 0 ≤ W by positivity)
    positivity
  have h := frame_cover hB ht hC hG hh hu hv hw hL ha hz ha' hz' hr hf
  have hm : additional r = 2 ∨ additional r = 3 := by cases r <;> simp [additional]
  simpa only [mul_one] using RFChart.sample_volume (by omega) (he _ hm) hP hK hk h2 h

#print axioms net_loss
#print axioms frame_cover
#print axioms price

end PaperII.RYChart
end
