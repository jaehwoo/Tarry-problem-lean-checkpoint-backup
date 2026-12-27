import YTolerance
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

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

end PaperII.YChart

