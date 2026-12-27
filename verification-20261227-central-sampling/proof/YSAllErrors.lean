import YSAxes

/-! I1653–1665. One uniform perturbation bound on all six components,
with the choice of branch made only from the exact displacement. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.YChart.Swap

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
end PaperII.YChart.Swap

