import TNetCost

/-! The shear-slice layout has R = H. Every ordered layout satisfies
R U = H V, so the corresponding diagonal has axes H V, U, H. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

variable {P t B W H U R V N X Q : ℝ}

def NetFit (P t B W H R V U N Q : ℝ) : Prop :=
  0 < R ∧ 0 < V ∧ 0 < U ∧ R*U ≤ B^40*H*V ∧
    ∃ Dbox, Layout P t (B^20000) W N Q Dbox ∧ ∀ q x, Rect R V U H W q x → Dbox q x

theorem fit_slice (hb : NetBounds P t B W) (hh : 1 ≤ H) (hv : 1 ≤ V) (hu : 1 ≤ U)
    (hc : U ≤ B^40*V) (hh' : U ≤ W*H) :
    NetFit P t B W H H V U (H^2*V^2*U) (H^2*V/U) := by
  refine ⟨by positivity,by positivity,by positivity,?_,Box H V U W,?_,fun _ _ h => h⟩
  · rw [mul_comm (B^40),mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · refine Or.inl ⟨H,V,U,hh,hv,hu,?_,hh',?_,?_,hb.rad,rfl⟩
    · exact hc.trans (mul_le_mul_of_nonneg_right hb.width (by positivity))
    · exact mul_le_mul_of_nonneg_right hb.small (by positivity)
    · exact mul_le_mul_of_nonneg_right hb.slice (by positivity)

theorem fit_ordered (hb : NetBounds P t B W) (hh : 1 ≤ H) (hu : 1 ≤ U)
    (hx : 0 < X) (hR : R*U = X) (hV : H*V = X)
    (hXU : U ≤ (B^29)^2*X) (hUH : H ≤ (B^29)^2*U)
    (hn : X^3*U/H^2 ≤ (B^29)^2*N) :
    NetFit P t B W H R V U N 1 := by
  have hB := hb.scale
  have hw : 0 ≤ W := (by positivity : 0 ≤ B^40).trans hb.width
  have hn' : 0 ≤ N := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ X^3*U/H^2).trans hn) (by positivity)
  have hr' := pos_of_mul_pos_left (hx.trans_eq hR.symm) (by positivity)
  have hv' := pos_of_mul_pos_right (hx.trans_eq hV.symm) (by positivity)
  refine ⟨hr',hv',by positivity,?_,OrderedBox X U H W,?_,?_⟩
  · rw [mul_assoc,hV,hR]
    exact le_mul_of_one_le_left hx.le (one_le_pow₀ hB)
  · refine Or.inr ⟨X,U,H,hh,?_,?_,?_,?_,hb.ordRad,rfl⟩
    · exact hXU.trans (mul_le_mul_of_nonneg_right hb.large hx.le)
    · exact hUH.trans (mul_le_mul_of_nonneg_right hb.large (by positivity))
    · rw [mul_one]
      exact one_le_pow₀ hB
    · refine (mul_le_mul_of_nonneg_left hn ?_).trans ?_
      · unfold orderedCost orderedFactor prodCost
        positivity
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb.ordered hn'
  · rintro q x ⟨a,b,c,d,e,f,hq⟩
    have h₁ : X/U = R := (div_eq_iff (by positivity)).mpr hR.symm
    have h₂ : X/H = V := (div_eq_iff (by positivity)).mpr ((mul_comm H V).symm.trans
      hV).symm
    refine ⟨?_,hq⟩
    intro i
    fin_cases i
    · change |x 0| ≤ W*(X/U)
      rw [h₁]
      exact a
    · change |x 1| ≤ W*(X/H)
      rw [h₂]
      exact b
    · rw [hV] at c
      exact c
    · rw [mul_div_assoc] at d
      exact d
    · exact e
    · exact f

#print axioms fit_slice
#print axioms fit_ordered
end PaperII.FChart
