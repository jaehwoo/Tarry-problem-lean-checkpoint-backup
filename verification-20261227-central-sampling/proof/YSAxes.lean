import YSError
import YSCore

/-! I1658. Signed coordinate choices for Q and R at the anchor. The
quantities scaled here are w β₀ γ₀ and w β₀ m₀ where m₀ is the exact
signed quotient. The bounds compare their sizes to θW and θu_*. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Span)
namespace PaperII.YChart.Swap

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
end PaperII.YChart.Swap

