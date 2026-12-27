import YSScale
import YSFreeze

/-! Normalization at the anchor and variation of all core entries.
The mixed branch can have zero A coefficient throughout. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.YChart.Swap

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
end PaperII.YChart.Swap

