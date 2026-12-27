import YFrames

/-! Allow a unit level discrepancy. Translate on the right to the
exact slice before rounding, retaining the induced error in b or c. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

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

end PaperII.YChart

