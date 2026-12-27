import YSpec

/-! Uniform absolute boxes for f(s t). The right shear affects only
the a entry. An initial e or d value is allowed to differ from zero. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

variable {H U V W R : ℝ}

theorem absolute_box {g l : Gp} {t : ℝ}
    (hR : 8 ≤ R) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hl : ‖l‖ ≤ R) (ht : |t| ≤ R) (hg : Inside H U V W (512*R) g) :
    Inside H U V W (R^10) (originalUpperAffineComp (originalUpperAffineComp l g)
      (shearFrame (-t))) := by
  let L := 512*R^2
  have hr : 1 ≤ R := by linarith
  have hc : 4*L ≤ R^10 := by
    have h8 : 2048 ≤ R^8 :=
      (show (2048:ℝ) ≤ 8^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR _)
    unfold L
    convert mul_le_mul_of_nonneg_right h8 (sq_nonneg R) using 1 <;> ring
  have h512 : 512*R ≤ L := by unfold L; nlinarith
  have hR' : R ≤ L := by linarith
  have hU := zero_lt_one.trans_le hu
  have hV := zero_lt_one.trans_le hv
  have hW := zero_lt_one.trans_le hw
  have hH' := zero_lt_one.trans_le hH
  have hB : 1 ≤ H+U*V := hH.trans (le_add_of_nonneg_right (by positivity))
  have hE : 1 ≤ H+V*W := hH.trans (le_add_of_nonneg_right (by positivity))
  have hec : H+V*W ≤ H*(U+W)+U*V*W := by
    linarith only [mul_le_mul_of_nonneg_left hu hH'.le,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ V*W by positivity),mul_pos hH' hW]
  have hC := hE.trans hec
  have lbd (j : Fin 6) : |l j| ≤ R := (norm_le_pi_norm l j).trans hl
  have inc {x M : ℝ} (hm : 1 ≤ M) (hx : |x| ≤ R) : |x| ≤ L*M :=
    hx.trans (hR'.trans (le_mul_of_one_le_right (by unfold L; positivity) hm))
  have add2 {x y M : ℝ} (hm : 1 ≤ M) (hx : |x| ≤ R) (hy : |y| ≤ 512*R*M) :
      |x+y| ≤ 2*L*M := by
    have hmp := zero_lt_one.trans_le hm
    refine (abs_add_le _ _).trans ?_
    linarith only [inc hm hx,hy,mul_le_mul_of_nonneg_right h512 hmp.le]
  have prod {x M N : ℝ} (j : Fin 6) (h : |x| ≤ 512*R*M) (h' : M ≤ N) :
      |l j*x| ≤ L*N := by
    rw [abs_mul]
    exact (mul_le_mul (lbd j) h (abs_nonneg _) (by positivity)).trans
      ((show R*(512*R*M) = L*M by unfold L;ring).le.trans
        (mul_le_mul_of_nonneg_left h' (by unfold L;positivity)))
  have enlarge {M : ℝ} (hm : 1 ≤ M) : 4*L*M ≤ R^10*M :=
    mul_le_mul_of_nonneg_right hc (zero_le_one.trans hm)
  have ade {x y z M : ℝ} (hm : 1 ≤ M) (h : |x+y| ≤ 2*L*M) (h' : |z| ≤ L*M) :
      |x+y+z| ≤ R^10*M :=
    (abs_add_le _ _).trans (by linarith only [h,h',enlarge hm,abs_nonneg z])
  have ade2 {x y M : ℝ} (hm : 1 ≤ M) (h : |x+y| ≤ 2*L*M) :
      |x+y| ≤ R^10*M := by linarith only [h,enlarge hm,abs_nonneg (x+y)]
  have hd : V ≤ H+U*V := by linarith only [hH,mul_le_mul_of_nonneg_right hu hV.le]
  have hf : W ≤ H+V*W := by linarith only [hH,mul_le_mul_of_nonneg_right hv hW.le]
  rw [show originalUpperAffineComp (originalUpperAffineComp l g) (shearFrame (-t)) =
      move (originalUpperAffineComp l g) (-t) by rfl,move_eq]
  refine ⟨ade hu (add2 hu (lbd 0) hg.a) (inc hu (by rw [abs_neg];exact ht)),
    ade hB (add2 hB (lbd 1) hg.b) (prod 0 hg.d hd),?_,
    ade2 hv (add2 hv (lbd 3) hg.d),ade hE (add2 hE (lbd 4) hg.e) (prod 3 hg.f hf),
    ade2 hw (add2 hw (lbd 5) hg.f)⟩
  change |l 2+g 2+l 0*g 4+l 1*g 5| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [add2 hC (lbd 2) hg.c,prod 0 hg.e hec,prod 1 hg.f (hf.trans hec),enlarge hC]

#print axioms absolute_box
end PaperII.YChart
