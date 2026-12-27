import AMesh
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

variable {A D F M C H U W B L R q : ℝ} {x y E : Gp}
def Tube (A D F M C : ℝ) (x : Gp) : Prop :=
  |x 0| ≤ C*A ∧ |x 1| ≤ C*(A*D) ∧ |x 2| ≤ C*(A*M) ∧
    |x 3| ≤ C*D ∧ |x 4| ≤ C*M ∧ |x 5| ≤ C*F

theorem tube_bounded (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F) (hm : 1 ≤ M)
    (hx : ‖x‖ ≤ C) : Tube A D F M C x := by
  have h (i : Fin 6) {t : ℝ} (ht : 1 ≤ t) : |x i| ≤ C*t :=
    ((norm_le_pi_norm x i).trans hx).trans
      (le_mul_of_one_le_right ((norm_nonneg x).trans hx) ht)
  have had := one_le_mul_of_one_le_of_one_le ha hd
  exact ⟨h 0 ha, h 1 had, h 2 (one_le_mul_of_one_le_of_one_le ha hm),
    h 3 hd, h 4 hm, h 5 hf⟩

theorem tube_mul (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F)
    (hm : D*F ≤ M) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hx : Tube A D F M L x) (hy : Tube A D F M R y) :
    Tube A D F M (prodCost L R) (originalUpperAffineComp x y) := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',b',c',d',e',f'⟩ := hy
  have sum {s t w : ℝ} (hw : 0 ≤ w) (hs : |s| ≤ L*w) (ht : |t| ≤ R*w) :
      |s+t| ≤ prodCost L R*w := by
    refine (abs_add_le _ _).trans ((add_le_add hs ht).trans ?_)
    unfold prodCost
    rw [add_mul,add_mul]
    exact le_add_of_nonneg_right (by positivity)
  have pair {s t u v : ℝ} (hu : 0 ≤ u) (hs : |s| ≤ L*u) (ht : |t| ≤ R*v) :
      |s*t| ≤ L*R*(u*v) := by
    rw [abs_mul]
    exact (mul_le_mul hs ht (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have triple {s t u w : ℝ} (hw : 0 ≤ w) (hs : |s| ≤ L*w) (ht : |t| ≤ R*w)
      (hu : |u| ≤ L*R*w) : |s+t+u| ≤ prodCost L R*w := by
    have h := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hs ht)) hu)
    unfold prodCost
    linarith only [h,show 0 ≤ L*R*w by positivity]
  have hm' := (one_le_mul_of_one_le_of_one_le hd hf).trans hm
  have hw : A*D*F ≤ A*M := by rw [mul_assoc]; gcongr
  refine ⟨sum (by positivity) a a',triple (by positivity) b b' (pair (by positivity) a d'),
    ?_,sum (by positivity) d d',triple (by positivity) e e' ((pair (by positivity) d f').trans
      (mul_le_mul_of_nonneg_left hm (by positivity))),
    sum (by positivity) f f'⟩
  have h := (abs_add_le _ _).trans (add_le_add c c')
  have h' := (abs_add_le _ _).trans (add_le_add h (pair (by positivity) a e'))
  refine ((abs_add_le _ _).trans (add_le_add h' ((pair (by positivity) b f').trans
    (mul_le_mul_of_nonneg_left hw (by positivity))))).trans_eq ?_
  unfold prodCost
  ring

#print axioms tube_bounded
#print axioms tube_mul
end PaperII.AChart
