import AYPrimitive

/-! I1611–1614. Both the based triangular path and the corresponding
relative path in the original frame obey the same six widths. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.YChart

structure Inside (H U V W L : ℝ) (x : Gp) : Prop where
  a : |x 0| ≤ L*U
  b : |x 1| ≤ L*(H+U*V)
  c : |x 2| ≤ L*(H*(U+W)+U*V*W)
  d : |x 3| ≤ L*V
  e : |x 4| ≤ L*(H+V*W)
  f : |x 5| ≤ L*W

variable {H U V W B : ℝ}

theorem physical_box {g : ℝ → Gp} {a b d f : ℝ → ℝ} {y : ℝ}
    (hz : g 0 = 0) (hg : System g a b d f y) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (hy : |y| ≤ H)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |a t| ≤ 2*U ∧ |b t| ≤ 2*B*H ∧ |d t| ≤ 2*V ∧ |f t| ≤ 2*W)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    Inside H U V W (512*B) (g t) := by
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have h := zero_lt_one.trans_le hH
  have hA := rate_bound_zero hz hg 0 (R:=2*U) (by positivity) (fun s hs => (hb s hs).1)
  have hD := rate_bound_zero hz hg 3 (R:=2*V) (by positivity) (fun s hs => (hb s hs).2.2.1)
  have hF := rate_bound_zero hz hg 5 (R:=2*W) (by positivity) (fun s hs => (hb s hs).2.2.2)
  have hX := rate_bound_zero hz hg 1 (R:=2*B*H+4*(2*U)*(2*V)) (by positivity) (by
    intro s hs
    change |b s+g s 0*d s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb s hs).2.1 (mul_le_mul (hA s hs)
      (hb s hs).2.2.1 (abs_nonneg _) (by positivity)))
  have hY := rate_bound_zero hz hg 4 (R:=H+4*(2*V)*(2*W)) (by positivity) (by
    intro s hs
    change |y+g s 3*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hy (mul_le_mul (hD s hs)
      (hb s hs).2.2.2 (abs_nonneg _) (by positivity)))
  have hZ := rate_bound_zero hz hg 2
    (R:=4*(2*U)*H+4*(2*B*H+4*(2*U)*(2*V))*(2*W)) (by positivity) (by
    intro s hs
    change |g s 0*y+g s 1*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hA s hs) hy (abs_nonneg _) (by positivity))
      (mul_le_mul (hX s hs) (hb s hs).2.2.2 (abs_nonneg _) (by positivity)))
  have small {Z : ℝ} (hZ : 0 < Z) : 4*(2*Z) ≤ 512*B*Z := by
    linarith only [mul_le_mul_of_nonneg_right hB hZ.le,hZ]
  refine ⟨(hA t ht).trans (small u),(hX t ht).trans ?_,(hZ t ht).trans ?_,
    (hD t ht).trans (small v),(hY t ht).trans ?_,(hF t ht).trans (small w)⟩
  · linarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg u.le v.le),
      mul_pos u v,show 0 < B*H by positivity]
  · linarith only [mul_le_mul_of_nonneg_right hB (show 0 ≤ H*U by positivity),
      mul_le_mul_of_nonneg_right hB (show 0 ≤ U*V*W by positivity),
      show 0 < B*H*W by positivity,mul_pos h u]
  · linarith only [mul_le_mul_of_nonneg_right hB h.le,
      mul_le_mul_of_nonneg_right hB (mul_nonneg v.le w.le),h,mul_pos v w]

theorem original_box {g z l x : Gp} {τ₀ τ : ℝ}
    (hB : 1 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hg : Inside H U V W B g) (h₀ : |τ₀| ≤ B) (hτ : |τ| ≤ B)
    (hl : l = move z τ₀)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l g) (shearFrame (-τ))) :
    Inside H U V W (4*B^2) (originalUpperRelativeFrame z x) := by
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have h := zero_lt_one.trans_le hH
  have hB' : B ≤ B^2 := by nlinarith
  have hB'' : B ≤ 4*B^2 := by linarith
  have extra {c d R S : ℝ} (hs : 0 ≤ S) (hsr : S ≤ R) (hc : |c| ≤ B*R) (hd : |d| ≤ B*S) :
      |c+τ₀*d| ≤ 4*B^2*R := by
    have hR := hs.trans hsr
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hp := mul_le_mul h₀ hd (abs_nonneg d) (by positivity)
    linarith only [hp,hc,mul_le_mul_of_nonneg_left hsr (sq_nonneg B),
      mul_le_mul_of_nonneg_right hB' hR,mul_nonneg (sq_nonneg B) hR]
  rw [original_eq hl hx]
  refine ⟨?_,extra v.le ?_ hg.b hg.d,extra (by positivity) ?_ hg.c hg.e,
    hg.d.trans (mul_le_mul_of_nonneg_right hB'' v.le),
    hg.e.trans (mul_le_mul_of_nonneg_right hB'' (by positivity)),
    hg.f.trans (mul_le_mul_of_nonneg_right hB'' w.le)⟩
  · exact (abs_sub (g 0+τ₀) τ).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hg.a h₀)) hτ).trans (by
        linarith only [mul_le_mul_of_nonneg_right hB' u.le,
          mul_le_mul_of_nonneg_left hu (show 0 ≤ B by positivity),hB]))
  · linarith only [mul_le_mul_of_nonneg_right hu v.le,h]
  · linarith only [mul_le_mul_of_nonneg_right hu h.le,
      mul_le_mul_of_nonneg_right hu (mul_nonneg v.le w.le),mul_pos h w]

#print axioms physical_box
#print axioms original_box
end PaperII.YChart
