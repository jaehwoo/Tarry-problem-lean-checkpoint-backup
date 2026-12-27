import RQYSpec

/-! Uniform absolute boxes for f(s t). The right shear affects only
the a entry. An initial e or d value is allowed to differ from zero. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

variable {ε : ℝ}

theorem near_crossing {p v : ℝ → ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
    (h0 : p 0 = 0) (hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt p (v t) (Icc (0:ℝ) 4) t)
    (h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-a| ≤ ε/4096 ∧ p t = a := by
  have dx : ∀ u ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt (fun x => p x-x) (v u-1) (Icc (0:ℝ) 4) u :=
    fun u hu => (hd u hu).sub (hasDerivAt_id' u).hasDerivWithinAt
  have hb : ∀ u ∈ Ico (0:ℝ) 4, ‖v u-1‖ ≤ ε/16384 :=
    fun u hu => by rw [Real.norm_eq_abs]; exact h u ⟨hu.1,hu.2.le⟩
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : |p t-t| ≤ ε/4096 := by
    have he := norm_image_sub_le_of_norm_deriv_le_segment' dx hb t ht
    rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,sub_zero] at he
    linarith only [he,mul_le_mul_of_nonneg_left ht.2 hε.le]
  have ht := (abs_le.mp (hx 4 (by constructor <;> norm_num))).1
  have ha' : a ∈ Icc (p 0) (p 4) := by
    rw [h0]
    exact ⟨ha.1,by linarith only [ha.2,h1,ht]⟩
  obtain ⟨t,hi,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4)
    (f:=p) (fun x h' => (hd x h').continuousWithinAt) ha'
  exact ⟨t,hi,by rw [abs_sub_comm,← he];exact hx t hi,he⟩

theorem node_three (m : Model) (j : Fin m.m) : (j.val:ℝ) ∈ Icc (0:ℝ) 3 := by
  have h : m.m ≤ 4 := by cases m <;> decide
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show j.val ≤ 3 by omega)⟩

#print axioms near_crossing
#print axioms node_three
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart


theorem model_speed (m : Model) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) (j : Fin 6) :
    |originalUpperBodyVelocity (path (field m) t) (field m) j| ≤ 162 := by
  have h := constant_flow (field m)
  have low (i : Fin 6) (hi : i = 0 ∨ i = 3) : |path (field m) t i| ≤ 8 := by
    refine (h.bound i (R:=2) (by norm_num) ?_ t ht).trans_eq (by norm_num)
    intro u _
    rcases hi with rfl|rfl
    · exact field_le m 0
    · exact field_le m 3
  have a := low 0 (Or.inl rfl)
  have d := low 3 (Or.inr rfl)
  have b : |path (field m) t 1| ≤ 72 := by
    refine (h.bound 1 (R:=18) (by norm_num) ?_ t ht).trans_eq (by norm_num)
    intro u hu
    have a' := h.bound 0 (R:=2) (by norm_num) (fun _ _ => field_le m 0) u hu
    change |field m 1+path (field m) u 0*field m 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 1) (mul_le_mul a' (field_le m 3)
      (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
  have v (i : Fin 6) : |field m i| ≤ 162 := (field_le m i).trans (by norm_num)
  fin_cases j
  · exact v 0
  · change |field m 1+path (field m) t 0*field m 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 1) (mul_le_mul a (field_le m 3)
      (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · change |field m 2+path (field m) t 0*field m 4+path (field m) t 1*field m 5| ≤ _
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (add_le_add (field_le m 2) (mul_le_mul a (field_le m 4)
      (abs_nonneg _) (by norm_num))) (mul_le_mul b (field_le m 5)
        (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
  · exact v 3
  · change |field m 4+path (field m) t 3*field m 5| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 4) (mul_le_mul d (field_le m 5)
      (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · exact v 5

theorem model_deviation (m : Model) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 4)
    (hu : u ∈ Icc (0:ℝ) 4) (j : Fin 6) :
    |path (field m) t j-path (field m) u j| ≤ 162*|t-u| := by
  have hd : ∀ x ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt (fun y => path (field m) y j)
        (originalUpperBodyVelocity (path (field m) x) (field m) j) (Icc (0:ℝ) 4) x :=
    fun x hx => hasDerivWithinAt_pi.mp ((constant_flow (field m)).2 x hx) j
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C:=162)
    (fun x hx => by rw [Real.norm_eq_abs]; exact model_speed m x hx j)
    (convex_Icc _ _) hu ht
  simpa only [Real.norm_eq_abs] using h

#print axioms model_speed
#print axioms model_deviation
end PaperII.RYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

variable {w ε δ d f a : ℝ} {g r : ℝ → Gp} {p : Gp}

theorem mixed_speed {D X y : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hfc : |a| ≤ 1/2) (hf : |f| ≤ 1/4)
    (hy : Rel δ y f) (h1 : δ ≤ 1)
    (hD : |D| ≤ 8*X) (hs : X*|f| ≤ ε/2^24) (he : δ ≤ ε/2^24) :
    |(1+D*y+a*y)/(1+a*f)-1| ≤ ε/16384 := by
  have hLo : 1/2 ≤ 1+a*f := by
    have u := (neg_le_abs (a*f)).trans (by
      rw [abs_mul]
      exact mul_le_mul hfc hf (abs_nonneg _) (by norm_num) : |a*f| ≤ 1/2*(1/4))
    linarith
  have hL : 0 < 1+a*f := by linarith
  have hA : |a*(y-f)| ≤ ε/2^24 := by
    rw [abs_mul]
    have h := mul_le_mul hfc (show |y-f| ≤ δ*|f| from hy) (abs_nonneg _) (by norm_num)
    linarith only [h,hδ,he,mul_le_mul_of_nonneg_left hf hδ]
  have hX : 0 ≤ 8*X := (abs_nonneg _).trans hD
  have hB : |D*y| ≤ 16*(ε/2^24) := by
    rw [abs_mul]
    exact (mul_le_mul hD (hy.bound h1) (abs_nonneg _) hX).trans (by linarith only [hs])
  rw [show (1+D*y+a*y)/(1+a*f)-1 = (D*y+a*(y-f))/(1+a*f) by field_simp;ring,
    abs_div,abs_of_pos hL,div_le_iff₀ hL]
  refine (abs_add_le _ _).trans ?_
  linarith only [hA,hB,hε,mul_le_mul_of_nonneg_left hLo hε.le]

theorem e_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (ha : |a| ≤ 1/2) (hf : |p 5| ≤ 1/4)
    (hs : |w| * |p 3| * |p 5| ≤ ε/2^24) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧
      g t 4 + a*g t 5 = w*(1+a*p 5)*c := by
  have hL : 0 < 1+a*p 5 := by
    have h := neg_le_abs (a*p 5)
    rw [abs_mul] at h
    linarith only [h,mul_le_mul ha hf (abs_nonneg _) (by norm_num)]
  let ψ := fun t => (g t 4+a*g t 5)/(w*(1+a*p 5))
  let v := fun t => (1+g t 3*r t 5+a*r t 5)/(1+a*p 5)
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.mp (hg.2 t ht)
    convert ((h 4).add ((h 5).const_mul a)).div_const (w*(1+a*p 5)) using 1
    change (1+g t 3*r t 5+a*r t 5)/(1+a*p 5) =
      (w+g t 3*(w*r t 5)+a*(w*r t 5))/(w*(1+a*p 5))
    field_simp
    ring
  have hδ1 : δ ≤ 1 := by linarith only [he,h1]
  have hD := hg.bound 3 (R:=|w| *(2*|p 3|)) (by positivity)
    (fun t ht => by
      change |w*r t 3| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hr t ht 3).bound hδ1) (abs_nonneg _))
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    exact mixed_speed hε hδ ha hf (hr t ht 5) hδ1 ((hD t ht).trans_eq (by ring)) hs he
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hL.ne')).mp he').trans (mul_comm _ _)⟩

#print axioms mixed_speed
#print axioms e_step
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

open PaperII.RChart (signedNodes asTuple)
open PaperII.VChart (diagonalState_inverse_reverse)

def TimeGrid (ε : ℝ) (T : ℕ → ℝ) :=
  T 0 = 0 ∧ ∀ j, j ≤ 3 → T j ∈ Icc (0:ℝ) 4 ∧ |T j - j| ≤ ε/4096

theorem shifted_window {g r : ℝ → Gp} {ε E : ℝ} {T : ℕ → ℝ} (m : Model)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hE : 0 < E)
    (hg : Flow g r) (hr : RateWindow m ε E r) (hT : TimeGrid ε T) :
    PaperII.RAChart.TyWindow m ε E (fun i => g (T i.val)) := by
  have hf := hg.diagonal _ (trim_ne m (div_pos hε hE))
  have hs := hf.compare (constant_flow (field m)) (δ:=ε/2048) (by positivity)
    (by linarith only [h1]) hr (fun _ _ => field_le m)
  apply untrim m hε hE
  intro i j
  have hm : m.m ≤ 4 := by cases m <;> decide
  obtain ⟨ht,hδ⟩ := hT.2 i.val (by omega)
  have h := hs _ ht j
  have hu := model_deviation m ht (node m i) j
  rw [samples] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add h hu).trans
    (by linarith only [hδ,hε]))

theorem normalized_nodes (m : Model) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (g : ℝ → Gp) (T : ℕ → ℝ) (l : Gp) :
    signedNodes m x y z (fun i => diagonalState (inverseAxes x y z) (g (T i.val))) l =
      fun i => originalUpperAffineComp l (g (T i.val)) := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  funext i
  exact congrArg (originalUpperAffineComp l) (diagonalState_inverse_reverse _ hs (g (T i.val)))

#print axioms shifted_window
#print axioms normalized_nodes
end PaperII.RYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

variable {w ε δ a q : ℝ} {g r : ℝ → Gp} {p : Gp} {i : Fin 6}

theorem d_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j)) (hp : p 3 ≠ 0)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧ g t 3 = w*p 3*c := by
  let ψ := fun t => g t 3/(w*p 3)
  let v := fun t => r t 3/p 3
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    convert (hasDerivWithinAt_pi.mp (hg.2 t ht) 3).div_const (w*p 3) using 1
    change r t 3/p 3 = w*r t 3/(w*p 3)
    field_simp
    ring
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    unfold v
    rw [div_sub_one hp,abs_div,div_le_iff₀ (abs_pos.mpr hp)]
    exact (show |r t 3-p 3| ≤ δ*|p 3| from hr t ht 3).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hε,he]) (abs_nonneg _))
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hp)).mp he').trans (mul_comm _ _)⟩

def offset (g : ℝ → Gp) (a t : ℝ) (i : Fin 6) :=
  if i = 4 then g t 4 + a*g t 5 else g t 3

theorem choose_times (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (ha : |a| ≤ 1/2)
    (hc : (i = 4 ∧ q = w*(1+a*p 5) ∧ |p 5| ≤ 1/4 ∧ |w| * |p 3| * |p 5| ≤ ε/2^24) ∨
          (i = 3 ∧ q = w*p 3 ∧ p 3 ≠ 0)) :
    ∃ T : ℕ → ℝ, TimeGrid ε T ∧ ∀ j : ℕ, j ≤ 3 → offset g a (T j) i = q*j := by
  have pick (j : ℕ) : ∃ t : ℝ, (j = 0 → t = 0) ∧ (j ≤ 3 → t ∈ Icc (0:ℝ) 4 ∧
      |t-j| ≤ ε/4096 ∧ offset g a t i = q*j) := by
    by_cases hz : j = 0
    · subst j
      refine ⟨0,fun _ => rfl,fun _ => ?_⟩
      simp [offset,hg.1]
      positivity
    by_cases hj : j ≤ 3
    · have h : (j:ℝ) ∈ Icc (0:ℝ) 3 := ⟨Nat.cast_nonneg _,by exact_mod_cast hj⟩
      rcases hc with ⟨rfl,rfl,hf,hs⟩|⟨rfl,rfl,hp⟩
      · obtain ⟨t,ht,hn,hq⟩ := e_step hw hε h1 hδ he hg hr ha hf hs h
        exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn,by simpa [offset] using hq⟩⟩
      · obtain ⟨t,ht,hn,hq⟩ := d_step hw hε h1 he hg hr hp h
        exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn,by simpa [offset] using hq⟩⟩
    · exact ⟨0,fun _ => rfl,fun h => (hj h).elim⟩
  choose T h0 h using pick
  exact ⟨T,⟨h0 0 rfl,fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩⟩,fun j hj => (h j hj).2.2⟩

#print axioms d_step
#print axioms choose_times
end PaperII.RYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart


def picked (m : Model) (f : ℝ → Gp) (s : ℝ) (T : ℕ → ℝ) : Tuple (m.m-1) :=
  Fin.cases 0 (fun j => f (s*T (j.val+1)))

theorem picked_window (m : Model) {K H s σ ε : ℝ} {f : ℝ → Gp} {J : CoefficientSpace 5}
    {T : ℕ → ℝ} (hf : YTrace K H J σ f) (hs : 0 < s) (h4 : s*4 ≤ H/2) (hT : TimeGrid ε T) :
    PaperI.OriginalNets.Window K J (picked m f s T) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change ∀ α, |originalUpperCoefficientPullback J 0 α| ≤ 2*K
    rw [PaperII.VChart.at_zero]
    exact hf.fixed
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  have h := (hT.2 (j.val+1) (by omega)).1
  exact hf.window _ ⟨mul_nonneg hs.le h.1,(mul_le_mul_of_nonneg_left h.2 hs.le).trans h4⟩

theorem picked_moves (m : Model) {s R B ε : ℝ} {f g : ℝ → Gp} {l : Gp} {T : ℕ → ℝ}
    (hT : TimeGrid ε T) (h0 : g 0 = 0) (hR : R ≤ B) (hl : ‖l‖ ≤ R)
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∃ u : Gp, ‖u‖ ≤ R ∧
      f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u) :
    ∀ i, RightMove B (picked m f s T i) (originalUpperAffineComp l (g (T i.val))) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · refine Or.inr ⟨l,?_,hl.trans hR⟩
    change originalUpperAffineComp l (g (T 0)) = originalUpperAffineComp 0 l
    rw [hT.1,h0]
    funext j
    fin_cases j <;> simp [originalUpperAffineComp]
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  obtain ⟨u,hu,he⟩ := hr _ (hT.2 (j.val+1) (by omega)).1
  exact Or.inl ⟨u,he,hu.trans hR⟩

#print axioms picked_window
#print axioms picked_moves
end PaperII.RYChart
end

/-! Offsets in absolute output coordinates. The initial d value
contributes a drift to e and is included in the normalization. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

theorem origin_offset {z l x : Gp} {g : ℝ → Gp} {t τ u : ℝ} {i : Fin 6}
    (hl : l = move z τ)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l (g t)) (shearFrame (-u)))
    (hi : i = 4 ∨ i = 3) :
    x i = z i + offset g (z 3) t i := by
  rw [hx,hl,move_eq]
  rcases hi with rfl|rfl <;> simp [offset,originalUpperAffineComp,shearFrame]
  ring

theorem Portion.anchored {p : Gp} {f : ℝ → Gp} {s w B ε H U V W : ℝ}
    (hp : Portion p f s w B ε)
    (hB : 8 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hε : ε ≤ 1) (hω : |w| ≤ H)
    (h₀ : H*|p 0| ≤ U) (h₁ : |p 1| ≤ B) (h₃ : H*|p 3| ≤ V) (h₅ : H*|p 5| ≤ W) :
    ∃ (g r : ℝ → Gp) (l : Gp), ‖l‖ ≤ B ∧
      Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)) ∧
      ∀ t ∈ Icc (0:ℝ) 4,
        (∀ i, Rel ε (r t i) (p i)) ∧
        Inside H U V W (B^10) (f (s*t)) ∧
        (∀ i, i = 4 ∨ i = 3 → f (s*t) i = f 0 i + offset g (f 0 3) t i) ∧
        ∃ u : Gp, ‖u‖ ≤ B ∧ f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u := by
  obtain ⟨g,r,τ,l,hz,hl,hl',hg⟩ := hp
  have hsys : System g (fun t => w*r t 0) (fun t => w*r t 1)
      (fun t => w*r t 3) (fun t => w*r t 5) w := by
    intro t ht
    obtain ⟨hd,h2,h4,_⟩ := hg t ht
    have he : ![w*r t 0,w*r t 1,0,w*r t 3,w,w*r t 5] = w • r t := by
      ext i
      fin_cases i <;> simp [h2,h4]
    rw [he]
    exact hd
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) (i : Fin 6) :
      |w*r t i| ≤ 2*(H*|p i|) := by
    have hr := ((hg t ht).2.2.2.1 i).bound hε
    rw [abs_mul,mul_left_comm (2:ℝ)]
    exact mul_le_mul hω hr (abs_nonneg _) (by positivity)
  have hbox := physical_box hz hsys (by linarith : 1 ≤ B) hH hu hv hw hω (by
    intro t ht
    have h := hbound t ht
    refine ⟨(h 0).trans (by linarith only [h₀]),(h 1).trans ?_,
      (h 3).trans (by linarith only [h₃]),(h 5).trans (by linarith only [h₅])⟩
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H by positivity)])
  refine ⟨g,r,l,hl,⟨hz,hsys⟩,?_⟩
  intro t ht
  obtain ⟨_,_,_,hr,hτ,hs,hf⟩ := hg t ht
  exact ⟨hr,hf.symm ▸ absolute_box hB hH hu hv hw hl hτ (hbox t ht),
    fun _ hi => origin_offset hl' hf hi,shearFrame (-τ t),hs,hf⟩

#print axioms origin_offset
#print axioms Portion.anchored
end PaperII.RYChart
end
