import RQAFrame

/-! I1591. The primitive equations of the transformed path. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart

def System (g : ℝ → Gp) (a : ℝ) (d e f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
    (originalUpperBodyVelocity (g t) ![a,0,0,d t,e t,f t]) (Set.Icc (0:ℝ) 4) t

variable {g : ℝ → Gp} {a : ℝ} {d e f : ℝ → ℝ}

def primitiveRate (g : ℝ → Gp) (a : ℝ) (d e f : ℝ → ℝ) (t : ℝ) : Gp :=
  ![a,g t 0*d t,g t 0*e t+g t 1*f t,d t,e t+g t 3*f t,f t]

theorem primitive_system (hg : System g a d e f) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    HasDerivWithinAt g (primitiveRate g a d e f t) (Set.Icc (0:ℝ) 4) t := by
  have he : primitiveRate g a d e f t =
      originalUpperBodyVelocity (g t) ![a,0,0,d t,e t,f t] := by
    ext i
    fin_cases i <;> simp [primitiveRate, originalUpperBodyVelocity]
  rw [he]
  exact hg t ht

theorem primitive_bound (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {p q : ℝ → ℝ} (hp : p 0 = 0) (hd : ∀ t, HasDerivAt p (q t) t)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - q t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - p t| ≤ 4*R := by
  let F := fun t => g t j - p t
  let v := fun t => primitiveRate g a d e f t j - q t
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt F (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (primitive_system hg t ht) j).sub
      (hd t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ R :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : F 0 = 0 := by simp [F,h0,hp]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

theorem rate_bound_zero (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  simpa only [sub_zero] using primitive_bound h0 hg j (p:=fun _ => 0) (q:=fun _ => 0)
    rfl (fun t => hasDerivAt_const t (0:ℝ)) hR (by simpa only [sub_zero] using hv)

theorem rate_bound_one (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - 1| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t| ≤ 4*R :=
  primitive_bound h0 hg j (p:=fun t => t) (q:=fun _ => 1) rfl hasDerivAt_id' hR hv

theorem rate_bound_linear (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^2/2| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
  norm_num

theorem rate_bound_quadratic (h0 : g 0 = 0) (hg : System g a d e f) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a d e f t j - t^2/2| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^3/6| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t^2/2) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 3).div_const 6 using 1
  norm_num
  ring

theorem exact_a (h0 : g 0 = 0) (hg : System g a d e f) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = a*t := by
  have h := primitive_bound h0 hg 0 (p:=fun y => a*y) (q:=fun _ => a)
    (by simp) (fun y => by simpa using (hasDerivAt_id' y).const_mul a) (R:=0)
    le_rfl (fun _ _ => by simp [primitiveRate]) t ht
  simpa [sub_eq_zero] using h

#print axioms primitive_system
#print axioms primitive_bound
#print axioms rate_bound_zero
#print axioms rate_bound_one
#print axioms rate_bound_linear
#print axioms rate_bound_quadratic
#print axioms exact_a
end PaperII.RAChart
end

noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart

variable {g : ℝ → Gp} {d e f : ℝ → ℝ} {δ : ℝ}

theorem product_error {x y f X Y : ℝ} (hx : |x-y| ≤ X) (hy : |y| ≤ Y)
    (h : |f-1| ≤ δ) (h1 : δ ≤ 1) :
    |x*f-y| ≤ X*2+Y*δ := by
  have hf : |f| ≤ 2 := by linarith only [h,h1,abs_sub_abs_le_abs_sub f 1,abs_one (α:=ℝ)]
  rw [show x*f-y = (x-y)*f + y*(f-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hf (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hy h (abs_nonneg _) ((abs_nonneg _).trans hy))

theorem cubic_flow (hδ : 0 < δ) (h1 : δ ≤ 1) (hz : g 0 = 0) (hg : System g 1 d e f)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t-1| ≤ δ ∧ |e t| ≤ 2*δ ∧ |f t-1| ≤ δ)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = t ∧ |g t 1-t^2/2| ≤ 16*δ ∧ |g t 2-t^3/6| ≤ 192*δ ∧
    |g t 3-t| ≤ 4*δ ∧ |g t 4-t^2/2| ≤ 56*δ ∧ |g t 5-t| ≤ 4*δ := by
  have ha (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : g u 0 = u := by
    simpa only [one_mul] using exact_a hz hg u hu
  have hu4 (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : |u| ≤ 4 := by
    rw [abs_of_nonneg hu.1]; exact hu.2
  have hd := rate_bound_one hz hg 3 hδ.le (fun u hu => (hb u hu).1)
  have hf := rate_bound_one hz hg 5 hδ.le (fun u hu => (hb u hu).2.2)
  have hB := rate_bound_linear hz hg 1 (R:=4*δ) (by positivity) (by
    intro u hu
    change |g u 0*d u-u| ≤ _
    rw [ha u hu,← mul_sub_one,abs_mul]
    exact mul_le_mul (hu4 u hu) (hb u hu).1 (abs_nonneg _) (by norm_num))
  have hE := rate_bound_linear hz hg 4 (R:=2*δ+(4*δ*2+4*δ)) (by positivity) (by
    intro u hu
    change |e u + g u 3*f u-u| ≤ _
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (add_le_add (hb u hu).2.1
      (product_error (hd u hu) (hu4 u hu) (hb u hu).2.2 h1)))
  have hC := rate_bound_quadratic hz hg 2 (R:=4*(2*δ)+(4*(4*δ)*2+8*δ)) (by positivity) (by
    intro u hu
    change |g u 0*e u + g u 1*f u-u^2/2| ≤ _
    rw [ha u hu,add_sub_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h2 : |u^2/2| ≤ 8 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith only [hu.1,hu.2]
    exact add_le_add (mul_le_mul (hu4 u hu) (hb u hu).2.1 (abs_nonneg _) (by norm_num))
      (product_error (hB u hu) h2 (hb u hu).2.2 h1))
  exact ⟨ha t ht,(hB t ht).trans_eq (by ring),(hC t ht).trans_eq (by ring),
    hd t ht,(hE t ht).trans_eq (by ring),hf t ht⟩

#print axioms product_error
#print axioms cubic_flow
end PaperII.RAChart
end

noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart

variable {g : ℝ → Gp} {d e f : ℝ → ℝ} {δ : ℝ}

theorem parab_flow (hδ : 0 < δ) (hz : g 0 = 0) (hg : System g 2 d e f)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, |d t| ≤ 2*δ ∧ |e t-1| ≤ δ ∧ |f t| ≤ 2)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    g t 0 = 2*t ∧ |g t 1| ≤ 64*δ ∧ |g t 2-t^2| ≤ 544*δ ∧
    |g t 3| ≤ 8*δ ∧ |g t 4-t| ≤ 68*δ ∧ |g t 5| ≤ 8 := by
  have ha := exact_a hz hg
  have hA (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : |g u 0| ≤ 8 := by
    rw [ha u hu,abs_of_nonneg (by exact mul_nonneg (by norm_num) hu.1)]
    linarith only [hu.2]
  have hd := rate_bound_zero hz hg 3 (R:=2*δ) (by positivity) (fun u hu => (hb u hu).1)
  have hf := rate_bound_zero hz hg 5 (R:=2) (by norm_num) (fun u hu => (hb u hu).2.2)
  have hB := rate_bound_zero hz hg 1 (R:=8*(2*δ)) (by positivity) (by
    intro u hu
    change |g u 0*d u| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hA u hu) (hb u hu).1 (abs_nonneg _) (by norm_num))
  have hE := rate_bound_one hz hg 4 (R:=δ + 4*(2*δ)*2) (by positivity) (by
    intro u hu
    change |e u + g u 3*f u - 1| ≤ _
    rw [add_sub_right_comm]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb u hu).2.1
      (mul_le_mul (hd u hu) (hb u hu).2.2 (abs_nonneg _) (by positivity)))
  have hC := primitive_bound hz hg 2 (p:=fun u => u^2) (q:=fun u => 2*u)
    (by norm_num) (fun u => by convert (hasDerivAt_id' u).pow 2 using 1; norm_num)
    (R:=8*δ + (4*(8*(2*δ)))*2) (by positivity) (by
      intro u hu
      change |g u 0*e u + g u 1*f u - 2*u| ≤ _
      rw [← ha u hu,add_sub_right_comm,← mul_sub_one]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hA u hu) (hb u hu).2.1 (abs_nonneg _) (by norm_num))
        (mul_le_mul (hB u hu) (hb u hu).2.2 (abs_nonneg _) (by positivity)))
  exact ⟨ha t ht,(hB t ht).trans_eq (by ring),(hC t ht).trans_eq (by ring),
    (hd t ht).trans_eq (by ring),(hE t ht).trans_eq (by ring),(hf t ht).trans_eq (by norm_num)⟩
#print axioms parab_flow
end PaperII.RAChart
end
