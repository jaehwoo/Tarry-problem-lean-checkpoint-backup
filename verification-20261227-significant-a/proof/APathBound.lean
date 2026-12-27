import AFrozenPath

/-! Coordinate estimates in a single triangular upper-affine frame.
A perturbation of all six body rates by δ produces at most 1380 δ
of error on [0,4] when the reference rates are bounded by 2. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart.Triangular

variable {g r p q : ℝ → Gp} {R δ : ℝ}

theorem Flow.step (hg : Flow g r) (hp : Flow p q) (j : Fin 6) (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |originalUpperBodyVelocity (g t) (r t) j - originalUpperBodyVelocity (p t) (q t) j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - p t j| ≤ 4*R := by
  let F := fun t => g t j - p t j
  let v := fun t => originalUpperBodyVelocity (g t) (r t) j -
    originalUpperBodyVelocity (p t) (q t) j
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt F (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (hg.2 t ht) j).sub
      (hasDerivWithinAt_pi.mp (hp.2 t ht) j)
  have hb : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ R :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : F 0 = 0 := by simp [F,hg.1,hp.1]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

theorem Flow.bound (hg : Flow g r) (j : Fin 6) (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |originalUpperBodyVelocity (g t) (r t) j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  have hz : Flow (fun _ => 0) (fun _ => 0) := by
    refine ⟨rfl,?_⟩
    intro t _
    have he : originalUpperBodyVelocity 0 0 = 0 := by
      ext i
      fin_cases i <;> simp [originalUpperBodyVelocity]
    rw [he]
    exact (hasDerivAt_const t (0:Gp)).hasDerivWithinAt
  have he : originalUpperBodyVelocity 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [originalUpperBodyVelocity]
  simpa only [Pi.zero_apply,sub_zero] using
    hg.step hz j hR (fun t ht => by rw [he,Pi.zero_apply,sub_zero]; exact hv t ht)

theorem add_err {a b u v A B : ℝ} (h : |a-b| ≤ A) (j : |u-v| ≤ B) :
    |(a+u)-(b+v)| ≤ A+B := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h j)

theorem mul_err {a b u v A B : ℝ} (h : |a-b| ≤ A) (k : |b| ≤ B)
    (j : |u-v| ≤ δ) (l : |v| ≤ 2) (h1 : δ ≤ 1) : |a*u-b*v| ≤ A*3+B*δ := by
  have hu : |u| ≤ 3 := by linarith only [j,l,h1,abs_sub_abs_le_abs_sub u v]
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h hu (abs_nonneg _) ((abs_nonneg _).trans h))
    (mul_le_mul k j (abs_nonneg _) ((abs_nonneg _).trans k))

theorem Flow.compare (hg : Flow g r) (hp : Flow p q) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |r t i-q t i| ≤ δ)
    (k : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |q t i| ≤ 2) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |g t i-p t i| ≤ 1380*δ := by
  have ha := hg.step hp 0 hδ.le (fun t ht => h t ht 0)
  have hd := hg.step hp 3 hδ.le (fun t ht => h t ht 3)
  have hf := hg.step hp 5 hδ.le (fun t ht => h t ht 5)
  have hA := hp.bound 0 (R:=2) (by norm_num) (fun t ht => k t ht 0)
  have hD := hp.bound 3 (R:=2) (by norm_num) (fun t ht => k t ht 3)
  have hB := hp.bound 1 (R:=18) (by norm_num) (by
    intro t ht
    change |q t 1 + p t 0*q t 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (k t ht 1) (mul_le_mul (hA t ht) (k t ht 3)
      (abs_nonneg _) (by norm_num))).trans_eq (by norm_num))
  have hb := hg.step hp 1 (R:=21*δ) (by positivity) (fun t ht =>
    (add_err (h t ht 1) (mul_err (ha t ht) (hA t ht) (h t ht 3) (k t ht 3) h1)).trans_eq
      (by ring))
  have he := hg.step hp 4 (R:=21*δ) (by positivity) (fun t ht =>
    (add_err (h t ht 4) (mul_err (hd t ht) (hD t ht) (h t ht 5) (k t ht 5) h1)).trans_eq
      (by ring))
  have hc := hg.step hp 2 (R:=345*δ) (by positivity) (fun t ht =>
    (add_err (add_err (h t ht 2) (mul_err (ha t ht) (hA t ht) (h t ht 4) (k t ht 4) h1))
      (mul_err (hb t ht) (hB t ht) (h t ht 5) (k t ht 5) h1)).trans_eq (by ring))
  intro t ht i
  fin_cases i
  · exact (ha t ht).trans (by linarith only [hδ])
  · exact (hb t ht).trans (by linarith only [hδ])
  · exact (hc t ht).trans_eq (by ring)
  · exact (hd t ht).trans (by linarith only [hδ])
  · exact (he t ht).trans (by linarith only [hδ])
  · exact (hf t ht).trans (by linarith only [hδ])

#print axioms Flow.step
#print axioms Flow.bound
#print axioms add_err
#print axioms mul_err
#print axioms Flow.compare
end PaperII.AChart.Triangular
