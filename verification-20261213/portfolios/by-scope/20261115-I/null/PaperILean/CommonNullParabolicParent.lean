import PaperILean.CommonNullPaths

/-! Midpoint centering and transverse derivative control for the actual
parent value. Both estimates use the physical coframe, even when the
absolute RQ shear and parent value are large. -/

namespace PaperI.CommonNullAssignment

open Set
open PaperI.BoundedCharacteristic PaperI.ParabolicCollar

noncomputable section

private theorem coframe_derivative_decomposition (f : Plane → ℝ) (d : Plane → ℝ)
    (p u : Plane) :
    fderiv ℝ f p u = (u.1-d p*u.2)*fderiv ℝ f p (1,0) + u.2*fderiv ℝ f p (d p,1) := by
  have h : (u.1-d p*u.2) • ((1,0) : Plane) + u.2 • ((d p,1) : Plane) = u := by
    apply Prod.ext
    · simp [smul_eq_mul]
      ring
    · simp [smul_eq_mul]
  conv_lhs => rw [← h]
  simp only [map_add,map_smul,smul_eq_mul]

private theorem coframe_derivative_bound {f : Plane → ℝ} {d : Plane → ℝ}
    {p u : Plane} {U : ℝ} (hy : |fderiv ℝ f p (1,0)|≤U)
    (hz : |fderiv ℝ f p (d p,1)|≤U) :
    |fderiv ℝ f p u| ≤ U*(|u.1-d p*u.2|+|u.2|) := by
  rw [coframe_derivative_decomposition f d]
  calc
    _ ≤ |(u.1-d p*u.2)*fderiv ℝ f p (1,0)| + |u.2*fderiv ℝ f p (d p,1)| := abs_add_le _ _
    _ ≤ |u.1-d p*u.2| * U + |u.2| * U := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
    _ = _ := by ring

private theorem parent_oscillation_along_interval {f : Plane → ℝ} {d : Plane → ℝ}
    {γ γ' : ℝ → Plane} {E : Set Plane} {a b u v U : ℝ}
    (hu : u∈Ioo a b) (hv : v∈Ioo a b) (hγ : MapsTo γ (Ioo a b) E)
    (hder : ∀ s∈Ioo a b,HasDerivAt γ (γ' s) s)
    (hC : ∀ s∈Ioo a b,|(γ' s).1-d (γ s)*(γ' s).2|+|(γ' s).2|≤2)
    (hU : 0≤U) (hf : ∀ p∈E,DifferentiableAt ℝ f p ∧
      |fderiv ℝ f p (1,0)|≤U ∧ |fderiv ℝ f p (d p,1)|≤U) :
    |f (γ v)-f (γ u)|≤2*U*|v-u| := by
  have hd (s : ℝ) (hs : s∈Ioo a b) :
      HasDerivAt (f ∘ γ) (fderiv ℝ f (γ s) (γ' s)) s :=
    (hf _ (hγ hs)).1.hasFDerivAt.comp_hasDerivAt s (hder _ hs)
  have hb (s : ℝ) (hs : s∈Ioo a b) : ‖deriv (f ∘ γ) s‖≤2*U := by
    rw [(hd s hs).deriv,Real.norm_eq_abs,mul_comm 2 U]
    exact (coframe_derivative_bound (d:=d) (hf _ (hγ hs)).2.1 (hf _ (hγ hs)).2.2).trans
      (mul_le_mul_of_nonneg_left (hC _ hs) hU)
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hd s hs).differentiableAt) hb (convex_Ioo a b) hu hv |>.trans_eq
      (by simp only [Real.norm_eq_abs])

theorem parabolic_transverse_hasDerivAt {γ : ℝ → Plane} {d v : Plane → ℝ} (s t : ℝ) :
    HasDerivAt (fun r => collarPoint γ d v ![s,r]) (d (γ s)+v (γ s)*t,1) t := by
  have h1 := ((hasDerivAt_id t).const_mul (d (γ s))).const_add (γ s).1
  have h2 := (((hasDerivAt_id t).pow 2).const_mul (v (γ s))).div_const 2
  have h := (h1.add h2).prodMk ((hasDerivAt_id t).const_add (γ s).2)
  convert h using 1
  exact Prod.ext (by norm_num [id]; ring) rfl

/-- The transverse derivative of the actual scalar, in the very same
coordinates as the parabolic determinant and seed derivatives. -/
theorem parabolic_parent_transverse_bound {f : Plane → ℝ} {d v : Plane → ℝ}
    {γ : ℝ → Plane} {s t U offset : ℝ}
    (hf : DifferentiableAt ℝ f (collarPoint γ d v ![s,t]))
    (hy : |fderiv ℝ f (collarPoint γ d v ![s,t]) (1,0)|≤U)
    (hz : |fderiv ℝ f (collarPoint γ d v ![s,t]) (d (collarPoint γ d v ![s,t]),1)|≤U)
    (hδ : |d (γ s)+v (γ s)*t-d (collarPoint γ d v ![s,t])|≤1) :
    |deriv (fun r => f (collarPoint γ d v ![s,r])-offset) t|≤2*U := by
  have hd : HasDerivAt (fun r => f (collarPoint γ d v ![s,r])-offset)
      (fderiv ℝ f (collarPoint γ d v ![s,t]) (d (γ s)+v (γ s)*t,1)) t :=
    (hf.hasFDerivAt.comp_hasDerivAt t (parabolic_transverse_hasDerivAt s t)).sub_const offset
  rw [hd.deriv,mul_comm 2 U]
  apply (coframe_derivative_bound (d:=d) hy hz).trans
  apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans hy)
  simp only [abs_one,mul_one]
  linarith

/-- A single deterministic midpoint supplies the additive constant. The
scalar bound is on the actual collar/cap and grows only with its long scale. -/
theorem parabolic_parent_amplitude {f : Plane → ℝ} {d v : Plane → ℝ}
    {γ : ℝ → Plane} {E : Set Plane} {a b w L U : ℝ} {A ν : ℝ → ℝ}
    (hab : a<b) (hw : 0<w) (hLen : b-a≤L) (hWL : w≤L) (hU : 0≤U)
    (hγ : MapsTo γ (Ioo a b) E)
    (hseed : ∀ r∈Ioo a b,HasDerivAt (fun s => (γ s).1) (A r) r ∧
      HasDerivAt (fun s => (γ s).2) (ν r) r ∧ A r-d (γ r)*ν r=1 ∧ |ν r|≤1)
    (hin : ∀ s∈Ioo a b,MapsTo (fun t => collarPoint γ d v ![s,t]) (Ioo (-w) w) E)
    (hδ : ∀ s∈Ioo a b,∀ t∈Ioo (-w) w,|d (γ s)+v (γ s)*t-d (collarPoint γ d v ![s,t])|≤1)
    (hf : ∀ p∈E,DifferentiableAt ℝ f p ∧
      |fderiv ℝ f p (1,0)|≤U ∧ |fderiv ℝ f p (d p,1)|≤U) :
    ∀ s∈Ioo a b,∀ t∈Ioo (-w) w,
      |f (collarPoint γ d v ![s,t])-f (γ ((a+b)/2))|≤4*U*L := by
  intro s hs t ht
  let s₀ := (a+b)/2
  have hs₀ : s₀∈Ioo a b := ⟨by dsimp [s₀]; linarith,by dsimp [s₀]; linarith⟩
  have hsd (r : ℝ) (hr : r∈Ioo a b) : HasDerivAt γ (A r,ν r) r := by
    simpa only [Prod.mk.eta] using (hseed r hr).1.prodMk (hseed r hr).2.1
  have hsc (r : ℝ) (hr : r∈Ioo a b) : |A r-d (γ r)*ν r|+|ν r|≤2 := by
    rw [(hseed r hr).2.2.1,abs_one]
    linarith only [(hseed r hr).2.2.2]
  have ht₀ : (0:ℝ)∈Ioo (-w) w := ⟨by linarith,hw⟩
  have htc (r : ℝ) (hr : r∈Ioo (-w) w) :
      |(d (γ s)+v (γ s)*r)-d (collarPoint γ d v ![s,r])*1|+|(1:ℝ)|≤2 := by
    rw [mul_one,abs_one]
    linarith only [hδ s hs r hr]
  have hS := parent_oscillation_along_interval hs₀ hs hγ hsd hsc hU hf
  have hT := parent_oscillation_along_interval ht₀ ht (hin s hs)
    (fun r _ => parabolic_transverse_hasDerivAt (γ:=γ) (d:=d) (v:=v) s r) htc hU hf
  have hbase : collarPoint γ d v ![s,0] = γ s := by simp [collarPoint,collarMap]
  rw [hbase,sub_zero] at hT
  have hsL : |s-s₀|≤L := (abs_le.mpr ⟨by linarith [hs.1,hs₀.2],by linarith [hs.2,hs₀.1]⟩)
  have htL : |t|≤L := (abs_lt.mpr ht).le.trans hWL
  have h2U : 0≤2*U := by positivity
  change |f (collarPoint γ d v ![s,t])-f (γ s₀)|≤4*U*L
  calc
    _ = |(f (collarPoint γ d v ![s,t])-f (γ s))+(f (γ s)-f (γ s₀))| := by ring_nf
    _ ≤ |f (collarPoint γ d v ![s,t])-f (γ s)|+|f (γ s)-f (γ s₀)| := abs_add_le _ _
    _ ≤ 2*U*L+2*U*L := add_le_add
      (hT.trans (mul_le_mul_of_nonneg_left htL h2U)) (hS.trans (mul_le_mul_of_nonneg_left hsL h2U))
    _ = _ := by ring

end

end PaperI.CommonNullAssignment
