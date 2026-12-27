import AYGauge

/-! I1608–1614. The ordinary e coordinate has the dγ correction. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.YChart

def System (g : ℝ → Gp) (a b d f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
    (originalUpperBodyVelocity (g t) ![a t,b t,0,d t,y,f t]) (Set.Icc (0:ℝ) 4) t

variable {g : ℝ → Gp} {a b d f : ℝ → ℝ} {y : ℝ}

def primitiveRate (g : ℝ → Gp) (a b d f : ℝ → ℝ) (y t : ℝ) : Gp :=
  ![a t,b t+g t 0*d t,g t 0*y+g t 1*f t,d t,y+g t 3*f t,f t]

theorem primitive_system (hg : System g a b d f y) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    HasDerivWithinAt g (primitiveRate g a b d f y t) (Set.Icc (0:ℝ) 4) t := by
  have he : primitiveRate g a b d f y t =
      originalUpperBodyVelocity (g t) ![a t,b t,0,d t,y,f t] := by
    ext i
    fin_cases i <;> simp [primitiveRate, originalUpperBodyVelocity]
  rw [he]
  exact hg t ht

theorem original_eq {z l g x : Gp} {τ₀ τ : ℝ} (hl : l = move z τ₀)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l g) (shearFrame (-τ))) :
    originalUpperRelativeFrame z x =
      ![g 0+τ₀-τ,g 1+τ₀*g 3,g 2+τ₀*g 4,g 3,g 4,g 5] := by
  rw [hx,hl,move_eq]
  ext i
  fin_cases i <;> simp [originalUpperRelativeFrame,originalUpperAffineComp,
    originalUpperAffineInv,shearFrame] <;> ring

theorem primitive_bound (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {p q : ℝ → ℝ} (hp : p 0 = 0) (hd : ∀ t, HasDerivAt p (q t) t)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - q t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - p t| ≤ 4*R := by
  let F := fun t => g t j - p t
  let v := fun t => primitiveRate g a b d f y t j - q t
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

theorem rate_bound_zero (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  simpa only [sub_zero] using primitive_bound h0 hg j (p:=fun _ => 0) (q:=fun _ => 0)
    rfl (fun t => hasDerivAt_const t (0:ℝ)) hR (by simpa only [sub_zero] using hv)

theorem rate_bound_one (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - 1| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t| ≤ 4*R :=
  primitive_bound h0 hg j (p:=fun t => t) (q:=fun _ => 1) rfl hasDerivAt_id' hR hv

theorem rate_bound_linear (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^2/2| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
  norm_num

theorem rate_bound_quadratic (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - t^2/2| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^3/6| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t^2/2) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 3).div_const 6 using 1
  norm_num
  ring


#print axioms primitive_system
#print axioms original_eq
#print axioms primitive_bound
#print axioms rate_bound_zero
#print axioms rate_bound_one
#print axioms rate_bound_linear
#print axioms rate_bound_quadratic
end PaperII.YChart
