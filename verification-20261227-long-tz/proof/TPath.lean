import FMargins
import DFlow

/-! I1569 and II902. The last component of each normalized field equals
one. All other components used below can vary along the slot. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

def FlowBounds (c : Model) (δ B α χ d : ℝ) : Prop :=
  match c with
  | .M5 => |α-1| ≤ δ/256
  | .P4 => |α| ≤ δ^2/(256*B) ∧ |χ-1| ≤ δ/256 ∧ |d| ≤ B/16
  | .C5 | .C4 => |α-1| ≤ δ/256 ∧ |χ| ≤ δ/256 ∧ |d-1| ≤ δ/256

def FSystem (g : ℝ → Gp) (α χ d : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
    (originalUpperBodyVelocity (g t) ![α t,χ t,0,d t,0,1]) (Set.Icc (0:ℝ) 4) t

variable {g : ℝ → Gp} {α χ d : ℝ → ℝ} {δ B : ℝ}

def primitiveRate (g : ℝ → Gp) (α χ d : ℝ → ℝ) (t : ℝ) : Gp :=
  ![α t,χ t + g t 0 * d t,g t 1,d t,g t 3,1]

theorem primitive_system (hg : FSystem g α χ d) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    HasDerivWithinAt g (primitiveRate g α χ d t) (Set.Icc (0:ℝ) 4) t := by
  have he : primitiveRate g α χ d t =
      originalUpperBodyVelocity (g t) ![α t,χ t,0,d t,0,1] := by
    ext i
    fin_cases i <;> simp [primitiveRate, originalUpperBodyVelocity]
  rw [he]
  exact hg t ht

theorem primitive_bound (h0 : g 0 = 0) (hg : FSystem g α χ d) (j : Fin 6)
    {p q : ℝ → ℝ} (hp : p 0 = 0) (hd : ∀ t, HasDerivAt p (q t) t)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g α χ d t j - q t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - p t| ≤ 4*R := by
  let f := fun t => g t j - p t
  let v := fun t => primitiveRate g α χ d t j - q t
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt f (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (primitive_system hg t ht) j).sub
      (hd t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ R :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : f 0 = 0 := by simp [f,h0,hp]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

theorem rate_bound_zero (h0 : g 0 = 0) (hg : FSystem g α χ d) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g α χ d t j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  simpa only [sub_zero] using primitive_bound h0 hg j (p:=fun _ => 0) (q:=fun _ => 0)
    rfl (fun t => hasDerivAt_const t (0:ℝ)) hR (by simpa only [sub_zero] using hv)

theorem rate_bound_one (h0 : g 0 = 0) (hg : FSystem g α χ d) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g α χ d t j - 1| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t| ≤ 4*R :=
  primitive_bound h0 hg j (p:=fun t => t) (q:=fun _ => 1) rfl hasDerivAt_id' hR hv

theorem rate_bound_linear (h0 : g 0 = 0) (hg : FSystem g α χ d) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g α χ d t j - t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^2/2| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
  norm_num

theorem rate_bound_quadratic (h0 : g 0 = 0) (hg : FSystem g α χ d) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g α χ d t j - t^2/2| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^3/6| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t^2/2) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 3).div_const 6 using 1
  norm_num
  ring

theorem flow_f (h0 : g 0 = 0) (hg : FSystem g α χ d) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t 5 - t| ≤ 0 := by
  simpa only [mul_zero] using rate_bound_one h0 hg 5 (R:=0) le_rfl
    (fun t _ => by simp [primitiveRate])

theorem sample_time (c : Model) (i : Fin c.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have hm : c.m ≤ 5 := by cases c <;> decide
  have hi : i.val ≤ 4 := by omega
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩

#print axioms primitive_system
#print axioms primitive_bound
#print axioms rate_bound_zero
#print axioms rate_bound_one
#print axioms rate_bound_linear
#print axioms rate_bound_quadratic
#print axioms flow_f
#print axioms sample_time
end PaperII.FChart
