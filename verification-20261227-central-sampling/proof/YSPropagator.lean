import YSNorm

/-! I1660–1665. Apply the interval estimate to the actual moving
coordinates G G₀⁻¹. For the smallness range used here it suffices
to absorb the uniform maximum of the position into the left side. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

variable {ε a : ℝ} {g : ℝ → Row} {x : Row}

def Compared (a ε : ℝ) (g : ℝ → Row) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 4, ∃ p q u d f y : ℝ,
    HasDerivWithinAt g (field p q u d f y (g t)) (Icc (0:ℝ) 4) t ∧
    Errors ε p (q-a) u (d-1) (f-1) (y-(1-a))

theorem absorb (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (h : ∀ t ∈ Icc (0:ℝ) 4, ∃ v : Row,
      HasDerivWithinAt g v (Icc (0:ℝ) 4) t ∧ ‖v‖ ≤ 8192*ε*‖g t‖) :
    ∀ t ∈ Icc (0:ℝ) 4, ‖g t-g 0‖ ≤ 65536*ε*‖g 0‖ := by
  choose! v hv using h
  have hc : ContinuousOn g (Icc (0:ℝ) 4) := fun t ht => (hv t ht).1.continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 4))
    hc.norm
  have hder (t : ℝ) (ht : t ∈ Ico (0:ℝ) 4) : ‖v t‖ ≤ 8192*ε*‖g s‖ :=
    (hv t ⟨ht.1,ht.2.le⟩).2.trans
      (mul_le_mul_of_nonneg_left (hm ⟨ht.1,ht.2.le⟩) (by positivity))
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) :
      ‖g t-g 0‖ ≤ 32768*ε*‖g s‖ := by
    have hw := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hv u hu).1) hder t ht
    rw [sub_zero] at hw
    exact (hw.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))).trans_eq (by ring)
  have hmax : ‖g s‖ ≤ 2*‖g 0‖ := by
    have hs' := norm_sub_norm_le (g s) (g 0)
    linarith only [hs',hbound s hs,mul_le_mul_of_nonneg_right hle (norm_nonneg (g s))]
  intro t ht
  exact (hbound t ht).trans
    ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by ring))

theorem propagator (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (h : Compared a ε g) (hz : g 0 = x) :
    ∀ t ∈ Icc (0:ℝ) 4, ‖g t-model a t x‖ ≤ 4194304*ε*‖x‖ := by
  let Z := fun s => model a (-s) (g s)
  have hz' : Z 0 = x := by simp [Z,hz]
  have ht' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : |t| ≤ 4 := by rw [abs_of_nonneg ht.1];exact ht.2
  have hw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : ∃ v : Row,
      HasDerivWithinAt Z v (Icc (0:ℝ) 4) t ∧ ‖v‖ ≤ 8192*ε*‖Z t‖ := by
    obtain ⟨p,q,u,d,f,y,hder,hb⟩ := h t ht
    refine ⟨_,comparison_deriv a hder,?_⟩
    have hm : ‖g t‖ ≤ 64*‖Z t‖ := by
      have hm' := matrix_bound (Z t) ha (ht' t ht)
      simpa only [Z,inverse] using hm'
    exact (matrix_bound _ ha (show |-t| ≤ 4 by rw [abs_neg]; exact ht' t ht)).trans
      ((mul_le_mul_of_nonneg_left ((field_bound (g t) hb).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))) (by norm_num)).trans_eq (by ring))
  intro t ht
  have hb := absorb he hle hw t ht
  rw [hz'] at hb
  have hcmp := matrix_bound (Z t-x) ha (ht' t ht)
  rw [← additive] at hcmp
  have heq : model a t (Z t) = g t := inverse _ _ _
  rw [heq] at hcmp
  exact hcmp.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

#print axioms absorb
#print axioms propagator
end PaperII.YChart.Swap

