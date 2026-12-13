import PaperILean.OriginalGaussOpenCutModel
import PaperILean.OriginalJointComponentScales

/-! One selected finite cut pair supplies a full outer collar on the same
actual lift. Its artificial diagonal becomes a point tag only inside the
original open cut model. -/
noncomputable section
namespace PaperI
open Set Metric

theorem originalGauss_tagged_cut_collar {k : ℕ}
    (F : CoefficientSpace k) (n : ℕ) (cuts : Set OriginalGaussPlane)
    (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    {a b r T : ℝ}
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioo a b))
    (C : Set ℝ) (hC : C ⊆ Icc a b)
    (hmono : ∀ u ∈ C, ∀ v ∈ C, (∀ x ∈ Ioo u v, x ∉ C) →
      MonotoneOn f (Ioo u v) ∨ AntitoneOn f (Ioo u v))
    (c : Fin 2 → ℝ) (h0 : c 0 ∈ C) (h1 : c 1 ∈ C)
    (hgap : ∀ x ∈ Ioo (c 0) (c 1), x ∉ C) (dir : Fin 2)
    (root : ℝ → OriginalGaussPlane) (hroot : ContinuousOn root (Ioo a b))
    (hRetain : ∀ t ∈ Ioo a b,
      let γ : OriginalGaussPlane := if dir = 0 then ![t,f t] else ![f t,t]
      γ ∈ planarCoordinateBox T ∧ originalGaussRelevantCutLift F n inner outer cuts r γ (root t)) :
    ∃ tag : OriginalGaussCutGraphTag F n cuts inner outer r,
      tag.direction=dir ∧ tag.root=root ∧
      tag.interval=(Ioo (c 0) (c 1) ∪ {x | x = c 0 ∧ x = c 1}) ∩ Ioo a b := by
  let I := (Ioo (c 0) (c 1) ∪ {x | x = c 0 ∧ x = c 1}) ∩ Ioo a b
  let γ : ℝ → OriginalGaussPlane := fun t => if dir=0 then ![t,f t] else ![f t,t]
  obtain ⟨ho,hcon,hid,hm⟩ := originalGauss_cut_pair_monotone_restriction
    f hf C hC hmono c h0 h1 hgap dir
  refine ⟨⟨I,ho,dir,γ,root,fun t _ => hid t,hcon,hm,hroot.mono inter_subset_right,
    fun t ht => (hRetain t ht.2).2,?_⟩,rfl,rfl,rfl⟩
  apply (planarCoordinateBox_euclidean_isBounded (T+r)).subset
  apply image_mono
  intro q hq
  obtain ⟨t,ht,hq'⟩ := mem_iUnion₂.mp hq
  have hb := (hRetain t ht.2).1
  have hd := mem_ball.mp hq'
  change ∀ j : Fin 2, |q j| ≤ T+r
  intro j
  have hγ : |γ t j| ≤ T := hb j
  have hdist := (dist_le_pi_dist q (γ t) j).trans_lt hd
  rw [Real.dist_eq] at hdist
  linarith only [abs_sub_abs_le_abs_sub (q j) (γ t j),hdist,hγ]

end PaperI
