import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Quantitative scalar movement of the simple real root in I775–781.
This module uses the actual positive or negative signed slope. It does not
require that the perturbed polynomial have the same top degree. -/

namespace PaperI.RankEntryPerturbedRoot

open Set

private theorem root_of_positive_slope {q : ℝ → ℝ} {u r κ ε : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hε : |q u| ≤ ε) (hsmall : ε < κ*r)
    (hc : ContinuousOn q (Icc (u-r) (u+r)))
    (hmono : ∀ x ∈ Icc (u-r) (u+r), ∀ y ∈ Icc (u-r) (u+r), x ≤ y →
      κ*(y-x) ≤ q y - q x) :
    ∃ v ∈ Ioo (u-r) (u+r), q v = 0 ∧ |v-u| ≤ ε/κ ∧
      ∀ w ∈ Icc (u-r) (u+r), q w = 0 → w = v := by
  let J := Icc (u-r) (u+r)
  have hJ : u-r ≤ u+r := by linarith
  have hl : u-r ∈ J := ⟨le_rfl,hJ⟩
  have hu : u ∈ J := ⟨by linarith,by linarith⟩
  have hh : u+r ∈ J := ⟨hJ,le_rfl⟩
  have hmono_l := hmono (u-r) hl u hu hu.1
  have hmono_h := hmono u hu (u+r) hh hu.2
  have hqabs := abs_le.mp hε
  have hleft : q (u-r) < 0 := by linarith [show κ*(u-(u-r)) = κ*r by ring, hqabs.2]
  have hright : 0 < q (u+r) := by linarith [show κ*(u+r-u) = κ*r by ring, hqabs.1]
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc hJ hc (show 0 ∈ Icc (q (u-r)) (q (u+r)) from
    ⟨hleft.le,hright.le⟩)
  have hvl : u-r < v := lt_of_le_of_ne hv.1 (fun h => by rw [h, hv0] at hleft; exact (lt_irrefl _) hleft)
  have hvh : v < u+r := lt_of_le_of_ne hv.2 (fun h => by rw [← h, hv0] at hright; exact (lt_irrefl _) hright)
  refine ⟨v, ⟨hvl,hvh⟩, hv0, ?_, ?_⟩
  · rw [le_div_iff₀ hκ]
    rcases le_total v u with hvu|huv
    · rw [abs_of_nonpos (sub_nonpos.mpr hvu)]
      have h := hmono v hv u hu hvu
      rw [hv0, sub_zero] at h
      linarith [hqabs.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      have h := hmono u hu v hv huv
      rw [hv0, zero_sub] at h
      linarith [hqabs.1]
  · intro w hw hw0
    rcases lt_trichotomy w v with hwv|heq|hvw
    · have hh := hmono w hw v hv hwv.le
      rw [hw0,hv0,sub_self] at hh
      exact (not_le_of_gt (mul_pos hκ (sub_pos.mpr hwv)) hh).elim
    · exact heq
    · have hh := hmono v hv w hw hvw.le
      rw [hw0,hv0,sub_self] at hh
      exact (not_le_of_gt (mul_pos hκ (sub_pos.mpr hvw)) hh).elim

theorem original_signed_root_motion {q : ℝ → ℝ} {u r κ ε sign : ℝ}
    (hsign : sign = 1 ∨ sign = -1)
    (hr : 0 < r) (hκ : 0 < κ) (hε : |q u| ≤ ε) (hsmall : ε < κ*r)
    (hc : ContinuousOn q (Icc (u-r) (u+r)))
    (hmono : ∀ x ∈ Icc (u-r) (u+r), ∀ y ∈ Icc (u-r) (u+r), x ≤ y →
      κ*(y-x) ≤ sign*(q y - q x)) :
    ∃ v ∈ Ioo (u-r) (u+r), q v = 0 ∧ |v-u| ≤ ε/κ ∧
      ∀ w ∈ Icc (u-r) (u+r), q w = 0 → w = v := by
  rcases hsign with rfl|rfl
  · exact root_of_positive_slope hr hκ hε hsmall hc (by simpa using hmono)
  · obtain ⟨v,hv,hzero,hmove,hunique⟩ := root_of_positive_slope (q := fun x => -q x)
      hr hκ (by simpa using hε) hsmall hc.neg (by
        intro x hx y hy hxy
        have h := hmono x hx y hy hxy
        dsimp only
        linarith)
    exact ⟨v,hv,neg_eq_zero.mp hzero,hmove,fun w hw hz => hunique w hw (by simp [hz])⟩

theorem original_signed_root_motion_of_deriv {q : ℝ → ℝ} {u r κ ε sign : ℝ}
    (hsign : sign = 1 ∨ sign = -1)
    (hr : 0 < r) (hκ : 0 < κ) (hε : |q u| ≤ ε) (hsmall : ε < κ*r)
    (hc : ContinuousOn q (Icc (u-r) (u+r)))
    (hD : DifferentiableOn ℝ q (Ioo (u-r) (u+r)))
    (hderiv : ∀ x ∈ Ioo (u-r) (u+r), κ ≤ sign*deriv q x) :
    ∃ v ∈ Ioo (u-r) (u+r), q v = 0 ∧ |v-u| ≤ ε/κ ∧
      ∀ w ∈ Icc (u-r) (u+r), q w = 0 → w = v := by
  apply original_signed_root_motion hsign hr hκ hε hsmall hc
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hxy
  · simp
  · have hc' := hc.mono (Icc_subset_Icc hx.1 hy.2)
    have hd' := hD.mono (Ioo_subset_Ioo hx.1 hy.2)
    obtain ⟨t,ht,hqt⟩ := exists_deriv_eq_slope q hxy hc' hd'
    have h := hderiv t (Ioo_subset_Ioo hx.1 hy.2 ht)
    rw [hqt] at h
    rw [← mul_div_assoc] at h
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp h

end PaperI.RankEntryPerturbedRoot
