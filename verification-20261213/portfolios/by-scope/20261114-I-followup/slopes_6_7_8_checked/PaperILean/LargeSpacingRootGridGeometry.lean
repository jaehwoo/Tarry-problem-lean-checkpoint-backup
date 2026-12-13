import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The literal equally spaced grid and its sample separation in I2413.
These are the geometric inputs to the actual polynomial root exclusion. -/

noncomputable section
namespace PaperI.LargeSpacingRootGrid

def node (d : ℕ) (a : ℝ) (j : Fin (d + 2)) : ℝ :=
  a * (j.val : ℝ) / ((d : ℝ) + 1)

def grid (d : ℕ) (a : ℝ) : Finset ℝ :=
  Finset.univ.image (node d a)

def radius (d : ℕ) (rho eta : ℝ) : ℝ :=
  min (eta / 2) (rho / (4 * ((d : ℝ) + 1)))

theorem node_mem_Icc (d : ℕ) (a : ℝ) (ha : 0 < a)
    (j : Fin (d + 2)) : node d a j ∈ Set.Icc 0 a := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hj : j.val ≤ d + 1 := Nat.le_of_lt_succ j.isLt
  have hjR : (j.val : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hj
  constructor
  · unfold node
    positivity
  · unfold node
    apply (div_le_iff₀ hD).mpr
    nlinarith

theorem zero_mem_grid (d : ℕ) (a : ℝ) : 0 ∈ grid d a := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(0 : Fin (d + 2)), Finset.mem_univ _, ?_⟩
  simp [node]

theorem node_injective (d : ℕ) (a : ℝ) (ha : 0 < a) :
    Function.Injective (node d a) := by
  intro j k hjk
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmul : a * (j.val : ℝ) = a * (k.val : ℝ) :=
    (div_left_inj' hD.ne').mp hjk
  have hval : (j.val : ℝ) = (k.val : ℝ) :=
    mul_left_cancel₀ ha.ne' hmul
  apply Fin.ext
  exact_mod_cast hval

theorem grid_card (d : ℕ) (a : ℝ) (ha : 0 < a) :
    (grid d a).card = d + 2 := by
  classical
  unfold grid
  rw [Finset.card_image_of_injective _ (node_injective d a ha)]
  simp

theorem node_adjacent (d : ℕ) (a : ℝ) (j : Fin (d + 1)) :
    node d a j.succ - node d a j.castSucc = a / ((d : ℝ) + 1) := by
  change a * ((j.val + 1 : ℕ) : ℝ) / ((d : ℝ) + 1) -
    a * (j.val : ℝ) / ((d : ℝ) + 1) = a / ((d : ℝ) + 1)
  push_cast
  ring

theorem radius_pos (d : ℕ) (rho eta : ℝ) (hrho : 0 < rho)
    (heta : 0 < eta) : 0 < radius d rho eta := by
  unfold radius
  apply lt_min
  · positivity
  · positivity

theorem radius_le_eta_half (d : ℕ) (rho eta : ℝ) :
    radius d rho eta ≤ eta / 2 :=
  min_le_left _ _

theorem four_mul_radius_le_spacing (d : ℕ) (rho eta : ℝ) :
    4 * radius d rho eta ≤ rho / ((d : ℝ) + 1) := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmin : radius d rho eta ≤ rho / (4 * ((d : ℝ) + 1)) :=
    min_le_right _ _
  calc
    4 * radius d rho eta ≤ 4 * (rho / (4 * ((d : ℝ) + 1))) := by
      exact mul_le_mul_of_nonneg_left hmin (by norm_num)
    _ = rho / ((d : ℝ) + 1) := by
      field_simp [hD.ne'] <;> ring

theorem sample_separation (d : ℕ) (a rho x delta : ℝ)
    (ha : 0 < a) (_hrho : 0 < rho) (hlarge : rho ≤ a * |delta|)
    (j k : Fin (d + 2)) (hne : j ≠ k) :
    rho / ((d : ℝ) + 1) ≤
      |(x + node d a j * delta) - (x + node d a k * delta)| := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hval : j.val ≠ k.val := by
    intro h
    exact hne (Fin.ext h)
  have hdiff : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
    rcases lt_or_gt_of_ne hval with h | h
    · have hcast : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hcast : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hfactor : (x + node d a j * delta) - (x + node d a k * delta) =
      (a / ((d : ℝ) + 1)) * ((j.val : ℝ) - (k.val : ℝ)) * delta := by
    unfold node
    ring
  have habs : |(x + node d a j * delta) - (x + node d a k * delta)| =
      (a / ((d : ℝ) + 1)) * |(j.val : ℝ) - (k.val : ℝ)| * |delta| := by
    rw [hfactor, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg ha.le hD.le)]
  rw [habs]
  calc
    rho / ((d : ℝ) + 1) ≤ (a * |delta|) / ((d : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlarge hD.le
    _ = (a / ((d : ℝ) + 1)) * 1 * |delta| := by ring
    _ ≤ (a / ((d : ℝ) + 1)) * |(j.val : ℝ) - (k.val : ℝ)| * |delta| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg delta)
      exact mul_le_mul_of_nonneg_left hdiff (div_nonneg ha.le hD.le)

end PaperI.LargeSpacingRootGrid
