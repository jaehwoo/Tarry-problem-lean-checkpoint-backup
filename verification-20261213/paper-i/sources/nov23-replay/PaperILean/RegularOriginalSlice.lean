import PaperILean.OriginalGaussFixedFrameArea
import Mathlib.Algebra.Order.Floor.Ring

/-! Original upper-affine slice rounding. The nonhomomorphic slices retain
the exact forced right components and use the refined compensating mesh. -/

namespace PaperI.RegularOriginalSlice

open Set
noncomputable section

abbrev Upper := Fin 6 → ℝ

def gridFloor (mesh x : ℝ) : ℝ := mesh * (⌊x / mesh⌋ : ℝ)

theorem gridFloor_error {mesh x : ℝ} (hm : 0 < mesh) :
    0 ≤ x - gridFloor mesh x ∧ x - gridFloor mesh x < mesh := by
  have hl := Int.floor_le (x / mesh)
  have hu := Int.lt_floor_add_one (x / mesh)
  rw [le_div_iff₀ hm] at hl
  rw [div_lt_iff₀ hm] at hu
  unfold gridFloor
  constructor <;> linarith

def rightComponents (x g : Upper) : Upper :=
  let D := x 3 - g 3
  let F := x 5 - g 5
  let E := x 4 - g 4 - g 3 * F
  ![x 0 - g 0, x 1 - g 1 - g 0 * D, x 2 - g 2 - g 0 * E - g 1 * F, D, E, F]

theorem comp_rightComponents (x g : Upper) :
    originalUpperAffineComp g (rightComponents x g) = x := by
  ext i
  fin_cases i <;> simp [originalUpperAffineComp, rightComponents] <;> ring

theorem rightComponents_e {x g : Upper} (h : x 4 = g 4) :
    rightComponents x g 4 = -g 3 * (x 5 - g 5) := by
  simp [rightComponents, h, neg_mul]

theorem rightComponents_b {x g : Upper} (h : x 1 = g 1) :
    rightComponents x g 1 = -g 0 * (x 3 - g 3) := by
  simp [rightComponents, h, neg_mul]

def roundCenter (mesh dMesh fMesh : ℝ) (fixed : Fin 6) (x : Upper) : Upper :=
  let a := if fixed = 0 then x 0 else gridFloor mesh (x 0)
  let d := if fixed = 3 then x 3 else gridFloor dMesh (x 3)
  let f := if fixed = 5 then x 5 else gridFloor fMesh (x 5)
  let b := if fixed = 1 then x 1 else gridFloor mesh (x 1 - a * (x 3 - d))
  let e := if fixed = 4 then x 4 else gridFloor mesh (x 4 - d * (x 5 - f))
  let c := gridFloor mesh (x 2 - a * (x 4 - e - d * (x 5 - f)) - b * (x 5 - f))
  ![a, b, c, d, e, f]

theorem roundCenter_fixed {mesh dMesh fMesh : ℝ} {fixed : Fin 6} (hfixed : fixed ≠ 2) (x : Upper) :
    roundCenter mesh dMesh fMesh fixed x fixed = x fixed := by
  fin_cases fixed <;> simp_all [roundCenter]

private theorem gridFloor_abs_le {mesh x W : ℝ} (hm : 0 < mesh) (hW : |x| ≤ W) :
    |gridFloor mesh x| ≤ W + mesh := by
  obtain ⟨hlo,hhi⟩ := gridFloor_error (x := x) hm
  have h := abs_le.mp hW
  rw [abs_le]
  constructor <;> linarith

/-- Simultaneous bounded right displacement for all five used slices. The
fixed-*b* and fixed-*e* branches keep the compensated right components. -/
theorem fixed_slice_rounding (x : Upper) (fixed : Fin 6) (hfixed : fixed ≠ 2)
    {mesh Wa Wd : ℝ} (hm : 0 < mesh) (hm1 : mesh ≤ 1)
    (ha : |x 0| ≤ Wa) (hd : |x 3| ≤ Wd) :
    let dMesh := if fixed = 1 then mesh / (Wa + 1) else mesh
    let fMesh := if fixed = 4 then mesh / (Wd + 1) else mesh
    let g := roundCenter mesh dMesh fMesh fixed x
    g fixed = x fixed ∧ originalUpperAffineComp g (rightComponents x g) = x ∧
      ∀ i, |rightComponents x g i| ≤ mesh := by
  dsimp only
  let dMesh := if fixed = 1 then mesh / (Wa + 1) else mesh
  let fMesh := if fixed = 4 then mesh / (Wd + 1) else mesh
  let g := roundCenter mesh dMesh fMesh fixed x
  change g fixed = x fixed ∧ originalUpperAffineComp g (rightComponents x g) = x ∧ _
  have hWa : 0 ≤ Wa := (abs_nonneg _).trans ha
  have hWd : 0 ≤ Wd := (abs_nonneg _).trans hd
  have hdpos : 0 < dMesh := by
    dsimp [dMesh]
    split <;> positivity
  have hfpos : 0 < fMesh := by
    dsimp [fMesh]
    split <;> positivity
  have hdle : dMesh ≤ mesh := by
    dsimp [dMesh]
    split
    · rw [div_le_iff₀ (by positivity : 0 < Wa + 1)]
      nlinarith
    · exact le_rfl
  have hfle : fMesh ≤ mesh := by
    dsimp [fMesh]
    split
    · rw [div_le_iff₀ (by positivity : 0 < Wd + 1)]
      nlinarith
    · exact le_rfl
  have haerr : |x 0 - g 0| ≤ mesh := by
    change |x 0 - (if fixed = 0 then x 0 else gridFloor mesh (x 0))| ≤ mesh
    split
    · simpa using hm.le
    · obtain ⟨hl,hu⟩ := gridFloor_error (x := x 0) hm
      rw [abs_of_nonneg hl]
      exact hu.le
  have hderr : |x 3 - g 3| ≤ dMesh := by
    change |x 3 - (if fixed = 3 then x 3 else gridFloor dMesh (x 3))| ≤ dMesh
    split
    · simpa using hdpos.le
    · obtain ⟨hl,hu⟩ := gridFloor_error (x := x 3) hdpos
      rw [abs_of_nonneg hl]
      exact hu.le
  have hferr : |x 5 - g 5| ≤ fMesh := by
    change |x 5 - (if fixed = 5 then x 5 else gridFloor fMesh (x 5))| ≤ fMesh
    split
    · simpa using hfpos.le
    · obtain ⟨hl,hu⟩ := gridFloor_error (x := x 5) hfpos
      rw [abs_of_nonneg hl]
      exact hu.le
  have hga : |g 0| ≤ Wa + 1 := by
    change |if fixed = 0 then x 0 else gridFloor mesh (x 0)| ≤ Wa + 1
    split
    · linarith
    · linarith [gridFloor_abs_le hm ha]
  have hgd : |g 3| ≤ Wd + 1 := by
    change |if fixed = 3 then x 3 else gridFloor dMesh (x 3)| ≤ Wd + 1
    split
    · linarith
    · linarith [gridFloor_abs_le hdpos hd]
  have hbCenter : g 1 = if fixed = 1 then x 1 else gridFloor mesh (x 1 - g 0 * (x 3 - g 3)) := rfl
  have heCenter : g 4 = if fixed = 4 then x 4 else gridFloor mesh (x 4 - g 3 * (x 5 - g 5)) := rfl
  have hbfr := (roundCenter_fixed hfixed x : g fixed = x fixed)
  have hb : |rightComponents x g 1| ≤ mesh := by
    by_cases h : fixed = 1
    · have hEq : x 1 = g 1 := by rw [hbCenter, if_pos h]
      rw [rightComponents_b hEq, neg_mul, abs_neg, abs_mul]
      have hmesh : (Wa + 1) * dMesh = mesh := by
        dsimp [dMesh]
        rw [if_pos h, mul_div_cancel₀ _ (by positivity : Wa + 1 ≠ 0)]
      exact (mul_le_mul hga hderr (abs_nonneg _) (by positivity)).trans (le_of_eq hmesh)
    · have hErr := gridFloor_error (x := x 1 - g 0 * (x 3 - g 3)) hm
      change |x 1 - g 1 - g 0 * (x 3 - g 3)| ≤ mesh
      rw [hbCenter, if_neg h]
      have hEq : x 1 - gridFloor mesh (x 1 - g 0 * (x 3 - g 3)) - g 0 * (x 3 - g 3) =
          (x 1 - g 0 * (x 3 - g 3)) - gridFloor mesh (x 1 - g 0 * (x 3 - g 3)) := by ring
      rw [hEq, abs_of_nonneg hErr.1]
      exact hErr.2.le
  have he : |rightComponents x g 4| ≤ mesh := by
    by_cases h : fixed = 4
    · have hEq : x 4 = g 4 := by rw [heCenter, if_pos h]
      rw [rightComponents_e hEq, neg_mul, abs_neg, abs_mul]
      have hmesh : (Wd + 1) * fMesh = mesh := by
        dsimp [fMesh]
        rw [if_pos h, mul_div_cancel₀ _ (by positivity : Wd + 1 ≠ 0)]
      exact (mul_le_mul hgd hferr (abs_nonneg _) (by positivity)).trans (le_of_eq hmesh)
    · have hErr := gridFloor_error (x := x 4 - g 3 * (x 5 - g 5)) hm
      change |x 4 - g 4 - g 3 * (x 5 - g 5)| ≤ mesh
      rw [heCenter, if_neg h]
      have hEq : x 4 - gridFloor mesh (x 4 - g 3 * (x 5 - g 5)) - g 3 * (x 5 - g 5) =
          (x 4 - g 3 * (x 5 - g 5)) - gridFloor mesh (x 4 - g 3 * (x 5 - g 5)) := by ring
      rw [hEq, abs_of_nonneg hErr.1]
      exact hErr.2.le
  have hc : |rightComponents x g 2| ≤ mesh := by
    let z := x 2 - g 0 * (rightComponents x g 4) - g 1 * (x 5 - g 5)
    have hg : g 2 = gridFloor mesh z := rfl
    change |x 2 - g 2 - g 0 * (rightComponents x g 4) - g 1 * (x 5 - g 5)| ≤ mesh
    rw [hg]
    have hEq : x 2 - gridFloor mesh z - g 0 * (rightComponents x g 4) - g 1 * (x 5 - g 5) =
        z - gridFloor mesh z := by dsimp [z]; ring
    obtain ⟨hlo,hhi⟩ := gridFloor_error (x := z) hm
    rw [hEq, abs_of_nonneg hlo]
    exact hhi.le
  refine ⟨hbfr, comp_rightComponents x g, ?_⟩
  intro i
  fin_cases i
  · exact haerr
  · exact hb
  · exact hc
  · exact hderr.trans hdle
  · exact he
  · exact hferr.trans hfle

end

end PaperI.RegularOriginalSlice
