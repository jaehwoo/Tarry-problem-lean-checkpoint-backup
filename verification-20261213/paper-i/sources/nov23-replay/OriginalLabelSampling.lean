import PaperILean.OriginalUpperBodyFlow
import PaperILean.RegularOriginalSlice
import PaperILean.RegularSampleLevels
import RegularIntervalPreparation

/-! Original-label sampling on a supplied central prepared segment (Paper I,
I1486--1488, I1616--1633; Paper II, II993). All paths use the project's
upper-affine composition, inverse, relative frame and body velocity. -/

noncomputable section

namespace PaperI.OriginalLabelSampling

open Set
abbrev Frame := Fin 6 → ℝ

/-- Right multiplication by this shear is the inverse of the central moving
coordinate change in the manuscript. -/
def shear (τ : ℝ) : Frame := ![τ, 0, 0, 0, 0, 0]

/-- The gauged path is based at the corrected point. The time-dependent shear
and the shear at the anchor need not coincide. -/
def gaugedRelative (j r : Frame) (τ₀ τ : ℝ) (g : Frame) : Frame :=
  originalUpperRelativeFrame (originalUpperAffineComp (originalUpperAffineComp j r) (shear τ₀))
    (originalUpperAffineComp g (shear τ))

theorem original_coordinates (j r g : Frame) (τ₀ τ : ℝ) :
    let h := gaugedRelative j r τ₀ τ g
    let q := originalUpperRelativeFrame j g
    q 4 = r 4 + h 4 + r 3 * h 5 ∧
    q 1 = r 1 + h 1 + (τ₀ + r 0) * h 3 ∧
    q 3 = r 3 + h 3 := by
  dsimp [gaugedRelative, originalUpperRelativeFrame, originalUpperAffineComp,
    originalUpperAffineInv, shear]
  constructor
  · ring
  constructor <;> ring

private def grows (I : Set ℝ) (q : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≤ y → v * (y - x) ≤ q y - q x

/-- Either orientation of the original coordinate is allowed. -/
def signedGrowth (I : Set ℝ) (q : ℝ → ℝ) (v : ℝ) : Prop :=
  grows I q v ∨ grows I (fun t => -q t) v

private theorem grows_of_derivative {I : Set ℝ} {q d : ℝ → ℝ} {v : ℝ} (hc : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivWithinAt q (d t) I t) (hlo : ∀ t ∈ I, v ≤ d t) :
    grows I q v := by
  apply hc.mul_sub_le_image_sub_of_le_deriv (fun t ht => (hd t ht).continuousWithinAt)
  · intro t ht
    exact ((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
    exact hlo t (interior_subset ht)

private theorem signed_growth_of_derivative {I : Set ℝ} {q d : ℝ → ℝ} {v : ℝ}
    (hc : Convex ℝ I) (hd : ∀ t ∈ I, HasDerivWithinAt q (d t) I t)
    (hsign : (∀ t ∈ I, v ≤ d t) ∨ (∀ t ∈ I, d t ≤ -v)) : signedGrowth I q v := by
  rcases hsign with h | h
  · exact Or.inl (grows_of_derivative hc hd h)
  · exact Or.inr (grows_of_derivative hc (fun t ht => (hd t ht).neg)
      (fun t ht => by linarith [h t ht]))

/-- Differentiate the original label's three sampling coordinates, with an
arbitrary moving gauge and the genuine body equation on the gauged curve. -/
theorem original_derivatives {I : Set ℝ} (j r : Frame) (g : ℝ → Frame) (τ : ℝ → ℝ)
    (τ₀ t : ℝ) (u : Frame)
    (vel : let h := fun s => gaugedRelative j r τ₀ (τ s) (g s)
      HasDerivWithinAt h (originalUpperBodyVelocity (h t) u) I t)
    (oneTy : u 4 = 1) :
    let h := gaugedRelative j r τ₀ (τ t) (g t)
    let q := fun s => originalUpperRelativeFrame j (g s)
    HasDerivWithinAt (fun s => q s 4) (1 + (h 3 + r 3) * u 5) I t ∧
    HasDerivWithinAt (fun s => q s 1) (u 1 + (h 0 + τ₀ + r 0) * u 3) I t ∧
    HasDerivWithinAt (fun s => q s 3) (u 3) I t := by
  let h := fun s => gaugedRelative j r τ₀ (τ s) (g s)
  have vel' : HasDerivWithinAt h (originalUpperBodyVelocity (h t) u) I t := vel
  have hd := hasDerivWithinAt_pi.mp vel'
  have he : HasDerivWithinAt (fun s => h s 4) (u 4 + h t 3 * u 5) I t := hd 4
  have hb : HasDerivWithinAt (fun s => h s 1) (u 1 + h t 0 * u 3) I t := hd 1
  have hf : HasDerivWithinAt (fun s => h s 5) (u 5) I t := hd 5
  have hδ : HasDerivWithinAt (fun s => h s 3) (u 3) I t := hd 3
  dsimp only
  constructor
  · rw [show (fun s => originalUpperRelativeFrame j (g s) 4) =
        (fun s => r 4 + h s 4 + r 3 * h s 5) from
          funext fun s => (original_coordinates j r (g s) τ₀ (τ s)).1]
    convert (he.const_add (r 4)).add (hf.const_mul (r 3)) using 1
    dsimp [h]
    rw [oneTy]
    ring
  constructor
  · rw [show (fun s => originalUpperRelativeFrame j (g s) 1) =
        (fun s => r 1 + h s 1 + (τ₀ + r 0) * h s 3) from
          funext fun s => (original_coordinates j r (g s) τ₀ (τ s)).2.1]
    convert (hb.const_add (r 1)).add (hδ.const_mul (τ₀ + r 0)) using 1
    dsimp [h]
    ring
  · rw [show (fun s => originalUpperRelativeFrame j (g s) 3) =
        (fun s => r 3 + h s 3) from funext fun s => (original_coordinates j r (g s) τ₀ (τ s)).2.2]
    exact hδ.const_add (r 3)

/-- Integrate one of the genuine shear-coordinate derivatives from the
corrected base. The base may be either endpoint of the interval. -/
private theorem width_from_anchor {q d : ℝ → ℝ} {l b t₀ B : ℝ}
    (ht₀ : t₀ ∈ Icc l b) (hq : q t₀ = 0) (hB : 0 ≤ B)
    (hd : ∀ t ∈ Icc l b, HasDerivWithinAt q (d t) (Icc l b) t)
    (hbound : ∀ t ∈ Icc l b, |d t| ≤ B) :
    ∀ t ∈ Icc l b, |q t| ≤ (b-l)*B := by
  intro t ht
  have h := (convex_Icc l b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x hx) ht₀ ht
  rw [hq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hdist : |t-t₀| ≤ b-l := abs_le.mpr ⟨by linarith [ht.1,ht₀.2], by linarith [ht.2,ht₀.1]⟩
  simpa [mul_comm] using h.trans (mul_le_mul_of_nonneg_left hdist hB)

/-- Separate margins in the fixed e, fixed b and fixed d cases. -/
def centralSliceGuard (coord : Fin 6) (r : Frame) (u : ℝ → Frame)
    (τ₀ l b A D G v : ℝ) : Prop :=
  (coord = 4 ∧ v + ((b-l)*D + |r 3|)*G ≤ 1) ∨
      (coord = 1 ∧ ∃ B : ℝ, v + ((b-l)*A + |τ₀ + r 0|)*D ≤ B ∧
        ((∀ t ∈ Icc l b, B ≤ u t 1) ∨ (∀ t ∈ Icc l b, u t 1 ≤ -B))) ∨
      (coord = 3 ∧ ((∀ t ∈ Icc l b, v ≤ u t 3) ∨ (∀ t ∈ Icc l b, u t 3 ≤ -v)))

/-- For the three central slices, the slope condition for rounding follows
from the body bounds, interval length and the chart's numerical margins.
For fixed d the speed v may shrink with H. For fixed b either sign of the
central rate is allowed. -/
theorem central_original_growth
    (j r : Frame) (g u : ℝ → Frame) (τ : ℝ → ℝ) {l b t₀ A D G v : ℝ}
    (ht₀ : t₀ ∈ Icc l b) (anchor : g t₀ = originalUpperAffineComp j r)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (vel : let h := fun t => gaugedRelative j r (τ t₀) (τ t) (g t)
      ∀ t ∈ Icc l b, HasDerivWithinAt h (originalUpperBodyVelocity (h t) (u t)) (Icc l b) t)
    (bounds : ∀ t ∈ Icc l b, |u t 0| ≤ A ∧ |u t 3| ≤ D ∧ |u t 5| ≤ G ∧ u t 4 = 1)
    (coord : Fin 6)
    (guard : centralSliceGuard coord r u (τ t₀) l b A D G v) :
    let q := fun t => originalUpperRelativeFrame j (g t) coord
    ContinuousOn q (Icc l b) ∧ signedGrowth (Icc l b) q v := by
  let h := fun t => gaugedRelative j r (τ t₀) (τ t) (g t)
  have hzero : h t₀ = 0 := by
    dsimp only [h, gaugedRelative]
    rw [anchor, originalUpperRelativeFrame_self]
  have hv (t) (ht : t ∈ Icc l b) :
      HasDerivWithinAt h (originalUpperBodyVelocity (h t) (u t)) (Icc l b) t := vel t ht
  have len0 : 0 ≤ b-l := sub_nonneg.mpr (ht₀.1.trans ht₀.2)
  have ha := width_from_anchor (q := fun t => h t 0) (d := fun t => u t 0)
    ht₀ (congrFun hzero 0) hA (fun t ht => hasDerivWithinAt_pi.mp (hv t ht) 0)
    (fun t ht => (bounds t ht).1)
  have hd := width_from_anchor (q := fun t => h t 3) (d := fun t => u t 3)
    ht₀ (congrFun hzero 3) hD (fun t ht => hasDerivWithinAt_pi.mp (hv t ht) 3)
    (fun t ht => (bounds t ht).2.1)
  have ders (t) (ht : t ∈ Icc l b) := original_derivatives j r g τ (τ t₀) t (u t)
    (vel t ht) (bounds t ht).2.2.2
  rcases guard with ⟨rfl, budget⟩ | ⟨rfl, B, budget, signβ⟩ | ⟨rfl, signδ⟩
  · refine ⟨fun t ht => (ders t ht).1.continuousWithinAt,
      Or.inl (grows_of_derivative (convex_Icc l b) (fun t ht => (ders t ht).1) ?_)⟩
    intro t ht
    have he : |(h t 3 + r 3)*u t 5| ≤ ((b-l)*D + |r 3|)*G := by
      rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add_right (hd t ht) _))
        (bounds t ht).2.2.1 (abs_nonneg _) (add_nonneg (mul_nonneg len0 hD) (abs_nonneg _))
    change v ≤ 1 + (h t 3 + r 3)*u t 5
    linarith [(abs_le.mp he).1]
  · refine ⟨fun t ht => (ders t ht).2.1.continuousWithinAt,
      signed_growth_of_derivative (convex_Icc l b) (fun t ht => (ders t ht).2.1) ?_⟩
    have herr (t) (ht : t ∈ Icc l b) :
        |(h t 0 + τ t₀ + r 0)*u t 3| ≤ ((b-l)*A + |τ t₀ + r 0|)*D := by
      rw [abs_mul, add_assoc]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add_right (ha t ht) _))
        (bounds t ht).2.1 (abs_nonneg _) (add_nonneg (mul_nonneg len0 hA) (abs_nonneg _))
    rcases signβ with hp | hn
    · exact Or.inl (fun t ht => by
        change v ≤ u t 1 + (h t 0 + τ t₀ + r 0)*u t 3
        linarith [(abs_le.mp (herr t ht)).1, hp t ht])
    · exact Or.inr (fun t ht => by
        change u t 1 + (h t 0 + τ t₀ + r 0)*u t 3 ≤ -v
        linarith [(abs_le.mp (herr t ht)).2, hn t ht])
  · exact ⟨fun t ht => (ders t ht).2.2.continuousWithinAt,
      signed_growth_of_derivative (convex_Icc l b) (fun t ht => (ders t ht).2.2) signδ⟩

end PaperI.OriginalLabelSampling
