import HLScaleData

/-! II1592 onward. Compute the loss for the original m−1 free nodes and prove
the table on all real scale domains, retaining the slack in I1927. -/
noncomputable section
namespace PaperII.Finite11
open Finite78 (samples costs region enlarged window)

/-- Subtract output weights in ℝ, even on axes where the output exceeds 1001. -/
theorem stated_price (i : ℕ) (x y z : ℝ) :
    price i x y z =
      ((PaperI.chi 11 : ℝ) - rx i) * (costs i x y z).ax +
      ((PaperI.chi 11 : ℝ) - ry i) * (costs i x y z).ay +
      ((PaperI.chi 11 : ℝ) - rz i) * (costs i x y z).az -
      ((samples i : ℝ) - 1) * (costs i x y z).n := rfl

def affinePrice (i : ℕ) (x y z : ℝ) : ℝ :=
  match i with
  | 1 => 1725
  | 2 => 1809 + 683*x
  | 3 => 1708
  | 4 => 1932 + 560*x
  | 5 => 1373
  | 6 => 1266 + 569*x
  | 7 => 1154 + 553*x
  | 8 => 1319 + 662*x + 817*y
  | 9 => 1186 + 487*x + 1046*y
  | 10 => 1290
  | 11 => 1302 - 12*x
  | 12 => 1711
  | 13 => 1717 - 6*x
  | 14 => 240 + 576*x + 991*y
  | 15 => 1714 - 6*x - 3*y
  | 16 => 740 + 1009*x + 744*y
  | 17 => 1299 - 6*x - 6*y - 3*z
  | 18 => 1299 - 3*x - 6*y - 6*z
  | 19 => 1136 + 572*x + 3*y
  | 20 => 634*x + 1154*y + 633*z
  | 21 => 1160 - 6*x - 6*y + 553*z
  | 22 => 1256 + 577*x + 395*y
  | _ => 0

theorem price_identity (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 22) (x y z : ℝ) :
    price i x y z = affinePrice i x y z := by
  interval_cases i <;>
    norm_num [stated_price, chi_eleven, rx, ry, rz, entry, samples, costs, affinePrice] <;>
    ring

def Tight (i : ℕ) : Prop :=
  (∀ d x y z : ℝ, 0 ≤ d → enlarged i d x y z →
    (minimumTail i : ℝ) - 4096*d ≤ price i x y z) ∧
  (∃ x y z : ℝ, region i x y z ∧ price i x y z = minimumTail i)

private theorem realize {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 22)
    (x y z : ℝ) (h : region i x y z) (he : affinePrice i x y z = minimumTail i)
    (hb : ∀ a b c d : ℝ, 0 ≤ d → enlarged i d a b c →
      (minimumTail i : ℝ) - 4096*d ≤ affinePrice i a b c) :
    Tight i := by
  refine ⟨fun d a b c hd habc => ?_, x,y,z,h,?_⟩
  · rw [price_identity i hi hi']
    exact hb a b c d hd habc
  · exact (price_identity i hi hi' x y z).trans he

theorem row01 : Tight 1 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row02 : Tight 2 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row03 : Tight 3 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row04 : Tight 4 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row05 : Tight 5 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row06 : Tight 6 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row07 : Tight 7 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row08 : Tight 8 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row09 : Tight 9 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row10 : Tight 10 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row11 : Tight 11 := by
  refine realize (by decide) (by decide) 2 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row12 : Tight 12 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row13 : Tight 13 := by
  refine realize (by decide) (by decide) 2 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row14 : Tight 14 := by
  refine realize (by decide) (by decide) 1 1 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row15 : Tight 15 := by
  refine realize (by decide) (by decide) 1 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row16 : Tight 16 := by
  refine realize (by decide) (by decide) 0 1 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row17 : Tight 17 := by
  refine realize (by decide) (by decide) 1 0 1 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row18 : Tight 18 := by
  refine realize (by decide) (by decide) 1 0 1 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row19 : Tight 19 := by
  refine realize (by decide) (by decide) 0 1 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row20 : Tight 20 := by
  refine realize (by decide) (by decide) 0 1 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row21 : Tight 21 := by
  refine realize (by decide) (by decide) 0 1 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem row22 : Tight 22 := by
  refine realize (by decide) (by decide) 0 0 0 ?_ ?_ ?_
  · norm_num [region, enlarged, window]
  · norm_num [affinePrice, minimumTail, entry]
  · intro x y z d hd h
    simp only [enlarged, window] at h
    norm_num [minimumTail, entry, affinePrice]
    linarith

theorem tight {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 22) : Tight i := by
  interval_cases i
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22

#print axioms stated_price
#print axioms price_identity
#print axioms realize
#print axioms row01
#print axioms row02
#print axioms row03
#print axioms row04
#print axioms row05
#print axioms row06
#print axioms row07
#print axioms row08
#print axioms row09
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row15
#print axioms row16
#print axioms row17
#print axioms row18
#print axioms row19
#print axioms row20
#print axioms row21
#print axioms row22
#print axioms tight
end PaperII.Finite11
end
