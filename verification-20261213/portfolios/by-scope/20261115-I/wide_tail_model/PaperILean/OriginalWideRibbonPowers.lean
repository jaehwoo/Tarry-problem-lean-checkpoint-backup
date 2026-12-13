import PaperILean.OriginalWideRibbonSummation
import PaperILean.StrongAtlasQuadraticBalance
import PaperILean.FiniteSlopesProduct

/-! Paper I I2478–2510 and I2543–2550. Closed forms and signed real powers
are kept separate from the geometric width, seed, and determinant estimates. -/

noncomputable section
namespace PaperI.WideRibbon
open scoped BigOperators ENNReal

def derivativeDegree (k m : ℕ) : ℕ := k-m+2

def squareIndexSum (d : ℕ) : ℝ := (d:ℝ)*((d:ℝ)+1)^2/2

def scalarIndexSum (k m : ℕ) : ℝ :=
  let D := derivativeDegree k m
  squareIndexSum D + squareIndexSum (D-3) + ∑ r ∈ Finset.Icc 3 (D/2), squareIndexSum (D-2*r)
    + (chi k : ℝ) - chi D

def parentPositiveHorizontalCount (k m : ℕ) : ℝ :=
  if m=2 then (k:ℝ)*((k:ℝ)+1) else (k:ℝ)*((k:ℝ)+1)/2

def graphCurvatureHorizontalSum (D : ℕ) : ℝ := ((D:ℝ)-3)*((D:ℝ)-4)^2/2

def graphCurvatureVerticalSum (D : ℕ) : ℝ := ((D:ℝ)-4)*((D:ℝ)-3)*((D:ℝ)-2)/2

def determinantLoss (D : ℕ) : ℕ :=
  if D≤9 then FiniteSlopes.sourceMultiplicity D else StrongAtlas.tD D

def transverseExponent (k m : ℕ) : ℝ :=
  scalarIndexSum k m - parentPositiveHorizontalCount k m - k
    + graphCurvatureHorizontalSum (derivativeDegree k m)

def longitudinalExponent (k m : ℕ) : ℝ :=
  scalarIndexSum k m + graphCurvatureVerticalSum (derivativeDegree k m) - 3*k - 1
    - determinantLoss (derivativeDegree k m)

theorem derivativeDegree_at_least_seven {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hmK : m≤k/2) :
    7≤derivativeDegree k m := by
  unfold derivativeDegree
  omega

theorem derivativeDegree_nine_at_fourteen {k m : ℕ} (hk : 14≤k) (hmK : m≤k/2)
    (hD : derivativeDegree k m=9) : k=14 ∧ m=7 := by
  unfold derivativeDegree at hD
  omega

theorem determinantLoss_seven : determinantLoss 7=5 := rfl
theorem determinantLoss_eight : determinantLoss 8=5 := rfl
theorem determinantLoss_nine : determinantLoss 9=8 := rfl

theorem determinantLoss_general {D : ℕ} (hD : 10≤D) : determinantLoss D=StrongAtlas.tD D := by
  unfold determinantLoss
  rw [if_neg (by omega)]

theorem wide_ribbon_five_factors (k m : ℕ) {w H : ℝ} (hw : 0<w) (hH : 0<H) :
    let U := scalarIndexSum k m
    let c := parentPositiveHorizontalCount k m
    let D := derivativeDegree k m
    ((w^(-U+c+k) * H^(-U+k)) *
      (w^(-graphCurvatureHorizontalSum D) * H^(-graphCurvatureVerticalSum D))) *
      H^(2*(k:ℝ)-1) * H^((determinantLoss D:ℕ):ℝ) * H^(2:ℝ) =
        w^(-transverseExponent k m) * H^(-longitudinalExponent k m) := by
  dsimp only
  let a := graphCurvatureHorizontalSum (derivativeDegree k m)
  let b := graphCurvatureVerticalSum (derivativeDegree k m)
  let μ : ℝ := determinantLoss (derivativeDegree k m)
  let U := scalarIndexSum k m
  let c := parentPositiveHorizontalCount k m
  have hA : -transverseExponent k m = (-U+c+k)+(-a) := by
    dsimp [transverseExponent,U,c,a]
    ring
  have hB : -longitudinalExponent k m = (-U+k)+(-b)+(2*(k:ℝ)-1)+μ+2 := by
    dsimp [longitudinalExponent,U,b,μ]
    ring
  change ((w^(-U+c+k)*H^(-U+k))*(w^(-a)*H^(-b)))*H^(2*(k:ℝ)-1)*H^μ*H^(2:ℝ) = _
  calc
    _ = (w^(-U+c+k)*w^(-a))*(H^(-U+k)*H^(-b)*H^(2*(k:ℝ)-1)*H^μ*H^(2:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hw, ← Real.rpow_add hH, ← Real.rpow_add hH,
        ← Real.rpow_add hH, ← Real.rpow_add hH, ← hA, ← hB]

/-- The I2550 sum using the exact exponents of I2525. -/
theorem wide_ribbon_dyadic_sum_source (k m : ℕ) {S K : ℝ} (hS : 1≤S) (hK : 0≤K)
    (v : ℕ → ℝ≥0∞)
    (h : ∀ j ∈ dyadicHeights S, v j ≤ ENNReal.ofReal
      (K * (S/(2:ℝ)^j)^(-transverseExponent k m) * ((2:ℝ)^j)^(-longitudinalExponent k m))) :
    (∑ j ∈ dyadicHeights S, v j) ≤ ENNReal.ofReal (K * (1+Real.log S) *
      S^(-min (transverseExponent k m) ((transverseExponent k m+longitudinalExponent k m)/2))) :=
  original_wide_ribbon_dyadic_sum _ _ hS hK v h

end PaperI.WideRibbon
