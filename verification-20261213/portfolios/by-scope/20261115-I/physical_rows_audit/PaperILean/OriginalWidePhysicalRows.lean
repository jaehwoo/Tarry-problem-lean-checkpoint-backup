import PaperILean.OriginalFullParentCoreChart
import PaperILean.OrderMSliceRows
import PaperILean.PaperIIQuarticConnection

/-! The original four null frame equations in literal parent coefficient
coordinates. The fourth raw row carries the additional factor of two. -/

noncomputable section
namespace PaperI.WideRibbon

open Filter FullParentCore OrderMSlice
open PaperII.QuarticConnection
open scoped Topology Matrix

/-- The four raw frame rows at the normalized origin are exactly the
manuscript polynomial rows, in the same order. -/
theorem wide_null_frameRows_at_origin {k : ℕ} (J : CoefficientSpace k) (m : ℕ) :
    parentRows .null m J =
      ![originalNormalPhase J (m-1) (frameCenter 0),
        normalFirstForm J (m-1) (frameCenter 0) (frameY 0),
        normalFirstForm J (m-1) (frameCenter 0) (frameZ 0),
        normalSecondForm J (m-1) (frameCenter 0) (frameZ 0) (frameZ 0)] := by
  have hC : frameCenter 0 = (0 : PhysicalSpace) := by
    funext i
    fin_cases i <;> simp [frameCenter]
  funext i
  fin_cases i <;>
    simp [parentRows,originalNormalPhase_eq_eval,hC,normalFirstForm,normalSecondForm,
      normalPartial,normalSecond,frameY,frameZ,Fin.sum_univ_three]

/-- Tensor derivative rows use `(m-1)!` in the first three entries and
`2*(m-1)!` in the fourth, in the original monomial chart. -/
theorem wide_null_physical_row_factors {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (J : CoefficientSpace k) (i : Fin 4) :
    parentRows .null m J i =
      (if i=3 then 2 else 1) * ((m-1).factorial : ℝ) * J (rowIndex .null hm hk i) := by
  rw [parentRows_coeff .null hm hk]
  by_cases hi : i=3
  · subst i
    rw [if_pos rfl]
    have hz : Chart.zOrders .null (3:Fin 4)=2 := by decide
    have hy : Chart.yOrders .null (3:Fin 4)=0 := by decide
    rw [rawRowFactor,hz,hy]
    norm_num
  · rw [if_neg hi]
    fin_cases i <;> norm_num [rawRowFactor,Chart.yOrders,Chart.zOrders]
    exact (hi (by decide)).elim

/-- The raw frame equations and the four literal zero monomial entries
are equivalent with the complete normalized parent retained. -/
theorem wide_nullFrameRows_iff_physical_rows {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (J : CoefficientSpace k) :
    originalNullFrameRows J (m-1) 0 ↔ ∀ i, J (rowIndex .null hm hk i)=0 := by
  have hRaw : originalNullFrameRows J (m-1) 0 ↔ parentRows .null m J=0 := by
    rw [wide_null_frameRows_at_origin]
    constructor
    · rintro ⟨h₀,h₁,h₂,h₃⟩
      funext i
      fin_cases i <;> simp [h₀,h₁,h₂,h₃]
    · intro h
      exact ⟨congrFun h (0:Fin 4),congrFun h (1:Fin 4),congrFun h (2:Fin 4),congrFun h (3:Fin 4)⟩
  rw [hRaw]
  constructor
  · intro h i
    have hi : parentRows .null m J i=0 := congrFun h i
    rw [parentRows_coeff .null hm hk] at hi
    exact (mul_eq_zero.mp hi).resolve_left (rawRowFactor_pos .null m i).ne'
  · intro h
    funext i
    rw [parentRows_coeff .null hm hk,h i,mul_zero]
    rfl

theorem wide_physical_rows_of_nullFrameRows {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (J : CoefficientSpace k) (h : FullParentCore.originalNullFrameRows J (m-1) 0) :
    ∀ i, J (OrderMSlice.rowIndex .null hm hk i)=0 :=
  (wide_nullFrameRows_iff_physical_rows hm hk J).mp h

/-- A tangent frame on the actual regular null graph has the four raw
equations. The null direction is `d` at the selected point. -/
theorem wide_nullFrameRows_actual_tangent {k n : ℕ} (F : CoefficientSpace k)
    (c d : PaperI.BoundedCharacteristic.Plane → ℝ) (p : PaperI.BoundedCharacteristic.Plane)
    (hc : ContDiffAt ℝ 2 c p)
    (hRoot : ∀ᶠ q in 𝓝 p, originalNormalPhase F n ![c q,q.1,q.2]=0)
    (hκ : originalNormalPhase F (n+1) ![c p,p.1,p.2]≠0)
    (hNull : graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0) :
    originalNullFrameRows F n (tangentFrame c d p) := by
  apply (originalNullFrameRows_cartesian_graph_iff F n c p (tangentFrame c d p) hc hRoot hκ rfl rfl rfl).mpr
  exact ⟨rfl,rfl,hNull⟩

/-- The actual normalized phase has the same equations at the identity
frame, prior to any external seed shear or curvature readout. -/
theorem wide_nullFrameRows_normalized_tangent {k n : ℕ} (hn : 1≤n)
    (F : CoefficientSpace k) (c d : PaperI.BoundedCharacteristic.Plane → ℝ)
    (p : PaperI.BoundedCharacteristic.Plane) (hc : ContDiffAt ℝ 2 c p)
    (hRoot : ∀ᶠ q in 𝓝 p, originalNormalPhase F n ![c q,q.1,q.2]=0)
    (hκ : originalNormalPhase F (n+1) ![c p,p.1,p.2]≠0)
    (hNull : graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0) :
    originalNullFrameRows (originalUpperCoefficientPullback F (tangentFrame c d p)) n 0 := by
  let g := tangentFrame c d p
  have hEq : originalUpperAffineComp g 0=g := by
    funext i
    fin_cases i <;> simp [originalUpperAffineComp]
  have hAt := wide_nullFrameRows_actual_tangent F c d p hc hRoot hκ hNull
  apply (originalNullFrameRows_pullback F n hn g 0).mpr
  simpa only [hEq] using hAt

/-- Read the four monomial coefficients of this exact normalized parent. -/
theorem wide_physical_rows_actual_tangent {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (F : CoefficientSpace k) (c d : PaperI.BoundedCharacteristic.Plane → ℝ)
    (p : PaperI.BoundedCharacteristic.Plane) (hc : ContDiffAt ℝ 2 c p)
    (hRoot : ∀ᶠ q in 𝓝 p, originalNormalPhase F (m-1) ![c q,q.1,q.2]=0)
    (hκ : originalNormalPhase F m ![c p,p.1,p.2]≠0)
    (hNull : graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0) :
    ∀ i, originalUpperCoefficientPullback F (tangentFrame c d p) (rowIndex .null hm hk i)=0 := by
  apply wide_physical_rows_of_nullFrameRows hm hk
  exact wide_nullFrameRows_normalized_tangent (by omega) F c d p hc hRoot
    (by simpa only [show m-1+1=m by omega] using hκ) hNull

end PaperI.WideRibbon
