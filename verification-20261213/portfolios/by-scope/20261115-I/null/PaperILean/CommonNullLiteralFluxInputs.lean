import PaperILean.CommonNullRouteLengths
import PaperILean.CommonNullArcPacking

/-! Derive the literal signed-route count and anchor bridge from the
original packing model for both a wide band/corridor and a graph arc. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperII.EndpointRangesWhole

noncomputable section

theorem literal_signed_corridor_inputs {ι : Type} [DecidableEq ι]
    {C E : Set Plane} {c₀ d : Plane → ℝ} {ws c CP τ T P Λ m : ℝ}
    {labels piece : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {ratePow rPow aPow fPow packPow sizePow compPow : ℕ} (hP : 2≤P)
    (model : BandModelNeighborhoods labels rep (originalAffineHomogeneousMatrix ∘ fixed) E d P rPow aPow fPow)
    (packing : OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow)
    (W : ActualBandedCorridor C E d ws c CP τ T (P^ratePow))
    (hτ : 1≤τ) (hm : τ≤m) (hH : τ≤W.b-W.a) (hws : 2*ws≤m) (hCP : 2≤CP)
    (hScale : m/τ≤P^sizePow)
    (hRoute : (∃ b,W.index=.small (.high b)) ∨ (∃ n b,W.index=.large n (.high b)))
    (hp : piece⊆labels) (hrep : ∀ i∈piece,rep i∈C)
    (hFixed : ∀ i∈labels,∀ j,|fixedEndpointFrame (fixed i) c₀ d (rep i) j|≤P^compPow) :
    let Γ := corridorMid W.left W.right
    let α := transverseResidual Γ d
    let ell := flux α W.a W.b
    let L := roundedDyadicScale (max m ell)
    let R := roundedDyadicScale m
    ∃ pos : Bool,
      IntervalIntegrable α volume W.a W.b ∧
      (∀ z∈Ioo W.a W.b,residualSign (α z) pos ∧ 1≤|α z|) ∧
      1≤ell ∧ max m ell≤P^sizePow*ell ∧
      (piece.card : ℝ)≤P^(fPow*packPow+max rPow aPow+ratePow+9)*Λ*(L*R) ∧
      ∀ i∈piece,(rep i).2∈Ioo W.a W.b ∧ |Γ (rep i).2-(rep i).1|≤L ∧
        |d (Γ (rep i).2,(rep i).2)-d (rep i)|≤P^(max ratePow compPow)*L ∧
        IntrinsicReach E d (rep i) (Γ (rep i).2,(rep i).2) (3*L) ∧
        ∀ j,|fixedEndpointFrame (fixed i) c₀ d (rep i) j|≤P^(max ratePow compPow) := by
  intro Γ α ell L R
  obtain ⟨J⟩ := actual_signed_band_route W hτ hm hH hws hCP hRoute
  obtain ⟨hCount,hBridge⟩ := signed_band_scale_and_count hP model packing W J (hτ.trans hm) hp hrep
  have hP₁ : 1≤P := by linarith
  have hL : 0≤L := zero_le_one.trans (one_le_roundedDyadicScale _)
  have he : 0≤ell := zero_le_one.trans J.long.1
  refine ⟨J.positive,J.integral,J.signed,J.long.1,
    J.long.2.1.trans (mul_le_mul_of_nonneg_right hScale he),hCount,?_⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hBridge i hi
  exact ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (le_max_left ..)) hL),h₄,
    fun j => (hFixed i (hp hi) j).trans (pow_le_pow_right₀ hP₁ (le_max_right ..))⟩

theorem literal_signed_arc_inputs {ι : Type} [DecidableEq ι]
    {a b T P Λ m τ : ℝ} {Γ : ℝ → ℝ} {E A : Set Plane} {c d : Plane → ℝ} {pos : Bool}
    {labels piece : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {rPow aPow fPow packPow sizePow boundPow : ℕ} (hP : 2≤P)
    (model : BandModelNeighborhoods labels rep (originalAffineHomogeneousMatrix ∘ fixed) E d P rPow aPow fPow)
    (packing : OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow)
    (hτ : 1≤τ) (hm : τ≤m) (hT : τ≤b-a) (hScale : m/τ≤P^sizePow)
    (hΓ : AnalyticOnNhd ℝ Γ (Ioo a b))
    (hSign : OneDerivativeSign Γ (Ioo a b)) (hBound : ∀ z∈Ioo a b,|Γ z|≤T)
    (hA : graphArc a b Γ⊆A) (hAE : closure A⊆E) (hD : ContinuousOn d E)
    (hp : piece⊆labels) (hRep : ∀ i∈piece,rep i∈graphArc a b Γ)
    (hFixed : ∀ i∈labels,∀ j,|fixedEndpointFrame (fixed i) c d (rep i) j|≤P^boundPow)
    (hα : ∀ z∈Ioo a b,smallResidual (transverseResidual Γ d z) (.high pos)) :
    let α := transverseResidual Γ d
    let ell := flux α a b
    let L := roundedDyadicScale (max m ell)
    let R := roundedDyadicScale m
    IntervalIntegrable α volume a b ∧
      (∀ z∈Ioo a b,residualSign (α z) pos ∧ 1≤|α z|) ∧ 1≤ell ∧ max m ell≤P^sizePow*ell ∧
      (piece.card : ℝ)≤P^(fPow*packPow+rPow+2)*Λ*(L*R) ∧
      ∀ i∈piece,(rep i).2∈Ioo a b ∧ |Γ (rep i).2-(rep i).1|≤L ∧
        |d (Γ (rep i).2,(rep i).2)-d (rep i)|≤P^boundPow*L ∧
        IntrinsicReach E d (rep i) (Γ (rep i).2,(rep i).2) (3*L) ∧
        ∀ j,|fixedEndpointFrame (fixed i) c d (rep i) j|≤P^boundPow := by
  intro α ell L R
  have hab : a<b := by linarith
  have hI : IntervalIntegrable α volume a b :=
    actual_arc_residual_integrable hab hΓ hSign hBound hD ((closure_mono hA).trans hAE)
  have hLong := narrow_collar_estimates hτ hm hT (show (0:ℝ)≤m by linarith) hI hα
  have hEll : 1≤ell := hτ.trans (hT.trans hLong.vertical_le_flux)
  have hLen : max m ell≤P^sizePow*ell := hLong.scale_comparison.2.trans
    (mul_le_mul_of_nonneg_right hScale (zero_le_one.trans hEll))
  have hCount := actual_signed_arc_original_count (m:=m) hP model packing (hτ.trans hT)
    hΓ hSign hBound hA hAE hD hp hRep hLong.vertical_le_flux
  have hL : 1≤L := one_le_roundedDyadicScale _
  refine ⟨hI,fun z hz => ⟨(hα z hz).2,(hα z hz).1.le⟩,hEll,hLen,hCount,?_⟩
  intro i hi
  have hRow := hRep i hi
  have hSame : (Γ (rep i).2,(rep i).2)=rep i := Prod.ext hRow.2.symm rfl
  refine ⟨hRow.1,?_,?_,?_,hFixed i (hp hi)⟩
  · rw [hRow.2,sub_self,abs_zero]
    exact zero_le_one.trans hL
  · rw [hSame,sub_self,abs_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (zero_le_one.trans hL)
  · rw [hSame]
    exact intrinsicReach_refl (hAE (subset_closure (hA hRow))) (by linarith)

end

end PaperI.CommonNullAssignment
