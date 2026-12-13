import PaperILean.VerticalRibbonWeightedNativeSplit
import PaperILean.Nov17VerticalWeightedGraphProduct

/-! Exact weighted width products for both literal vertical native layouts. -/

noncomputable section
namespace PaperI.VerticalRibbon

open scoped BigOperators
open ScalarBlockAssembly

private theorem verticalWeightedGraphProduct_exact (D : ℕ) (L W e : ℝ) :
    verticalWeightedGraphProduct D L W e = (1+|e|)^(SurfaceExponentMargins.sigma D) :=
  weightedGraphWidthProduct_exact D L W e

theorem baseVerticalWeightedRowWidth_product_exact {k : ℕ} (hk : 7≤k)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    let U' := (U k k : ℝ)
    let V' := (ScalarBlockAssembly.v k : ℝ)
    let p := 2*k
    let c := k^2
    (∏ a : MonomialIndex k, baseVerticalRowWidth true k (by omega) L W e a) =
      L^(-U'-V'+(p:ℝ))*W^(-U'+V'+(c:ℝ))*L^p*(1+|e|)^(SurfaceExponentMargins.sigma k) := by
  dsimp only
  rw [baseVerticalWeightedRowWidth_product (by omega) hL hW,
    verticalWeightedGraphProduct_exact]
  have hs := weightedVerticalScalarProduct_exact k 2 hk (by omega) (by omega) hL hW
  dsimp only at hs
  rw [show k-2+2=k by omega] at hs
  rw [hs, if_pos rfl, if_pos rfl]

theorem liftedVerticalWeightedRowWidth_product_exact {k r : ℕ} (hk : 7≤k)
    (hr : 1≤r) (hmk : r+2≤k/2) (hD : 6≤k-r)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    let D := k-r
    let U' := (U k D : ℝ)
    let V' := (ScalarBlockAssembly.v D : ℝ)
    let p := k
    let c := k*(k+1)/2
    (∏ a : MonomialIndex k, liftedVerticalRowWidth true k r hr (by omega) hD L W e a) =
      L^(-U'-V'+(p:ℝ))*W^(-U'+V'+(c:ℝ))*L^p*(1+|e|)^(SurfaceExponentMargins.sigma D) := by
  dsimp only
  rw [liftedVerticalWeightedRowWidth_product hr (by omega) hD hL hW,
    verticalWeightedGraphProduct_exact]
  have hs := weightedVerticalScalarProduct_exact k (r+2) hk (by omega) hmk hL hW
  dsimp only at hs
  rw [show k-(r+2)+2=k-r by omega] at hs
  have hne : r+2≠2 := by omega
  rw [hs,if_neg hne,if_neg hne]

private theorem weightedVerticalScalarProduct_surface (k m : ℕ) (hk : 7≤k)
    (hm : 2≤m) (hmk : m≤k/2) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    let D := k-m+2
    let U' := SurfaceExponentMargins.U k m
    let V' := SurfaceExponentMargins.scalarV D
    weightedVerticalScalarProduct k m L W =
      L^(-U'-V'+2*SurfaceExponentMargins.p k m) * W^(-U'+V'+SurfaceExponentMargins.cw k m) := by
  dsimp only
  let D := k-m+2
  let p := if m=2 then 2*k else k
  let c := if m=2 then k^2 else k*(k+1)/2
  have hp : (p : ℝ) = SurfaceExponentMargins.p k m := by
    by_cases h : m=2 <;> simp [p,SurfaceExponentMargins.p,h]
  have hc : (c : ℝ) = SurfaceExponentMargins.cw k m := by
    by_cases h : m=2
    · simp [c,SurfaceExponentMargins.cw,h]
    · have hdiv : 2 ∣ k*(k+1) := by
        by_cases hpar : k%2=0
        · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hpar) _
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (k+1)%2=0)) _
      unfold c SurfaceExponentMargins.cw
      rw [if_neg h,if_neg h,Nat.cast_div_charZero hdiv]
      push_cast
      rfl
  rw [weightedVerticalScalarProduct_exact k m hk hm hmk hL hW]
  change L^(-SurfaceExponentMargins.U k m-SurfaceExponentMargins.scalarV D+(p:ℝ)) *
    W^(-SurfaceExponentMargins.U k m+SurfaceExponentMargins.scalarV D+(c:ℝ))*L^p = _
  rw [← Real.rpow_natCast L p, hp, hc, mul_right_comm, ← Real.rpow_add hL]
  simp only [two_mul, add_assoc, D]

theorem baseVerticalWeightedRowWidth_product_surface {k : ℕ} (hk : 7≤k)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    let U' := SurfaceExponentMargins.U k 2
    let V' := SurfaceExponentMargins.scalarV k
    (∏ a : MonomialIndex k, baseVerticalRowWidth true k (by omega) L W e a) =
      (L^(-U'-V'+2*SurfaceExponentMargins.p k 2)*W^(-U'+V'+SurfaceExponentMargins.cw k 2)) *
        (1+|e|)^(SurfaceExponentMargins.sigma k) := by
  dsimp only
  rw [baseVerticalWeightedRowWidth_product (by omega) hL hW, verticalWeightedGraphProduct_exact]
  have hs := weightedVerticalScalarProduct_surface k 2 hk (by omega) (by omega) hL hW
  dsimp only at hs
  rw [show k-2+2=k by omega] at hs
  rw [hs]

theorem liftedVerticalWeightedRowWidth_product_surface {k r : ℕ} (hk : 7≤k)
    (hr : 1≤r) (hmk : r+2≤k/2) (hD : 6≤k-r)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    let D := k-r
    let U' := SurfaceExponentMargins.U k (r+2)
    let V' := SurfaceExponentMargins.scalarV D
    (∏ a : MonomialIndex k, liftedVerticalRowWidth true k r hr (by omega) hD L W e a) =
      (L^(-U'-V'+2*SurfaceExponentMargins.p k (r+2))*W^(-U'+V'+SurfaceExponentMargins.cw k (r+2))) *
        (1+|e|)^(SurfaceExponentMargins.sigma D) := by
  dsimp only
  rw [liftedVerticalWeightedRowWidth_product hr (by omega) hD hL hW, verticalWeightedGraphProduct_exact]
  have hs := weightedVerticalScalarProduct_surface k (r+2) hk (by omega) hmk hL hW
  dsimp only at hs
  rw [show k-(r+2)+2=k-r by omega] at hs
  rw [hs]

end PaperI.VerticalRibbon
