import PaperILean.OriginalWideRibbonTagSelection
import PaperILean.OriginalWideRibbonPrefactors
import PaperILean.OriginalWideSeedTagCount

/-! Integrate the literal collection of native tags over the original
common good endpoints. This step has no per-tag lower area requirement. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set MeasureTheory OrderMSlice OrderMIncidence OriginalHaarWindowMeasures
open StrongAtlas StrongAtlasActualConstantColumn NullSlice ParentLift
open scoped Topology ENNReal

structure WideGeometricIncidence (k m : ℕ) (hm : 2≤m) (hk : m+2≤k)
    (P w H : ℝ) (seedPow widthPow pivotPow slopePow pointPow haarPow : ℕ) where
  phases : Set (CoefficientSpace k)
  good : Set (PhysicalCoordinates k)
  a₀ : ℝ≥0∞
  a₀_pos : a₀≠0
  a₀_finite : a₀≠∞
  good_area : ∀ F∈phases, a₀≤(volume : Measure Center) {v | (F,v)∈good}
  candidate : Set Center
  candidate_measurable : MeasurableSet candidate
  candidateArea : ℝ≥0∞
  candidateArea_upper : volume candidate≤candidateArea
  area_ratio : candidateArea≤a₀*ENNReal.ofReal (P^pointPow*H^(2:ℝ))
  window : Set (CoefficientSpace k)
  window_measurable : MeasurableSet window
  haar_cap : ∀ J g₀, subgroupHaar (activeSubgroup .null)
    (orbitCosetWindow (activeSubgroup .null) window J g₀ false)≤ENNReal.ofReal (P^haarPow)
  physical_endpoints : ∀ q∈good, ∃ (g : Fin 6 → ℝ) (c : Tangent → ℝ) (Γ : ℝ → ℝ),
    q.2=![g 4,g 5] ∧
    (∀ i, originalUpperCoefficientPullback q.1 g (rowIndex .null hm (by omega) i)=0) ∧
    (endpointHaarPair g).2∈candidate ∧ q.1∈window ∧
    WideEndpointData m (originalUpperCoefficientPullback q.1 g) (originalGaussGraphPullback g c)
      (centeredSeed Γ g) P w H seedPow widthPow pivotPow slopePow

/-- The selected-free coefficient readout stores the original normalized
parent exactly, including its zero physical rows. -/
theorem zeroNormal_split_of_rows {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (F : CoefficientSpace k)
    (h : ∀ i,F (r i)=0) : zeroNormal r (splitCoefficients r F).1=F := by
  have h0 : (splitCoefficients r F).2=0 := by
    funext i
    rw [splitCoefficients_normal]
    exact h i
  change (splitCoefficients r).symm ((splitCoefficients r F).1,0)=F
  rw [← h0,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]

def WideGeometricIncidence.tagContext {k m : ℕ} {hm : 2≤m} {hk : m+2≤k}
    {P w H : ℝ} {se wp pp sp ap hp : ℕ}
    (G : WideGeometricIncidence k m hm hk P w H se wp pp sp ap hp)
    (K : ℝ) (d N : ℕ) (hP : 0<P) (hH : 0<H) :
    WideTagContext k m hm hk where
  w := w
  H := H
  K := K
  candidate := G.candidate
  candidate_measurable := G.candidate_measurable
  candidateArea := G.candidateArea
  candidateArea_upper := G.candidateArea_upper
  window := G.window
  window_measurable := G.window_measurable
  η := (P^pp)⁻¹
  δ := P^(-(d:ℝ)) * H^(-(determinantLoss (derivativeDegree k m):ℝ))
  Bstar := P^pp
  η_pos := inv_pos.mpr (pow_pos hP _)
  δ_pos := mul_pos (Real.rpow_pos_of_pos hP _) (Real.rpow_pos_of_pos hH _)
  Nfib := N

theorem actual_wide_assembly {ι : Type} [Fintype ι] {k m D : ℕ}
    (hk : 10≤k) (hm : 2≤m) (hmK : m≤k/2) (hk' : m+2≤k)
    {P w H : ℝ} (hP : 2≤P) (hH : 1≤H) (hWH : H≤w)
    (se wp pp sp ap hp : ℕ) (G : WideGeometricIncidence k m hm hk' P w H se wp pp sp ap hp)
    (K : ℝ) (d N boxPow seedPow fibPow : ℕ)
    (hP₀ : 0<P) (hH₀ : 0<H) (hD : 6≤D)
    (A : ι → WideNativeAtlas k D)
    (hN : (N:ℝ)≤P^fibPow)
    (hCard : (Fintype.card ι:ℝ)≤P^seedPow*H^(2*(k:ℝ)-1))
    (hBox : ∀ i, volume ((A i).box (G.tagContext K d N hP₀ hH₀) hD) ≤ ENNReal.ofReal
      (P^boxPow * (scalarWidthProduct k m w H*curvatureWidthProduct (derivativeDegree k m) w H)))
    (hFib : ∀ i y,
      ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) '' (A i).domain (G.tagContext K d N hP₀ hH₀) hD)
        ∩ (A i).raw ⁻¹' {y}).encard≤N)
    (hCover : ∀ q∈G.good, ∃ g : Fin 6 → ℝ, q.2=![g 4,g 5] ∧
      (∀ i, originalUpperCoefficientPullback q.1 g (rowIndex .null hm (by omega) i)=0) ∧
      (endpointHaarPair g).2∈G.candidate ∧ q.1∈G.window ∧
      ∃ i : ι, (splitCoefficients (rowIndex .null hm ((Nat.le_succ (m+1)).trans hk')) (originalUpperCoefficientPullback q.1 g)).1
        ∈(A i).domain (G.tagContext K d N hP₀ hH₀) hD) :
    volume G.phases ≤ ENNReal.ofReal
      (P^(boxPow+(wideFactorialCost k m+4*pp+hp+fibPow+4*pp+d)+ap+seedPow)*
        w^(-transverseExponent k m)*H^(-longitudinalExponent k m)) := by
  let T := G.tagContext K d N hP₀ hH₀
  let X (i : ι) := (A i).pointFactor T hD (hFib i)
  have hData (i : ι) := (A i).pointFactor_data T hD (hFib i)
  let C : ℝ≥0∞ := ENNReal.ofReal (P^hp)
  refine wide_volume_from_same_good_tags hk hm hmK hP hH hWH boxPow
    (wideFactorialCost k m+4*pp+hp+fibPow+4*pp+d) ap seedPow
    G.phases G.good G.a₀ G.a₀_pos G.a₀_finite G.good_area
    X (fun _ => T.Bstar) (fun _ => C) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hCard
  · intro i
    change MeasurableSet ((A i).pointFactor T hD (hFib i)).originalWindow
    rw [hData i |>.2.2.1]
    exact G.window_measurable
  · intro _
    change 0≤P^pp
    positivity
  · intro i p hp'
    change p∈((A i).pointFactor T hD (hFib i)).S at hp'
    rw [(hData i).1] at hp'
    change _≤T.Bstar
    exact hp'.1.2.2.2.2.1
  · intro i J g₀
    change subgroupHaar _ (orbitCosetWindow _ ((A i).pointFactor T hD (hFib i)).originalWindow J g₀ false)≤C
    rw [(hData i).2.2.1]
    exact G.haar_cap J g₀
  · have hC := originalGood_subset_wideTagIncidence_images (rowIndex .null hm (by omega : m+1≤k))
      G.good (fun i => (A i).domain T hD) T.candidate T.window hCover
    exact hC
  · intro i
    change volume ((A i).pointFactor T hD (hFib i)).outputBox≤_
    rw [(hData i).2.1]
    exact hBox i
  · intro i
    change ENNReal.ofReal (4*(k.factorial:ℝ)^4*T.Bstar^4)*C *
      (((A i).pointFactor T hD (hFib i)).multiplicity:ℝ≥0∞) *
      ENNReal.ofReal ((A i).pointFactor T hD (hFib i)).lowerJacobian⁻¹ ≤ _
    rw [(hData i).2.2.2.2.1,(hData i).2.2.2.2.2]
    exact wide_tag_prefactor_bound hP hH₀ T.η_pos T.δ_pos (by change 0≤P^pp; positivity)
      le_rfl le_rfl le_rfl le_rfl hN
  · intro i
    change ((A i).pointFactor T hD (hFib i)).candidateArea≤_
    rw [(hData i).2.2.2.1]
    exact G.area_ratio

end PaperI.WideRibbon
