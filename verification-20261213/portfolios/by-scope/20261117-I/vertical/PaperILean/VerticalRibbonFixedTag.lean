import PaperILean.VerticalRibbonOutputChange
import PaperILean.OriginalWideRibbonTagPointInputs

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set MeasureTheory Matrix MvPolynomial OrderMIncidence OrderMSlice
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity StrongAtlas
open NormalFibers (FrameSpace)
open NullSlice WideRibbon
open scoped Topology ENNReal Matrix

def verticalRestoredPointFactor {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+1≤k} (hD : 6≤D)
    (X : CoefficientPointSheet k m .null hm hk)
    (U : Set (FreeCoordinates (rowIndex .null hm hk))) (V : Set (CoefficientSpace k))
    (raw : CoefficientSpace k → CoefficientSpace k)
    (j : GraphRows w D ↪ MonomialIndex k)
    (A : Matrix (GraphRows w D) (GraphRows w D) ℝ) (hA : A.det=1)
    (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm hk)))
    (δ η : ℝ) (N : ℕ) (hδ : 0 < δ) (hη : 0 < η)
    (hUmeas : MeasurableSet U) (hBmeas : MeasurableSet B)
    (hU : ∀ p ∈ X.S, p.1.1 ∈ U)
    (hImage : nullSlicedOutput hm hk
      (splitCoefficients (rowIndex .null hm hk) ∘ verticalOutputChange hD (rowIndex .null hm hk) j A ∘ raw) '' U ⊆ B)
    (hV : ∀ u ∈ U, zeroNormal (rowIndex .null hm hk) u ∈ V)
    (hSmooth : ∀ u ∈ U, ContDiffAt ℝ 1 raw (zeroNormal (rowIndex .null hm hk) u))
    (hΓ : ∀ u ∈ U, ContDiffAt ℝ (2*D+1 : ℕ) Γ (zeroNormal (rowIndex .null hm hk) u,0))
    (hRows : ∀ F, ContDiffAt ℝ (2*D : ℕ) (fun v => Γ (F,v)) 0 →
      ∀ a : GraphRows w D, restoreVerticalLowerRow a = true →
        (A *ᵥ fun t => raw F (j t)) a = spatialTaylorCoeff a.val.val.2.2 a.val.val.2.1 (fun v => Γ (F,v)))
    (hΓ0 : ∀ u ∈ U, Γ (zeroNormal (rowIndex .null hm hk) u,0) = 0)
    (hRoot : ∀ u ∈ U, ∀ᶠ p in 𝓝 (zeroNormal (rowIndex .null hm hk) u,0),
      originalNormalPhase p.1 (m-1) ![Γ p,p.2 0,p.2 1] = 0)
    (hκ : ∀ u ∈ U, η ≤ |originalNormalPhase (zeroNormal (rowIndex .null hm hk) u) m 0|)
    (hDet : ∀ u ∈ U, δ ≤ |(fderiv ℝ raw (zeroNormal (rowIndex .null hm hk) u)).det|)
    (hFiber : ∀ y, (V ∩ raw ⁻¹' {y}).encard ≤ N) :
    PointFactorInputs k m .null hm hk := by
  let r := rowIndex .null hm hk
  let L := verticalOutputChange hD r j A
  let T := splitCoefficients r ∘ L ∘ raw
  have hL := verticalOutputChange_abs_det hD r j A hA
  have hL' : L.det ≠ 0 := fun h => by
    change |L.det| = 1 at hL
    rw [h,abs_zero] at hL
    exact zero_ne_one hL
  let LEquiv := L.toContinuousLinearEquivOfDetNeZero hL'
  refine pointFactorOfRestoredGraph X U V T Γ B δ η N hδ hη hUmeas hBmeas hU hImage hV
    ?_ ?_ ?_ hΓ0 hRoot hκ ?_ ?_
  · intro u hu
    exact (splitCoefficients r).contDiff.contDiffAt.comp _ (L.contDiff.contDiffAt.comp _ (hSmooth u hu))
  · intro u hu
    have hNear : ∀ᶠ F in 𝓝 (zeroNormal r u), ContDiffAt ℝ (2*D+1 : ℕ) Γ (F,0) :=
      (continuousAt_id.prodMk continuousAt_const) ((hΓ u hu).eventually (ENat.natCast_ne_coe_top (2*D+1)))
    filter_upwards [hNear] with F hF
    have hs : ContDiffAt ℝ (2*D : ℕ) (fun v => Γ (F,v)) 0 :=
      (hF.of_le (by exact_mod_cast (Nat.le_succ (2*D)))).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    exact verticalOutputChange_four_rows hD r j A Γ F (raw F)
      (hs.of_le (by exact_mod_cast (show 2≤2*D by omega))) (hRows F hs)
  · intro u hu
    exact (hΓ u hu).of_le (by exact_mod_cast (show 3 ≤ 2*D+1 by omega))
  · intro u hu
    have hAbs := split_output_abs_det r L hL raw u ((hSmooth u hu).differentiableAt le_rfl)
    exact (hDet u hu).trans_eq hAbs.symm
  · exact fixedOutput_fiber_le raw (splitCoefficients r ∘ L)
      ((splitCoefficients r).injective.comp LEquiv.injective) V N hFiber

def verticalTagSlicedOutput {k m D : ℕ} {w : Bool} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows w D ↪ MonomialIndex k)
    (A : Matrix (GraphRows w D) (GraphRows w D) ℝ) :
    FreeCoordinates (rowIndex .null hm hk) → FreeCoordinates (rowIndex .null hm hk) :=
  nullSlicedOutput hm hk
    (splitCoefficients (rowIndex .null hm hk) ∘ verticalOutputChange hD (rowIndex .null hm hk) j A ∘ raw)

private theorem verticalTagSlicedOutput_continuousOn {k m D : ℕ} {w : Bool}
    (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows w D ↪ MonomialIndex k)
    (A : Matrix (GraphRows w D) (GraphRows w D) ℝ) (Γ : CoefficientSpace k × Tangent → ℝ) :
    ContinuousOn (verticalTagSlicedOutput hm hk hD raw j A)
      (tagSmoothData (rowIndex .null hm hk) m (2*D+1) raw Γ) := by
  intro u hu
  let r := rowIndex .null hm hk
  let F := zeroNormal r u
  have hY : ContinuousAt (raw ∘ zeroNormal r) u :=
    hu.1.continuousAt.comp (zeroNormal r).continuous.continuousAt
  have hQ := (splitCoefficients r).continuous.continuousAt.comp
    ((verticalOutputChange hD r j A).continuous.continuousAt.comp hY)
  exact hQ.fst.continuousWithinAt

private theorem regularGraph_of_tag {k m D : ℕ} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm hk)))
    (output : FreeCoordinates (rowIndex .null hm hk) → FreeCoordinates (rowIndex .null hm hk))
    {η δ Bstar : ℝ} (hη : 0<η)
    (u : FreeCoordinates (rowIndex .null hm hk))
    (hu : u∈tagPositiveDetDomain (rowIndex .null hm hk) m (2*D+1) raw Γ B output η δ Bstar) :
    RegularGraph .null m (zeroNormal _ u) := by
  let F := zeroNormal (rowIndex .null hm hk) u
  let c := fun v : Tangent => Γ (F,v)
  have hΓ : ContDiffAt ℝ 3 Γ (F,0) :=
    hu.1.2.1.of_le (by exact_mod_cast (show 3≤2*D+1 by omega))
  have hκ : originalNormalPhase F m 0≠0 := fun he => by
    have hh := hu.2.2.1
    change η≤|originalNormalPhase F m 0| at hh
    rw [he,abs_zero] at hh
    exact (not_le.mpr hη) hh
  obtain ⟨hc,hcD,_⟩ := widePhysical_flat_graph hm hk Γ u hΓ hu.2.1 hu.1.2.2 hκ
  have hC : Tendsto (fun v : Tangent => (F,v)) (𝓝 0) (𝓝 (F,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hEq : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0 :=
    hC.eventually hu.1.2.2
  have hCurv := curvatureAt_eq_graph .null hm F c hc.continuousAt hu.2.1 hcD.fderiv hEq hκ
  have hMb : curvatureAt .null m F≠0 :=
    div_ne_zero (neg_ne_zero.mpr hu.2.2.2.2.2.2) hκ
  exact ⟨c,hc.continuousAt,hu.2.1,hcD.fderiv,hEq,hκ,hCurv ▸ hMb⟩

/-- Assemble either complete parent slice using its actual coefficient-domain
tests. The box inclusion has no separate image hypothesis. -/
def actualVerticalFixedTag {k m D : ℕ} {w : Bool} (hm : 2≤m) (hk : m+2≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (Γ : CoefficientSpace k × Tangent → ℝ)
    (j : GraphRows w D ↪ MonomialIndex k)
    (A : Matrix (GraphRows w D) (GraphRows w D) ℝ) (hAdet : A.det=1)
    (B : Set (FreeCoordinates (rowIndex .null hm (by omega)))) (hB : MeasurableSet B)
    (candidate : Set Center) (hC : MeasurableSet candidate) (candidateArea : ℝ≥0∞) (hArea : volume candidate≤candidateArea)
    (window : Set (CoefficientSpace k)) (hWin : MeasurableSet window)
    (η δ Bstar : ℝ) (hη : 0<η) (hδ : 0<δ)
    (Nfib : ℕ)
    (hRows : ∀ F, ContDiffAt ℝ (2*D : ℕ) (fun v => Γ (F,v)) 0 →
      ∀ a : GraphRows w D, restoreVerticalLowerRow a = true →
        (A *ᵥ fun t => raw F (j t)) a = spatialTaylorCoeff a.val.val.2.2 a.val.val.2.1 (fun v => Γ (F,v)))
    (hFib : let r := rowIndex .null hm (by omega : m+1≤k)
      let U := tagPositiveDetDomain r m (2*D+1) raw Γ B (verticalTagSlicedOutput hm (by omega) hD raw j A) η δ Bstar
      ∀ y, (((zeroNormal r) '' U) ∩ raw ⁻¹' {y}).encard≤Nfib) :
    PointFactorInputs k m .null hm (by omega) := by
  let hp : m+1≤k := by omega
  let r := rowIndex .null hm hp
  let output := verticalTagSlicedOutput hm hp hD raw j A
  let U := tagPositiveDetDomain r m (2*D+1) raw Γ B output η δ Bstar
  have hU : MeasurableSet U := tagPositiveDetDomain_measurable r m _ raw Γ B output η δ Bstar hB
    (wide_normal_value_at_zero_continuous (by omega) hk) (wide_raw_mixed_continuous hm hp)
    (verticalTagSlicedOutput_continuousOn hm hp hD raw j A Γ)
  let X : CoefficientPointSheet k m .null hm hp :=
    wideTagPointSheet U hU candidate hC window hWin candidateArea hArea
      (regularGraph_of_tag hm hp hD raw Γ B output hη)
  exact verticalRestoredPointFactor hD X U ((zeroNormal r) '' U) raw j A hAdet Γ B δ η Nfib hδ hη hU hB
    (fun _ hp => hp.1) (by rintro _ ⟨u,hu,rfl⟩; exact hu.2.2.2.2.2.1)
    (fun u hu => ⟨u,hu,rfl⟩) (fun _ hu => hu.1.1) (fun _ hu => hu.1.2.1) hRows
    (fun _ hu => hu.2.1) (fun _ hu => hu.1.2.2) (fun _ hu => hu.2.2.1)
    (fun _ hu => hu.2.2.2.1) hFib

end PaperI.VerticalRibbon
