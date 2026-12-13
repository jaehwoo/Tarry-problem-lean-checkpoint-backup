import PaperILean.OriginalWideRibbonTagDomain

/-! Make the actual square physical slice for one fixed atlas tag. The
normalized coefficient set is the measured cut, and its Haar envelope uses
the single original candidate region. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set MeasureTheory Matrix OrderMSlice OrderMIncidence NullSlice MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology ENNReal Matrix

def tagSlicedOutput {k m D : ℕ} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (P : SeedPolynomial) :
    FreeCoordinates (rowIndex .null hm hk) → FreeCoordinates (rowIndex .null hm hk) :=
  nullSlicedOutput hm hk
    (splitCoefficients (rowIndex .null hm hk) ∘ wideOutputChange hD (rowIndex .null hm hk) j P ∘ raw)

private theorem tagSlicedOutput_continuousOn {k m D : ℕ}
    (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (P : SeedPolynomial) (Γ : CoefficientSpace k × Tangent → ℝ) :
    ContinuousOn (tagSlicedOutput hm hk hD raw j P)
      (tagSmoothData (rowIndex .null hm hk) m (2*D+1) raw Γ) := by
  intro u hu
  let r := rowIndex .null hm hk
  let F := zeroNormal r u
  have hY : ContinuousAt (raw ∘ zeroNormal r) u :=
    hu.1.continuousAt.comp (zeroNormal r).continuous.continuousAt
  have hQ := (splitCoefficients r).continuous.continuousAt.comp
    ((wideOutputChange hD r j P).continuous.continuousAt.comp hY)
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

/-- Assemble the full parent slice using its actual coefficient-domain
tests. The box inclusion has no separate image hypothesis. -/
def actualWideFixedTag {k m D : ℕ} (hm : 2≤m) (hk : m+2≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (Γ : CoefficientSpace k × Tangent → ℝ)
    (j : GraphRows false D ↪ MonomialIndex k) (P : SeedPolynomial) (hP : coeff 0 P=0)
    (B : Set (FreeCoordinates (rowIndex .null hm (by omega)))) (hB : MeasurableSet B)
    (candidate : Set Center) (hC : MeasurableSet candidate) (A : ℝ≥0∞) (hA : volume candidate≤A)
    (window : Set (CoefficientSpace k)) (hWin : MeasurableSet window)
    (η δ Bstar : ℝ) (hη : 0<η) (hδ : 0<δ)
    (Nfib : ℕ)
    (hRows : ∀ F a, raw F (j a) =
      graphTaylorReadout ((fun v => Γ (F,v)) ∘ shearCoordinates P) a)
    (hFib : let r := rowIndex .null hm (by omega : m+1≤k)
      let U := tagPositiveDetDomain r m (2*D+1) raw Γ B (tagSlicedOutput hm (by omega) hD raw j P) η δ Bstar
      ∀ y, (((zeroNormal r) '' U) ∩ raw ⁻¹' {y}).encard≤Nfib) :
    PointFactorInputs k m .null hm (by omega) := by
  let hp : m+1≤k := by omega
  let r := rowIndex .null hm hp
  let output := tagSlicedOutput hm hp hD raw j P
  let U := tagPositiveDetDomain r m (2*D+1) raw Γ B output η δ Bstar
  have hU : MeasurableSet U := tagPositiveDetDomain_measurable r m _ raw Γ B output η δ Bstar hB
    (wide_normal_value_at_zero_continuous (by omega) hk) (wide_raw_mixed_continuous hm hp)
    (tagSlicedOutput_continuousOn hm hp hD raw j P Γ)
  let X : CoefficientPointSheet k m .null hm hp :=
    wideTagPointSheet U hU candidate hC window hWin A hA
      (regularGraph_of_tag hm hp hD raw Γ B output hη)
  exact wideRestoredPointFactor hD X U ((zeroNormal r) '' U) raw j P hP Γ B δ η Nfib hδ hη hU hB
    (fun _ hp => hp.1) (by rintro _ ⟨u,hu,rfl⟩; exact hu.2.2.2.2.2.1)
    (fun u hu => ⟨u,hu,rfl⟩) (fun _ hu => hu.1.1) (fun _ hu => hu.1.2.1) hRows
    (fun _ hu => hu.2.1) (fun _ hu => hu.1.2.2) (fun _ hu => hu.2.2.1)
    (fun _ hu => hu.2.2.2.1) hFib

end PaperI.WideRibbon
