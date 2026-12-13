import PaperILean.Nov18CommonRibbonNative
import PaperILean.Nov18RibbonScaleTransfer

noncomputable section
namespace PaperI.CommonTail.OriginalRibbonPhase
open Set Filter MeasureTheory CommonNullAssignment WideRibbon ModerateCorridor CorridorBands
open VerticalRibbon OrderMIncidence PaperII.EndpointRangesWhole PaperII.QuarticConnection
open scoped Topology ContDiff Matrix ENNReal
private abbrev Plane := BoundedCharacteristic.Plane

variable {ι : Type} [DecidableEq ι] {k m : ℕ} {F : CoefficientSpace k}
    {anchor : Fin 6 → ℝ} {P : ℝ} {e ratePow comparePow fmtSize fmtDegree u pp sp : ℕ}
    (X : OriginalRibbonPhase (ι:=ι) m F anchor P e ratePow comparePow fmtSize fmtDegree u pp sp)

theorem vertical_point {nPow : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (hP : 2≤P) (hVertical : X.width≤X.height) (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (q : Plane) (hq : q∈X.Q.certificate.prepared.goodParam) (hΓ : ContDiffAt ℝ ∞ X.Γ q.1) :
    let p := ModerateCorridor.point X.Γ q
    let g := fixedEndpointFrame anchor X.c X.d p
    let J := originalUpperCoefficientPullback F anchor
    let c := originalGaussGraphPullback anchor (fun v : Fin 2→ℝ => X.c (v 0,v 1))
    let Γ := fixedFrameRibbonSeed anchor X.Γ
    X.physicalPoint q = ![g 4,g 5] ∧
      (∀ i, originalUpperCoefficientPullback J g (OrderMSlice.rowIndex .null hm hk i)=0) ∧
      (endpointHaarPair g).2∈verticalCandidateWindow P X.height 0 ratePow comparePow ∧
      VerticalEndpointData m (originalUpperCoefficientPullback J g) (originalGaussGraphPullback g c)
        (centeredSeed Γ g) P X.aperture X.height (P^e*(X.height/X.aperture))
          (e+(u+max nPow (ratePow+2))+e) pp sp := by
  let p := ModerateCorridor.point X.Γ q
  let g := endpointFrame X.c X.d p
  let rg := fixedEndpointFrame anchor X.c X.d p
  let c := fun v : Fin 2→ℝ => X.c (v 0,v 1)
  have hP₀ : 0<P := by linarith
  have hA := X.aperture_bounds hP
  have hGs := X.Q.certificate.prepared.goodParam_subset hq
  rw [X.Q.certificate.actual_patch] at hGs
  have hMem : p ∈ ribbon X.Γ X.Q.a X.Q.b (X.Q.cR*X.Q.w) := ⟨q,hGs,rfl⟩
  have hp : p∈X.E := X.Q.certificate.original.in_outer hMem
  have hR : (endpointHaarPair rg).2∈verticalCandidateWindow P X.height 0 ratePow comparePow := by
    have hC := (X.Q.certificate.original.vertical hVertical).2.1 X.index X.index_mem
    rw [X.index_frame] at hC
    have hx := hC (Set.mem_image_of_mem _ hMem)
    exact ⟨fixedEndpointProjection anchor X.c X.d p,by
      simpa only [pow_zero,mul_one] using hx,by rw [endpointHaarPair_center]; rfl⟩
  have hNear : ∀ᶠ z in 𝓝 p, z∈X.E := X.sheet.openE.mem_nhds hp
  have hr : ∀ᶠ z in 𝓝 p, originalNormalPhase F (m-1) ![X.c z,z.1,z.2]=0 :=
    hNear.mono (fun u hu => X.sheet.root u hu)
  have hc : ContDiffAt ℝ ∞ X.c p := X.sheet.smooth.contDiffAt (X.sheet.openE.mem_nhds hp)
  have hκ : originalNormalPhase F m ![X.c p,p.1,p.2]≠0 :=
    abs_pos.mp ((inv_pos.mpr (pow_pos hP₀ _)).trans_le (X.sheet.pivot_lower p hp))
  have hrows := wide_physical_rows_actual_tangent hm hk F X.c X.d p (hc.of_le (by decide)) hr hκ (X.sheet.null p hp)
  have hS := X.Q.certificate.seed_tall hVertical q hq
  have hHigher (j : ℕ) (hj : 2≤j) (hjk : j≤k) := hS.1 j hj (by omega)
  have hPrep := prepared_vertical_widths_positive_aperture F _ X.Q.certificate hP X.unit.1 hA.1 X.unit.2
    X.sheet.openE X.sheet.smooth X.U_nonneg X.Cyy_nonneg X.U_bound X.Cyy_bound hBudget
    X.Q.longitudinal_eq rfl hA.2.2 q hq hΓ g
    (by change X.Γ q.1+q.2=q.2+X.Γ q.1; exact add_comm _ _) rfl rfl hS.2 rfl hHigher
  dsimp only at hPrep
  have hSeed (J : ℕ) (hJ : J≤2*(k-m+2)) (i : SeedOrder J) :
      |iteratedDeriv (derivativeOrder i) (centeredSeed X.Γ g) 0| * X.height^derivativeOrder i ≤
        (P^e*(X.height/X.aperture))*X.aperture*X.height^countOrder i := by
    apply vertical_seed_weights hA.1 (zero_lt_one.trans_le X.unit.2) X.Γ g hΓ _ _ i
    · exact hS.2
    · intro j hj hjJ
      exact hS.1 j hj (by omega)
  have hEnd := vertical_original_tangent_endpoint hm F X.c X.d p X.Γ _ pp sp hc hr
    (X.sheet.null p hp) (X.sheet.pivot_lower p hp) (X.sheet.pivot_upper p hp) (X.sheet.coeff p hp)
    (X.sheet.curvature_upper p hp) (X.sheet.mixed_lower p hp) hPrep hSeed
  have hF := originalUpperCoefficientPullback_relative F anchor g
  have hC := chosen_fixed_graph_pullback_relative anchor g c
  have hΓ' := chosen_fixed_seed_relative anchor g X.Γ
  have hRg : rg=originalUpperRelativeFrame anchor g := endpoint_fixed_relative _ _ _ _
  have hF₁ : originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) rg =
      originalUpperCoefficientPullback F g := by simpa only [hRg] using hF
  have hC₁ : originalGaussGraphPullback rg (originalGaussGraphPullback anchor c) =
      widePreparedGraph g X.c := by simpa only [hRg] using hC
  have hΓ₁ : centeredSeed (fixedFrameRibbonSeed anchor X.Γ) rg=centeredSeed X.Γ g := by
    simpa only [hRg] using hΓ'
  dsimp only
  change _ ∧ (∀ i, originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) rg _=0) ∧
    (endpointHaarPair rg).2∈_ ∧ VerticalEndpointData _ (originalUpperCoefficientPullback
      (originalUpperCoefficientPullback F anchor) rg) (originalGaussGraphPullback rg
        (originalGaussGraphPullback anchor c)) (centeredSeed (fixedFrameRibbonSeed anchor X.Γ) rg)
      _ _ _ _ _ _ _
  rw [hF₁,hC₁,hΓ₁]
  exact ⟨rfl,hrows,hR,hEnd⟩



theorem aperture_comparable {W L : ℝ} (hP : 2≤P) (hW : 1≤W) (hL : 1≤L)
    (hwbin : W≤X.width ∧ X.width≤2*W) (hHbin : L≤X.height ∧ X.height≤2*L) :
    ComparableRibbonScales (P^(e+1)) X.aperture X.height W L := by
  have hp : 1≤P := by linarith
  have hW0 := zero_lt_one.trans_le hW
  have hL0 := zero_lt_one.trans_le hL
  obtain ⟨ha,haw,hwa⟩ := X.aperture_bounds hP
  have h1 : 1≤P^(e+1) := one_le_pow₀ hp
  have h2 : 2≤P^(e+1) := hP.trans (by simpa only [pow_one] using
    (pow_le_pow_right₀ hp (by omega : 1≤e+1)))
  refine ⟨h1,ha,zero_lt_one.trans_le X.unit.2,hW0,hL0,?_,?_,?_,?_⟩
  · exact (haw.trans hwbin.2).trans (mul_le_mul_of_nonneg_right h2 hW0.le)
  · exact hHbin.2.trans (mul_le_mul_of_nonneg_right h2 hL0.le)
  · exact (hwbin.1.trans hwa).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp (by omega : e≤e+1)) ha.le)
  · exact hHbin.1.trans (le_mul_of_one_le_left (zero_le_one.trans X.unit.2) h1)

end PaperI.CommonTail.OriginalRibbonPhase
