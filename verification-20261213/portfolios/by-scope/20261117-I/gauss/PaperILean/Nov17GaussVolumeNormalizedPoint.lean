import PaperILean.OriginalGaussLiftRootRegularity
import PaperILean.Nov17GaussVolumeSlice

/-! The exact selected strip endpoint has the four raw rows used in the
Gauss incidence, for every original normal order. -/

noncomputable section
namespace PaperI.GaussVolume

open Filter Set GaussAtlas OrderMSlice OrderMIncidence StrongAtlasActualConstantColumn
open scoped Topology ContDiff

theorem gauss_selected_endpoint_normalized {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (F : CoefficientSpace k) (a w : OriginalGaussPlane)
    (hReg : w∈originalGaussRegularRootSet F (m-1) (a 0) (a 1))
    (hκ : gaussRootNormalPivot F (m-1) a w≠0)
    (hr : gaussRootFirstCurvature F (m-1) a w≠0) :
    let g := originalGaussLiftFrame (n:=m-1) F a w
    let J := originalUpperCoefficientPullback F g
    RegularGraph .gauss m J ∧ (∀ j : Fin 4, J (rowIndex .gauss hm hk j)=0) := by
  intro g J
  have hQ : originalGaussParameterEquations F (m-1) (a,w)=0 := by
    rw [originalGaussParameterEquations_apply]
    ext i
    fin_cases i
    · exact hReg.1
    · exact hReg.2.1
  obtain ⟨_,c,hc0,hc,hroot,hcy,hcyy⟩ := originalGauss_rational_actual_regular_root F a w hQ hκ hr
  let Y : OriginalGaussPlane → ℝ := fun _ => w 1
  let v : OriginalGaussPlane := ![Y a,a 1]
  have hκc : originalNormalPhase F ((m-1)+1) (originalNormalLift c v)≠0 := by
    simpa only [originalNormalLift,v,Y,hc0,gaussRootNormalPivot,gaussRootPhysicalPoint] using hκ
  have hgc : g = originalGaussFrameField c Y a := by
    have h := originalGaussLiftFrame_eq F c Y a (hc.of_le (by decide : (2:WithTop ℕ∞)≤∞)) hroot hκc
    have hw : (![c v,Y a] : Fin 2→ℝ)=w := by
      ext i
      fin_cases i
      · exact hc0
      · rfl
    rwa [show c ![Y a,a 1]=c v from rfl,hw] at h
  let b := originalGaussGraphPullback g c
  have hbase : originalGaussGraphBaseChange g 0=v := by
    rw [hgc]
    exact originalGaussFrameField_base_zero c Y a
  have hb : ContDiffAt ℝ 2 b 0 :=
    originalGaussGraphPullback_contDiffAt g c 0 2
      (hbase.symm ▸ hc.of_le (by decide : (2:WithTop ℕ∞)≤∞))
  have hb0 : b 0=0 := by
    change originalGaussGraphPullback g c 0=0
    rw [hgc]
    exact originalGaussFrameField_pullback_value_zero c Y a
  have hbRoot : ∀ᶠ q in 𝓝 (0:OriginalGaussPlane), originalNormalPhase J (m-1) (originalNormalLift b q)=0 := by
    dsimp [J,b]
    rw [hgc]
    exact originalGaussFrameField_normal_root_germ F c Y a (m-1) (by omega) hroot
  have hJκ : originalNormalPhase J m 0≠0 := by
    dsimp [J]
    rw [hgc,originalGaussFrameField_normal_at_origin F c Y a m (by omega)]
    simpa only [show m-1+1=m by omega] using hκc
  have hc₂ : ContDiffAt ℝ 2 c v := hc.of_le (by decide : (2:WithTop ℕ∞)≤∞)
  have hc₁ : DifferentiableAt ℝ c v := hc₂.differentiableAt (by norm_num)
  have hbY : originalGaussCy b 0=0 := by
    rw [show b=originalGaussGraphPullback g c from rfl,
      originalGaussGraphPullback_Cy c g 0 (hbase.symm ▸ hc₁),hbase,hcy,hgc]
    change a 0-a 0=0
    ring
  have hbZ : originalGaussCz b 0=0 := by
    rw [show b=originalGaussGraphPullback g c from rfl,
      originalGaussGraphPullback_Cz c g 0 (hbase.symm ▸ hc₁),hbase,hcy]
    rw [hgc]
    change (originalGaussFrameField c Y a) 3*a 0+originalGaussCz c v-
      (originalGaussCz c v+(originalGaussFrameField c Y a) 3*a 0)=0
    ring
  have hcR : originalGaussR c v≠0 := hcyy.symm ▸ hr
  have hbR : originalGaussR b 0=originalGaussR c v := by
    rw [show b=originalGaussGraphPullback g c from rfl,
      originalGaussGraphPullback_R c g 0 (hbase.symm ▸ hc₂),hbase]
  have hbS : originalGaussS b 0=0 := by
    rw [show b=originalGaussGraphPullback g c from rfl,
      originalGaussGraphPullback_S c g 0 (hbase.symm ▸ hc₂),hbase,hgc]
    change (-originalGaussS c v/originalGaussR c v)*originalGaussR c v+originalGaussS c v=0
    field_simp [hcR]
  have hbD : fderiv ℝ b 0=0 := by
    ext u
    have hu : u=u 0 • (![1,0]:OriginalGaussPlane)+u 1 • (![0,1]:OriginalGaussPlane) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hu]
    rw [map_add,map_smul,map_smul]
    change u 0*originalGaussCy b 0+u 1*originalGaussCz b 0=0
    simp [hbY,hbZ]
  have hy : (![1,0]:OriginalGaussPlane)=Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [Pi.single_apply]
  have hz : (![0,1]:OriginalGaussPlane)=Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [Pi.single_apply]
  have hcurv : curvature .gauss b=originalGaussR b 0 := by
    change PhysicalGaussPivot.graphYY b=(fderiv ℝ (fun q => (fderiv ℝ b q) ![1,0]) 0) ![1,0]
    rw [originalGauss_partial_fderiv _ _ _ _ hb,hy]
    rfl
  have hFour : physicalFourJet b=0 := by
    ext i
    fin_cases i
    · exact hb0
    · simp [physicalFourJet,hbD]
    · simp [physicalFourJet,hbD]
    · have h := (originalGauss_mixed_partials b 0 hb).trans hbS
      unfold originalGaussCz at h
      rw [originalGauss_partial_fderiv _ _ _ _ hb,hy,hz] at h
      exact h
  refine ⟨⟨b,hb.continuousAt,hb0,hbD,?_,hJκ,by rw [hcurv,hbR]; exact hcR⟩,?_⟩
  · exact hbRoot
  · apply (physicalGaussSlice_iff_disintegration_rows hm hk J).mp
    rw [physicalGaussSlice_mem,show normalValue k (stoppedAtlasCoefficients k J) (m-1)=
      originalNormalPhase J (m-1) by funext q; exact stoppedAtlasCoefficients_normal _ _ _]
    rw [← physicalFourJet_lift_at_normalized hb (originalNormalPhase_contDiff J (m-1) 2).contDiffAt hFour]
    have hConst : (originalNormalPhase J (m-1)∘originalNormalLift b) =ᶠ[𝓝 (0:OriginalGaussPlane)]
        fun _ => 0 := hbRoot
    rw [physicalFourJet_germ hConst]
    ext i
    fin_cases i <;> simp [physicalFourJet,fderiv_const]

end PaperI.GaussVolume
