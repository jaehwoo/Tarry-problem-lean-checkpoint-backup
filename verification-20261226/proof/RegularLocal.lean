import ThinGaussBands
import PaperILean.OriginalFullParentCoreAssembly
import PaperILean.OriginalNormalGraphSmooth

/-! Local uniqueness of the lift on the original null-frame equations.
The normal pivot selects the centre. At a common centre any difference
of tangent Z-vectors is a multiple of Y. The sign of the mixed second
form distinguishes the two possible null directions. -/
noncomputable section
namespace PaperI.Horizontal
open FullParentCore Set Filter Topology

variable {k n : ℕ} {F : CoefficientSpace k} {g h : Fin 6 → ℝ}

private theorem vertical_vanish {D : PhysicalSpace →L[ℝ] ℝ}
    (hx : D ![1,0,0] ≠ 0) {w : PhysicalSpace} (hw : D w = 0)
    (hy : w 1 = 0) (hz : w 2 = 0) : w = 0 := by
  have he : w = w 0 • (![1,0,0] : PhysicalSpace) := by
    ext i
    fin_cases i <;> simp [hy,hz]
  rw [he,map_smul,smul_eq_mul] at hw
  have h0 := (mul_eq_zero.mp hw).resolve_right hx
  exact he.trans (by rw [h0,zero_smul])

private theorem null_slope {H : PhysicalSpace →L[ℝ] PhysicalSpace →L[ℝ] ℝ}
    (hs : ∀ u v, H u v = H v u) {Y Z W : PhysicalSpace} {d : ℝ}
    (hz : H Z Z = 0) (hw : H W W = 0) (hd : Z - W = d • Y)
    (hm : H Z Y + H W Y ≠ 0) : Z = W := by
  have he : H (Z-W) Z + H W (Z-W) = 0 := by
    rw [map_sub,ContinuousLinearMap.sub_apply,map_sub,hz,hw]
    abel
  rw [hd,map_smul,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,
    smul_eq_mul,hs Y Z,← mul_add] at he
  have h0 := (mul_eq_zero.mp he).resolve_right hm
  exact sub_eq_zero.mp (hd.trans (by rw [h0,zero_smul]))

private theorem continuous_center : Continuous frameCenter := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 2
  · exact continuous_apply 4
  · exact continuous_apply 5

private theorem continuous_y : Continuous frameY := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const
  · exact continuous_const

private theorem continuous_z : Continuous frameZ := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 3
  · exact continuous_const

private theorem continuous_mixed (F : CoefficientSpace k) (n : ℕ) :
    Continuous (fun g => normalSecondForm F n (frameCenter g) (frameZ g) (frameY g)) := by
  simp only [normalSecondForm_eq_fderiv]
  have hd := (originalNormalPhase_contDiff F n 2).fderiv_right (m:=1) (by norm_num)
  exact (((hd.continuous_fderiv le_rfl).comp continuous_center).clm_apply
    continuous_z).clm_apply continuous_y

/-- At the same centre two different regular null directions must have
opposite mixed derivatives. -/
theorem eq_of_same_center (hg : originalNullFrameRows F n g)
    (hh : originalNullFrameRows F n h)
    (hc : frameCenter g = frameCenter h)
    (hx : originalNormalPhase F (n+1) (frameCenter g) ≠ 0)
    (hm : normalSecondForm F n (frameCenter g) (frameZ g) (frameY g) +
      normalSecondForm F n (frameCenter h) (frameZ h) (frameY h) ≠ 0) : g = h := by
  obtain ⟨_,gy,gz,gg⟩ := hg
  obtain ⟨_,hy,hz,hh'⟩ := hh
  rw [← originalNormalPhase_dx] at hx
  simp only [← hc,normalFirstForm_eq_fderiv] at gy gz hy hz
  simp only [← hc,normalSecondForm_eq_fderiv] at gg hh' hm
  have hey : frameY g = frameY h := by
    apply sub_eq_zero.mp
    apply vertical_vanish hx
    · rw [map_sub,gy,hy,sub_self]
    · simp [frameY]
    · simp [frameY]
  have hd : frameZ g - frameZ h = (g 3 - h 3) • frameY g := by
    apply sub_eq_zero.mp
    apply vertical_vanish hx
    · rw [map_sub,map_sub,map_smul,gz,hz,gy,smul_zero,sub_self,sub_self]
    · simp [frameZ,frameY]
    · simp [frameZ,frameY]
  rw [← hey] at hm
  have hs : IsSymmSndFDerivAt ℝ (originalNormalPhase F n) (frameCenter g) :=
    (originalNormalPhase_contDiff F n 2).contDiffAt.isSymmSndFDerivAt (by simp)
  have hez := null_slope hs.eq gg hh' hd hm
  ext i
  fin_cases i
  · exact congrFun hey 0
  · exact congrFun hez 0
  · exact congrFun hc 0
  · exact congrFun hez 1
  · exact congrFun hc 1
  · exact congrFun hc 2

private theorem local_centers (hr : originalNullFrameRows F n g)
    (hx : originalNormalPhase F (n+1) (frameCenter g) ≠ 0) :
    ∃ c : (Fin 2 → ℝ) → ℝ, ∀ᶠ f in 𝓝 g, originalNullFrameRows F n f →
      f 2 = c ![f 4,f 5] := by
  rw [← originalNormalPhase_dx] at hx
  obtain ⟨c,_,_,_,hc⟩ :=
    originalNormal_local_graph (originalNormalPhase F n) (g 2) ![g 4,g 5]
      (originalNormalPhase_contDiff F n 2).contDiffAt hr.1 hx
  refine ⟨c,?_⟩
  have he : ∀ᶠ u in 𝓝 (frameCenter g), originalNormalPhase F n u = 0 →
      u 0 = c ![u 1,u 2] := hc
  filter_upwards [(continuous_center.continuousAt (x:=g)).tendsto.eventually he] with f hf
  exact fun h => hf h.1

/-- Local injectivity on all nearby solutions of the original null-frame
equations. The proof also works at order zero. -/
theorem regular_local (_hn : 1 ≤ n) (hr : originalNullFrameRows F n g)
    (hx : originalNormalPhase F (n+1) (frameCenter g) ≠ 0)
    (hm : normalSecondForm F n (frameCenter g) (frameZ g) (frameY g) ≠ 0) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ g ∈ U ∧
      (U ∩ {f | originalNullFrameRows F n f}).InjOn tangentPoint := by
  obtain ⟨c,hc⟩ := local_centers hr hx
  let m := fun f => normalSecondForm F n (frameCenter f) (frameZ f) (frameY f)
  have hn' : ∀ᶠ f in 𝓝 g, originalNormalPhase F (n+1) (frameCenter f) ≠ 0 :=
    (isOpen_ne_fun ((originalNormalPhase_contDiff F (n+1) 1).continuous.comp continuous_center)
      continuous_const).mem_nhds hx
  have hm' : ∀ᶠ f in 𝓝 g, 0 < m g * m f :=
    (isOpen_lt continuous_const (continuous_const.mul (continuous_mixed F n))).mem_nhds
      (mul_self_pos.mpr hm)
  obtain ⟨U,hu,hU,hg⟩ := mem_nhds_iff.mp (hc.and (hn'.and hm'))
  refine ⟨U,hU,hg,?_⟩
  rintro f ⟨hf,hfr⟩ h ⟨hh,hhr⟩ he
  obtain ⟨hf₀,hf₁,hf₂⟩ := hu hf
  obtain ⟨hh₀,_,hh₂⟩ := hu hh
  have hy : f 4 = h 4 := congrArg Prod.fst he
  have hz : f 5 = h 5 := congrArg Prod.snd he
  apply eq_of_same_center hfr hhr _ hf₁
  · change m f + m h ≠ 0
    intro h0
    have hp := add_pos hf₂ hh₂
    rw [← mul_add,h0,mul_zero] at hp
    exact lt_irrefl _ hp
  · change ![f 2,f 4,f 5] = ![h 2,h 4,h 5]
    rw [hf₀ hfr,hh₀ hhr,hy,hz]

#print axioms eq_of_same_center
#print axioms regular_local
end PaperI.Horizontal
