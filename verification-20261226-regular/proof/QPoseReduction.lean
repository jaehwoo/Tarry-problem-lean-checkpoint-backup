import QVolumeDef
import QPoseVolume
import QAtlas

/-! II520. Restrict each chart to the bounded angular cube, transfer the
same six rows, cancel the normalized density and sum over one fixed atlas. -/
noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular MeasureTheory Set

def patchSlice (U : rotationGroup3) (S : Set Pose) : Set Six :=
  (patchPose U ⁻¹' S) ∩ ((Prod.snd ∘ splitSix) ⁻¹' openCube)

theorem measurable_patchSlice (U : rotationGroup3) {S : Set Pose} (hs : MeasurableSet S) :
    MeasurableSet (patchSlice U S) :=
  ((patchPose_embedding measurableEmbedding_rot U).measurable hs).inter
    ((measurable_snd.comp splitSix.measurable) isOpen_cube.measurableSet)

/-- One and the same finite collection of slices covers every target set. -/
theorem pose_slice_cover :
    ∃ T : Finset rotationGroup3, 0 < T.card ∧
      ∀ S : Set Pose, S ⊆ ⋃ U ∈ T, patchPose U '' patchSlice U S := by
  obtain ⟨T,hT⟩ := finite_cover
  obtain ⟨V,hV,_⟩ := hT 1
  refine ⟨T,Finset.card_pos.mpr ⟨V,hV⟩,fun S p hp => ?_⟩
  obtain ⟨U,hU,w,hw,he⟩ := hT p.2
  let a := splitSix.symm (p.1,w)
  have h : patchPose U a = p := by
    change turn U (splitSix (splitSix.symm (p.1,w))) = p
    rw [splitSix.apply_symm_apply]
    exact Prod.ext rfl he.symm
  refine mem_iUnion₂.mpr ⟨U,hU,a,⟨?_,?_⟩,h⟩
  · change patchPose U a ∈ S
    rw [h]
    exact hp
  · change (splitSix (splitSix.symm (p.1,w))).2 ∈ openCube
    rw [splitSix.apply_symm_apply]
    exact hw

/-- In each patch the density multiplying its volume is also present in
the lower Jacobian bound. All comparisons are made in extended reals. -/
theorem cancel_patch_density (E : Sides) {C L V₀ κ : ℝ} (hc : 0 < C) (hk : 0 < κ) :
    ENNReal.ofReal (C * density E) * ENNReal.ofReal (L*V₀/(κ*(density E*(1/2)))) =
    ENNReal.ofReal (2*C*L*V₀/κ) := by
  have hd := density_pos E
  rw [← ENNReal.ofReal_mul (mul_pos hc hd).le]
  apply congrArg ENNReal.ofReal
  field_simp
  ring

/-- The transfer at a prescribed set of six rows. This is instantiated by
the actual chart derivative, with a single reference jet for all parameters. -/
def PatchMinorTransfer : Prop :=
  ∀ (P : Vec → ℝ) (A : Frame) (F G : Jet) (E : Sides) (U : rotationGroup3) (a : Six),
    Realizes P A F → Realizes P (frame E (patchPose U a)) G →
    (∀ i, |ux a i| ≤ 1) → ∀ rows : Fin 6 ↪ Out,
      patchState F A E U a = aug G (tensor (patchPose U a).1)
        (tensor fun ij => rotationMatrix (patchPose U a).2 ij.1 ij.2) ∧
      |((fixedJacobian E.e (shapeRatios E) G (patchPose U a).2).submatrix rows id).det| *
        (density E * (1/2)) ≤ |LinearMap.det
          (fderiv ℝ (fun b : Six => fun i : Fin 6 => patchState F A E U b (rows i)) a).toLinearMap|

theorem projected_volume_reduction
    (mass : ∃ C : ℝ, 0 < C ∧ ∀ (E : Sides) (U : rotationGroup3) (s : Set Six),
      MeasurableSet s → mu E (patchPose U '' s) ≤ ENNReal.ofReal (C * density E) * volume s)
    (transfer : PatchMinorTransfer) (hv : PatchVolume) : ProjectedVolume := by
  obtain ⟨C,hC,hm⟩ := mass
  obtain ⟨L,hL,hv⟩ := hv
  obtain ⟨T,hT,hcov⟩ := pose_slice_cover
  refine ⟨(T.card : ℝ)*(2*C*L),by positivity,fun E P S w V₀ κ ho hw hV hk hbox good => ?_⟩
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs,measure_empty]
    exact zero_le _
  obtain ⟨p,hp⟩ := hs
  obtain ⟨F,hf,_⟩ := good p hp
  have hd := density_pos E
  have hpart (U : rotationGroup3) :
      mu E (patchPose U '' patchSlice U S) ≤ ENNReal.ofReal (2*C*L*V₀/κ) := by
    have ht := measurable_patchSlice U ho.measurableSet
    refine (hm E U _ ht).trans ?_
    rw [← cancel_patch_density E hC hk]
    apply mul_le_mul_left'
    apply hv F (frame E p) E U _ w V₀ _ ht hw hV (by positivity) hbox
    intro a ha
    have ha' : ∀ i, |ux a i| < 1 := ha.2
    obtain ⟨G,hg,hg',rows,hrows⟩ := good (patchPose U a) ha.1
    obtain ⟨he,hr⟩ := transfer P _ F G E U a hf hg (fun i => (ha' i).le) rows
    refine ⟨fun j => ?_,rows,(mul_le_mul_of_nonneg_right hrows (by positivity :
      0 ≤ density E * (1/2))).trans hr⟩
    rw [he]
    exact hg' j
  refine (measure_mono (μ := mu E) (hcov S)).trans ?_
  refine (measure_biUnion_finset_le T _).trans ((Finset.sum_le_sum fun U _ => hpart U).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (T.card : ℝ))]
  apply congrArg ENNReal.ofReal
  ring

#print axioms measurable_patchSlice
#print axioms pose_slice_cover
#print axioms cancel_patch_density
#print axioms projected_volume_reduction
