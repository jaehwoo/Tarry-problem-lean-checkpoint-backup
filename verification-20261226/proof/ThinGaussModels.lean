import ThinGaussBuffer
import PaperILean.OriginalFullParentCoreAbsoluteFrames
import PaperILean.OriginalFullParentCoreCompletion

/-! Produce the colored box directly from the original conditioned
model result. No assumption of pointwise overlap agreement or of a
buffer for plane paths is needed. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric Filter BoundedCharacteristic
open scoped Topology Classical
variable {J K : Type} [TopologicalSpace K] [DiscreteTopology K]
    {k n : ℕ} {F : CoefficientSpace k} {g : Frame} {D : CoreModelDatum k}
    {H M δ Ca Cp τ a : ℝ} {q : PhysicalSpace} {C : PositiveFrame} {e : Fin 3 → ℝ}
    {b d : OriginalComplexNullParameters → ℂ}

theorem centered (hn : 1≤n) (hH : 1≤H) (hM : 0≤M)
    (hg : originalNullFrameRows F n g) (hD : D.conditioned n H)
    (hx : OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2
      D.r D.B D.gamma H (1+M) δ Ca Cp τ q C e a b d) :
    originalFrameModelChart g D.r D.B D.gamma b d (tangentPoint g) = g := by
  obtain ⟨hrγ,hr,hB,hγ,_⟩ := hD
  have hL : 1≤originalModelBoxNormalBound k n H (1+M) :=
    originalModelBoxPolynomialBound_one_le k (n+2) H _ hH
      (by unfold originalModelBoxOuterRadius; linarith)
  have hu := originalFrameModelChart_uniform_entry_absolute F g g hx hn hH (norm_nonneg g) hM
    hrγ hr hB hγ le_rfl hg
  dsimp only at hu
  exact (hu (by rw [dist_self]; unfold originalModelBoxNormalRadius originalModelBoxSlopeRadius; positivity)).2.symm

theorem model_continuous
    (hx : OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2
      D.r D.B D.gamma H (1+M) δ Ca Cp τ q C e a b d) :
    ContinuousOn (originalFrameModelChart g D.r D.B D.gamma b d)
      (carrier g D.gamma (20*(1+M))) := by
  have hb : AnalyticOnNhd ℂ b (ball 0 (20*(1+M))) := hx.normal_analytic_middle.mono
    (ball_subset_ball (by unfold originalModelBoxMiddleRadius; linarith))
  have hd : AnalyticOnNhd ℂ d (ball 0 (20*(1+M))) := by
    have hγt : AnalyticOnNhd ℂ (fun p : OriginalComplexNullParameters => (D.gamma : ℂ)*p.2)
        (ball 0 (20*(1+M))) := analyticOnNhd_const.mul analyticOnNhd_snd
    convert hx.analytic_slope.sub hγt using 1
    funext t
    simp only [Pi.sub_apply,originalModelBoxComplexD]
    ring
  exact originalFrameModelChart_continuousOn _ _ _ _ _ _ _ hb hd

theorem model_error (hH : 1≤H)
    (hx : OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2
      D.r D.B D.gamma H (1+M) δ Ca Cp τ q C e a b d) :
    ∀ w ∈ ball (0 : Plane) (20*(1+M)), |originalNullRealRestriction d w| ≤ 1 := by
  intro w hw
  have hw' : w ∈ ball (0 : Plane) (originalModelBoxMiddleRadius (1+M)) :=
    ball_subset_ball (by unfold originalModelBoxMiddleRadius; linarith) hw
  have he : originalNullRealEmbedding w ∈
      ball (0 : OriginalComplexNullParameters) (originalModelBoxMiddleRadius (1+M)) := by
    simpa only [mem_ball,dist_zero_right,originalNullRealEmbedding_norm] using hw'
  have hs := (hx.normal_slope_on_neighborhood _ he).2.2.2.2.2.2.1
  have hd := (hx.real_sheet_coframe_admissibility w (ball_subset_closedBall hw)).2.1
  rw [← Real.norm_eq_abs,← Complex.norm_real,hd]
  refine hs.le.trans ?_
  unfold originalModelBoxSlopeRadius
  exact (div_le_iff₀ (by positivity : 0 < 16*H^2)).mpr (by nlinarith)

theorem model_box (L : Horizontal J K) (hn : 1≤n) (hH : 1≤H) (hM : 0≤M)
    (hg : originalNullFrameRows F n g) (hD : D.conditioned n H)
    (hx : OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2
      D.r D.B D.gamma H (1+M) δ Ca Cp τ q C e a b d)
    (hreg : ∀ p, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
      originalFrameModelChart g D.r D.B D.gamma b d p ∈ L.regular) :
    ∃ X : Box L (20*(1+M)), X.anchor = g ∧ X.gamma = D.gamma ∧
      X.sectionAt = originalFrameModelChart g D.r D.B D.gamma b d ∧ X.localSlope := by
  refine ⟨⟨g,D.gamma,_,model_continuous hx,fun p hp => hreg p hp,
    fun p _ => originalFrameModelChart_base _ _ _ _ _ _ p,centered hn hH hM hg hD hx⟩,
    rfl,rfl,rfl,originalNullRealRestriction d,model_error hH hx,?_⟩
  intro p _
  exact originalFrameModelChart_slope _ _ _ _ _ _ p


#print axioms centered
#print axioms model_continuous
#print axioms model_error
#print axioms model_box
end PaperI.FullParentCore.Planar
end

/-! I906–927. Simultaneous planar buffers for the original lifted
witnesses. The index type need not be finite, and coincident centers
need not be identified. Keep the actual model and its derivative
information on the same box that is used for the buffer. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric BoundedCharacteristic
open scoped Classical

variable {J K ι : Type} [TopologicalSpace K] [DiscreteTopology K]
  {k n : ℕ} {F : CoefficientSpace k} {L : Horizontal J K}
  {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds}
  {H M δ Ca Cp τ a U V Y : ℝ} {g : ι → Frame}

/-- All coefficients, outer frame tests and rate controls refer to the
chosen model on the entire box. The rate control here uses model
coordinates, before the conversion to planar derivatives. -/
def Retained (F : CoefficientSpace k) (n : ℕ) (q : PhysicalSpace) (Q : PositiveFrame)
    (W : CoreOuterThresholds) (H M δ Ca Cp τ a U V Y : ℝ)
    (f : Frame) (Z : Box L (20*(1+M))) : Prop :=
  ∃ (A : CoreModelDatum k) (e : Fin 3 → ℝ) (b d : OriginalComplexNullParameters → ℂ),
    CoreOriginalInnerAt A F n H δ f ∧
    OriginalModelBoxResult (originalUpperCoefficientPullback F f) A.phase n 2
      A.r A.B A.gamma H (1+M) δ Ca Cp τ
      (originalModelBoxPhysicalCenter q Q f) (originalModelBoxPhysicalFrame Q f) e a b d ∧
    Z.gamma = A.gamma ∧ Z.sectionAt = originalFrameModelChart f A.r A.B A.gamma b d ∧
    ∀ p ∈ Z.domain, CoreOuterFrame F n q Q W H (Z.sectionAt p) ∧
      |Z.sectionAt p 3-f 3| ≤ U ∧ originalFrameRateControl f A.gamma d p V Y

structure Buffered (F : CoefficientSpace k) (n : ℕ) (q : PhysicalSpace) (Q : PositiveFrame)
    (W : CoreOuterThresholds) (H M δ Ca Cp τ a U V Y : ℝ)
    (g : ι → Frame) (Z : ι → Box L (20*(1+M))) : Prop where
  anchor : ∀ i, (Z i).anchor = g i
  model : ∀ i, Retained F n q Q W H M δ Ca Cp τ a U V Y (g i) (Z i)
  localBuffer : ∀ i, HasACBuffer (Z i).domain (slope Z (Z i).color) (tangentPoint (g i)) M
  outer_open : ∀ c, IsOpen (outer Z c)
  outer_frame : ∀ c, ∀ p ∈ outer Z c, CoreOuterFrame F n q Q W H (glued Z c p)
  core_buffer : ∀ c, ∀ p ∈ closure (core Z c),
    p ∈ outer Z c ∧ HasACBuffer (outer Z c) (slope Z c) p M
  covers : ∀ i, tangentPoint (g i) ∈ core Z (Z i).color ∧
    (Z i).domain ⊆ outer Z (Z i).color ∧ glued Z (Z i).color (tangentPoint (g i)) = g i

theorem model_family (L : Horizontal J K) (hn : 1 ≤ n) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hreg : ∀ f, CoreOuterFrame F n q Q W H f → f ∈ L.regular)
    (hbox : ∀ i, ∃ (A : CoreModelDatum k) (e : Fin 3 → ℝ) (b d : OriginalComplexNullParameters → ℂ),
        CoreOriginalInnerAt A F n H δ (g i) ∧
        OriginalModelBoxResult (originalUpperCoefficientPullback F (g i)) A.phase n 2
          A.r A.B A.gamma H (1+M) δ Ca Cp τ
          (originalModelBoxPhysicalCenter q Q (g i)) (originalModelBoxPhysicalFrame Q (g i)) e a b d ∧
        ∀ p, originalFrameModelParameters A.gamma (g i) p ∈ ball 0 (20*(1+M)) →
          let z := originalFrameModelChart (g i) A.r A.B A.gamma b d p
          CoreOuterFrame F n q Q W H z ∧ |z 3-g i 3| ≤ U ∧
            originalFrameRateControl (g i) A.gamma d p V Y) :
    ∃ Z : ι → Box L (20*(1+M)), Buffered F n q Q W H M δ Ca Cp τ a U V Y g Z := by
  have point (i : ι) : ∃ X : Box L (20*(1+M)), X.anchor = g i ∧ |X.gamma| ≤ H ∧
      X.localSlope ∧ Retained F n q Q W H M δ Ca Cp τ a U V Y (g i) X := by
    obtain ⟨A,e,b,d,hi,hx,ho⟩ := hbox i
    obtain ⟨X,ha,hγ,he,hs⟩ :=
      model_box L hn hH hM hi.1 hi.2.1 hx (fun p hp => hreg _ (ho p hp).1)
    refine ⟨X,ha,?_,hs,A,e,b,d,hi,hx,hγ,he,?_⟩
    · rw [hγ]
      exact hi.2.1.2.2.2.1
    intro p hp
    change p ∈ carrier X.anchor X.gamma (20*(1+M)) at hp
    rw [ha,hγ] at hp
    rw [he]
    exact ho p hp
  choose Z ha hγ hs hm using point
  have hR : 0 < 20*(1+M) := by linarith
  have ho (i : ι) : ∀ p ∈ (Z i).domain, CoreOuterFrame F n q Q W H ((Z i).sectionAt p) := by
    obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hm i
    exact fun p hp => (hh p hp).1
  have hT (i : ι) : |(Z i).anchor 3| ≤ max W.slope 0 := by
    have hw := ho i _ (center_mem _ _ hR)
    rw [(Z i).centered] at hw
    exact hw.2.1.trans (le_max_left _ _)
  refine ⟨Z,ha,hm,?_,outer_open Z,?_,?_,?_⟩
  · intro i
    rw [← ha i]
    exact center_buffer Z _ hM (by linarith) (i:=i) rfl (hs i)
  · rintro c p ⟨i,hi,hp⟩
    rw [on_box Z c hi hp]
    exact ho i p hp
  · exact fun c => closure_buffer Z c hM (by linarith) (le_max_right _ _)
      (zero_le_one.trans hH) hT hγ hs
  · intro i
    rw [← ha i]
    exact ⟨⟨i,rfl,rfl⟩,fun _ hp => ⟨i,rfl,hp⟩,glued_center Z _ hR (i:=i) rfl⟩

#print axioms Retained
#print axioms Buffered
#print axioms model_family
end PaperI.FullParentCore.Planar
