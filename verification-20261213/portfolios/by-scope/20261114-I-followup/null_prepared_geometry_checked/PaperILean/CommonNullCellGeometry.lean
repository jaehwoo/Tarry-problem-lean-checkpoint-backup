import PaperILean.CommonNullBandScaleBox
import PaperILean.CommonNullFluxPreparation
import PaperILean.ModerateCorridorJointFields

/-! The actual projected heights and connectedness of every nonempty
I1113 cell, including the horizontal arc and singleton. -/

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps

noncomputable section

theorem graph_arc_heights {a b : ℝ} {Γ : ℝ → ℝ} : heights (graphArc a b Γ) = Ioo a b := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro hz
    exact ⟨(Γ z,z),⟨hz,rfl⟩,rfl⟩

theorem graph_corridor_heights {a b : ℝ} {l r : ℝ → ℝ}
    (hf : ∀ z ∈ Ioo a b, l z < r z) : heights (graphCorridor a b l r) = Ioo a b := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro hz
    have h := hf z hz
    exact ⟨((l z+r z)/2,z),⟨hz,⟨by linarith,by linarith⟩⟩,rfl⟩

theorem horizontal_arc_heights {z l r : ℝ} (hlr : l < r) : heights (horizontalArc z l r) = {z} := by
  ext t
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro ht
    have he : t = z := ht
    subst t
    exact ⟨((l+r)/2,z),⟨rfl,⟨by linarith,by linarith⟩⟩,rfl⟩

theorem horizontal_arc_short {z l r τ : ℝ} (hlr : l < r) (hτ : 0 < τ) :
    heightSpan (horizontalArc z l r) < τ := by
  simpa only [heightSpan,horizontal_arc_heights hlr,csSup_singleton,csInf_singleton,sub_self] using hτ

theorem singleton_short (p : Plane) {τ : ℝ} (hτ : 0 < τ) : heightSpan {p} < τ := by
  simpa only [heightSpan,heights,image_singleton,csSup_singleton,csInf_singleton,sub_self] using hτ

theorem actual_graph_arc_connect {a b : ℝ} {Γ : ℝ → ℝ} (hab : a < b)
    (hΓ : ContinuousOn Γ (Ioo a b)) : IsConnected (graphArc a b Γ) := by
  have he : graphArc a b Γ = (fun z : ℝ => (Γ z,z)) '' Ioo a b := by
    ext q
    constructor
    · rintro ⟨hq,h⟩
      exact ⟨q.2,hq,Prod.ext h.symm rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,rfl⟩
  rw [he]
  exact (isConnected_Ioo hab).image _ (hΓ.prodMk continuous_id.continuousOn)

theorem actual_horizontal_arc_connect {z l r : ℝ} (hlr : l < r) :
    IsConnected (horizontalArc z l r) := by
  rw [horizontalArc_eq_image]
  have h : Continuous (corridorEnd z l) := (continuous_const.add continuous_id).prodMk continuous_const
  exact (isConnected_Ioo (sub_pos.mpr hlr)).image _ h.continuousOn

theorem actual_corridor_connect {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b)
    (hl : ContinuousOn l (Ioo a b)) (hr : ContinuousOn r (Ioo a b))
    (hw : ∀ z ∈ Ioo a b, l z < r z) : IsConnected (graphCorridor a b l r) := by
  rw [graphCorridor_eq_image hw]
  have hmaps : MapsTo Prod.snd (Ioo (0 : ℝ) 1 ×ˢ Ioo a b) (Ioo a b) := fun _ h => h.2
  have hX : ContinuousOn (graphCorridorInterpolation l r) (Ioo (0 : ℝ) 1 ×ˢ Ioo a b) :=
    (((continuousOn_const.sub continuous_fst.continuousOn).mul
      (hl.comp continuous_snd.continuousOn hmaps)).add
      (continuous_fst.continuousOn.mul (hr.comp continuous_snd.continuousOn hmaps))).prodMk
       continuous_snd.continuousOn
  exact ((isConnected_Ioo zero_lt_one).prod (isConnected_Ioo hab)).image _ hX

theorem certified_nonempty_connected {C E : Set Plane} {d : Plane → ℝ} {ws c CP τ T U : ℝ}
    (h : CertificateCellShape C E d ws c CP τ T U) (hne : C.Nonempty) : IsConnected C := by
  rcases h with h | ⟨q,rfl⟩ | ⟨z,l,r,hlr,rfl,_⟩ | ⟨a,b,Γ,k,hab,rfl,ha,_,_,_⟩ | ⟨W,hl,hr⟩
  · exact (hne.ne_empty h).elim
  · exact isConnected_singleton
  · exact actual_horizontal_arc_connect hlr
  · exact actual_graph_arc_connect hab ha.continuousOn
  · rw [W.represented]
    exact actual_corridor_connect W.geometry.hab hl.continuousOn hr.continuousOn W.geometry.sides_lt

theorem graph_arc_height_span {a b : ℝ} {Γ : ℝ → ℝ} (hab : a < b) :
    heightSpan (graphArc a b Γ) = b-a := by
  rw [heightSpan,graph_arc_heights,csSup_Ioo hab,csInf_Ioo hab]

theorem graph_corridor_height_span {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b)
    (hlt : ∀ z ∈ Ioo a b, l z < r z) : heightSpan (graphCorridor a b l r) = b-a := by
  rw [heightSpan,graph_corridor_heights hlt,csSup_Ioo hab,csInf_Ioo hab]

theorem actual_arc_residual_integrable {a b T : ℝ} {Γ : ℝ → ℝ} {E : Set Plane} {d : Plane → ℝ}
    (hab : a < b) (hΓ : AnalyticOnNhd ℝ Γ (Ioo a b)) (hsgn : OneDerivativeSign Γ (Ioo a b))
    (hB : ∀ z ∈ Ioo a b, |Γ z| ≤ T) (hd : ContinuousOn d E)
    (hOuter : closure (graphArc a b Γ) ⊆ E) :
    IntervalIntegrable (fun z => deriv Γ z-d (Γ z,z)) volume a b := by
  obtain ⟨G⟩ := analyticClosedSide hab hΓ hsgn hB
  have hg (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt G.extend (deriv G.extend z) z :=
    (G.derivative z hz).deriv.symm ▸ G.derivative z hz
  have hI := intervalIntegrable_deriv_of_one_sign hab.le G.continuous hg G.sign
  have hMap (z : ℝ) (hz : z ∈ Icc a b) : (G.extend z,z) ∈ E := by
    apply hOuter
    have hCont := G.continuous.prodMk continuous_id.continuousOn
    have hm : MapsTo (fun y => (G.extend y,y)) (Ioo a b) (graphArc a b Γ) := fun z hz => ⟨hz,G.agrees hz⟩
    have hcl := hm.closure_of_continuousOn (by rwa [closure_Ioo hab.ne])
    exact hcl (by rwa [closure_Ioo hab.ne])
  have hCont := hd.comp (G.continuous.prodMk continuous_id.continuousOn) hMap
  have hId : IntervalIntegrable (fun z => d (G.extend z,z)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab.le])
  have hGood := hI.sub hId
  rw [intervalIntegrable_iff] at hGood ⊢
  apply hGood.congr
  change ∀ᵐ z ∂volume.restrict (uIoc a b),
    deriv G.extend z - d (G.extend z,z) = deriv Γ z - d (Γ z,z)
  rw [uIoc_of_le hab.le,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun z hz => by rw [(G.derivative z hz).deriv,G.agrees hz]

theorem reach_mono_set {U V : Set Plane} {d : Plane → ℝ} {p q : Plane} {C : ℝ}
    (hUV : U ⊆ V) (h : IntrinsicReach U d p q C) : IntrinsicReach V d p q C := by
  obtain ⟨t,ht,γ,hγ,hp,hq,hmap,hL⟩ := h
  exact ⟨t,ht,γ,hγ,hp,hq,fun _ h => hUV (hmap h),hL⟩

end

end PaperI.CommonNullAssignment
