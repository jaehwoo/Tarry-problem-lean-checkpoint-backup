import PaperILean.CommonNullRibbonPrepared

/-! The long low-residual seed is widened within its original boxes.
The fixed width is a parameter of one algebraic graph format. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.ShortProjectionCaps
open PaperII.EndpointRangesWhole
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def fixedWidthSide {σ : Type} (M : SideGraph σ) (sign : ℝ) : SideGraph (σ ⊕ Unit) :=
  {q | Sum.elim (Sum.elim (fun i => q (Sum.inl (Sum.inl (Sum.inl i))))
          (fun _ : Unit => q (Sum.inl (Sum.inr ()))))
        (fun _ : Unit => q (Sum.inr ())-sign*q (Sum.inl (Sum.inl (Sum.inr ())))) ∈ M}

theorem fixedWidthSide_definable {σ : Type} [Finite σ] {M : SideGraph σ} (hM : RD M) (sign : ℝ) :
    RD (fixedWidthSide M sign) := by
  let Q : ((σ ⊕ Unit) ⊕ Unit) → MvPolynomial ((((σ ⊕ Unit) ⊕ Unit) ⊕ Unit)) ℝ :=
    Sum.elim (Sum.elim (fun i => X (Sum.inl (Sum.inl (Sum.inl i))))
      (fun _ => X (Sum.inl (Sum.inr ()))))
      (fun _ => X (Sum.inr ())-C sign*X (Sum.inl (Sum.inl (Sum.inr ()))))
  convert definable_polynomial_pullback hM Q using 1
  ext q
  unfold fixedWidthSide
  simp only [mem_setOf_eq]
  have he : (fun i => eval q (Q i)) =
      Sum.elim (Sum.elim (fun i => q (Sum.inl (Sum.inl (Sum.inl i))))
          (fun _ : Unit => q (Sum.inl (Sum.inr ()))))
        (fun _ : Unit => q (Sum.inr ())-sign*q (Sum.inl (Sum.inl (Sum.inr ())))) := by
    funext i
    rcases i with (i | i) | i <;> simp [Q]
  rw [he]

theorem fixedWidthSide_readout {σ : Type} {M : SideGraph σ} {p : σ → ℝ}
    {Γ : ℝ → ℝ} {a b w : ℝ} (hM : SideReadout M p Γ a b) (sign : ℝ) :
    SideReadout (fixedWidthSide M sign) (Sum.elim p (fun _ => w)) (fun z => Γ z+sign*w) a b := by
  intro z hz y
  change Sum.elim (Sum.elim p (fun _ => z)) (fun _ => y-sign*w)∈M ↔ y=Γ z+sign*w
  rw [hM z hz]
  exact sub_eq_iff_eq_add

theorem narrow_cell_data_from_original_boxes {P τ δ M w a b cR T : ℝ}
    {scalePow ratePow widthPow Cf : ℕ} {A E : Set Plane} {Γ : ℝ → ℝ} {d v : Plane → ℝ}
    {frame : Plane → Fin 6 → ℝ} (hP : 2≤P) (hτ : P^scalePow≤τ) (hLong : τ≤b-a)
    (hw : τ/P^scalePow≤w) (hWidth : w≤τ) (hM : w+2≤M) (hδ : δ≤1)
    (hcR : 0<cR) (hcR₁ : cR≤1/4) (hcRInv : cR⁻¹≤P^widthPow)
    (hT : 2≤T) (hSize : ∀ p∈E, |p.1|+|p.2|+|d p|≤T)
    (hΓ : ContinuousOn Γ (Icc a b)) (hΓ' : ∀ z∈Ioo a b,DifferentiableAt ℝ Γ z)
    (hAlpha : ∀ z∈Ioo a b,|transverseResidual Γ d z|≤1)
    (hSlope : ContinuousOn d E) (hSeed : ∀ z∈Icc a b,(Γ z,z)∈A)
    (box : ∀ p∈A,CertifiedBox P δ M ratePow Cf E d v frame p) :
    let C := graphCorridor a b (narrowLeft Γ w) (narrowRight Γ w)
    CellData P τ a b w (1/2) cR T scalePow ratePow widthPow
      (narrowLeft Γ w) (narrowRight Γ w) C E d ∧ w≤b-a := by
  dsimp only
  let U := P^scalePow
  have hP₁ : 1≤P := by linarith
  have hU : 1≤U := one_le_pow₀ hP₁
  have hU₀ : 0<U := by linarith
  have hτ₀ : 0<τ := hU₀.trans_le hτ
  have hab : a<b := by linarith
  have hw₀ : 0<w := (div_pos hτ₀ hU₀).trans_le hw
  have hMid := midpoint_of_narrow_sides Γ w
  have hOuter := narrow_expanded_core hab hw₀ hM hΓ hSeed box
  have hBound : ∀ p∈graphCorridor a b (narrowLeft Γ w) (narrowRight Γ w),
      p∈E ∧ ContDiffAt ℝ 1 d p ∧ |uRate d p|≤P^ratePow ∧ |vRate d p|≤P^ratePow := by
    intro p hp
    obtain ⟨hpE,_,hr,hu,hv⟩ := hOuter p (subset_closure hp)
    exact ⟨hpE,hr,hu.trans (mul_le_of_le_one_right (by positivity) hδ),hv⟩
  have hComp : (1/2:ℝ)≤U*w/τ := by
    have h := (div_le_iff₀ hU₀).1 hw
    exact (by norm_num : (1/2:ℝ)≤1).trans ((one_le_div hτ₀).2 (by linarith))
  refine ⟨⟨hP,hτ,hw,(div_le_self hτ₀.le hU).trans hLong,hComp,
    hcR,hcR₁,hcRInv,hT,Subset.rfl,fun p hp => (hOuter p hp).2.1,
    (hΓ.sub continuousOn_const).mono Ioo_subset_Icc_self,
    (hΓ.add continuousOn_const).mono Ioo_subset_Icc_self,?_,
    fun p hp => hSize p (hBound p hp).1,hSlope,
    fun p hp => (hBound p hp).2.1.differentiableAt (by simp),
    fun p hp => (hBound p hp).2.2.1,fun p hp => (hBound p hp).2.2.2,?_,?_⟩,hWidth.trans hLong⟩
  · intro z _
    rw [width_of_narrow_sides]
    exact ⟨le_rfl,by linarith⟩
  · rw [hMid]
    exact hΓ'
  · intro z hz
    simp only [corridorResidual,hMid,show (2:ℝ)*(1/2)=1 by norm_num]
    exact hAlpha z hz

def NullPatch.asVertical {d v : Plane → ℝ} : NullPatch d v → NullPatch d v
  | .moderateRibbon Γ a b w => .verticalRibbon Γ a b w
  | c => c

theorem NullPatch.asVertical_region {d v : Plane → ℝ} (p : NullPatch d v) :
    p.asVertical.region=p.region := by cases p <;> rfl

theorem NullPatch.asVertical_domain {d v : Plane → ℝ} (p : NullPatch d v) :
    p.asVertical.paramDomain=p.paramDomain := by cases p <;> rfl

theorem NullPatch.asVertical_evalAt {d v : Plane → ℝ} (p : NullPatch d v) :
    p.asVertical.evalAt=p.evalAt := by cases p <;> rfl

def PreparedPhysicalPatch.asVertical {κ : Type} [Fintype κ] {d v : Plane → ℝ}
    {N e : ℕ} {P : ℝ} {E : Set Plane} {retained : Plane → Prop} {X : NullScale}
    {F : κ → Plane → ℝ} {B : κ → ℝ}
    (Q : PreparedPhysicalPatch d v N P e E retained X F B) :
    PreparedPhysicalPatch d v N P e E retained X F B :=
  { Q with
    patch := Q.patch.asVertical
    inside := by rw [NullPatch.asVertical_region]; exact Q.inside
    admissible := by rw [NullPatch.asVertical_region]; exact Q.admissible
    goodParam_subset := by rw [NullPatch.asVertical_domain]; exact Q.goodParam_subset
    goodPhysical_eq := by rw [NullPatch.asVertical_evalAt]; exact Q.goodPhysical_eq
    goodPhysical_subset := by rw [NullPatch.asVertical_region]; exact Q.goodPhysical_subset
    scalar_jets := by rw [NullPatch.asVertical_evalAt]; exact Q.scalar_jets }

/-- With the actual enlarged sides and the prescribed scalar list in the
fixed-width ribbon coordinates, the whole long-vertical ribbon branch
inherits a single good set, original fixed frames and original labels. -/
theorem prepare_original_narrow_certificate
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) {σ ι κ : Type} [Finite σ] [DecidableEq ι] [Fintype κ]
    (N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow : ℕ)
    (M : SideGraph σ) (hM : RD M) (F : κ → Set (((σ ⊕ Unit) ⊕ Fin 3) → ℝ))
    (hF : ∀ i,RD (F i)) :
    ∃ e : ℕ, ∀ {P τ a b w cP T Λ : ℝ} {Γ : ℝ → ℝ} {E : Set Plane}
      {c d v : Plane → ℝ} {retained : Plane → Prop},
      let l := narrowLeft Γ w
      let r := narrowRight Γ w
      let C := graphCorridor a b l r
      CellData P τ a b w (1/2) cP T scalePow ratePow widthPow l r C E d →
      w≤b-a → ∀ (p : σ → ℝ), SideReadout M p Γ a b → (∀ q∈E,retained q) →
      ∀ (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ),
      (∀ i∈labels,rep i∈C) →
      (∀ i∈labels,∀ j,|fixedEndpointFrame (fixed i) c d (rep i) j|≤P^comparePow) →
      BandModelNeighborhoods labels rep (originalAffineHomogeneousMatrix ∘ fixed) E d P radiusPow areaPow framePow →
      OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow →
      ∀ (f : κ → Plane → ℝ) (B : κ → ℝ), (∀ i,0≤B i) →
      (∀ i,GoodStrips.RealizesOn (F i) (Sum.elim p (fun _ => w)) (f i ∘ point Γ) (ribbonParams a b (cP*w))) →
      (∀ u v', Ioo u v' ⊆ Ioo a b → AnalyticOnNhd ℝ Γ (Ioo u v') →
        ∀ i,ContDiffOn ℝ ∞ (f i ∘ point Γ) (ribbonParams u v' (cP*w))) →
      (∀ i q, q∈ribbonParams a b (cP*w) → |f i (point Γ q)|≤B i) →
      ∃ J : JointRibbonCertificate P Λ (P^(max ratePow comparePow)) e N (a:=a) (b:=b) (w:=w)
        (h:=1/2) (cP:=cP) l r E C c d v retained labels rep fixed f B,
        J.prepared.asVertical.patch = .verticalRibbon Γ a b (cP*w) ∧
        (∀ q∈J.prepared.asVertical.goodParam,
          (∀ j : ℕ,2≤j → j≤N+1 → |iteratedDeriv j Γ q.1|≤P^e*(b-a)^(3-(j:ℤ))) ∧
          |deriv Γ q.1-d (point Γ q)|≤P^e*(b-a)) := by
  obtain ⟨e,hr⟩ := prepare_original_moderate_certificate hDD hCell hHardt hQE hNash hPiece (ι:=ι)
    N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow
    (fixedWidthSide M (-1)) (fixedWidthSide M 1) (fixedWidthSide_definable hM _) (fixedWidthSide_definable hM _) F hF
  refine ⟨e,?_⟩
  intro P τ a b w cP T Λ Γ E c d v retained
  dsimp only
  intro X hTall p hp hRetain labels rep fixed hMem hCmp hModel hPack f B hB hF' hSmooth hAmp
  have hL : SideReadout (fixedWidthSide M (-1)) (Sum.elim p (fun _ => w)) (narrowLeft Γ w) a b := by
    simpa only [narrowLeft,neg_one_mul,sub_eq_add_neg] using fixedWidthSide_readout hp (-1)
  have hR : SideReadout (fixedWidthSide M 1) (Sum.elim p (fun _ => w)) (narrowRight Γ w) a b := by
    simpa only [narrowRight,one_mul] using fixedWidthSide_readout hp 1
  have hΓ := midpoint_of_narrow_sides Γ w
  obtain ⟨J⟩ := hr X _ hL hR hRetain labels rep fixed hMem hCmp hModel hPack f B hB
    (by simpa only [hΓ] using hF') (by simpa only [hΓ] using hSmooth) (by simpa only [hΓ] using hAmp)
  refine ⟨J,?_,?_⟩
  · change J.prepared.patch.asVertical = _
    rw [J.actual_patch,hΓ]
    rfl
  · simpa only [hΓ] using J.seed_tall hTall

end

end PaperI.CommonNullAssignment
