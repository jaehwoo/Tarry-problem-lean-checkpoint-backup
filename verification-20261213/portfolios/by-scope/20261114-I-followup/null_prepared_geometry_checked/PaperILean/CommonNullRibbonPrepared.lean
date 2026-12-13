import PaperILean.CommonNullCertificate

/-! Prepare the actual ribbon and the requested scalar list in one call
to the existing joint preparation theorem. Endpoint range bounds concern
the whole patch and are combined with this same physical good set. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory FirstOrder
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
open PaperI.Preparation PaperI.GoodStrips PaperII.EndpointRangesWhole
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

/-- This output concerns the actual ribbon with its physical good subset.
Flipping the branch tag for a narrow seed leaves all these data intact. -/
structure JointRibbonCertificate {ι κ : Type} [DecidableEq ι] [Fintype κ]
    (P Λ A : ℝ) (e N : ℕ) {a b w h cP : ℝ} (l r : ℝ → ℝ) (E core : Set Plane)
    (c d v : Plane → ℝ) (retained : Plane → Prop) (labels : Finset ι)
    (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ) (f : κ → Plane → ℝ) (B : κ → ℝ) where
  original : ModerateCertificate P e N A a b w h cP Λ l r core E c d labels rep fixed
  prepared : PreparedPhysicalPatch d v N P e E retained
    ⟨original.L,original.W,⟨original.p,rfl⟩,⟨original.q,rfl⟩,original.ordered.2⟩ f B
  actual_patch : prepared.patch = .moderateRibbon (corridorMid l r) a b (cP*w)
  seed_tall : w≤b-a → ∀ q∈prepared.goodParam,
    (∀ j : ℕ, 2≤j → j≤N+1 → |iteratedDeriv j (corridorMid l r) q.1| ≤ P^e*(b-a)^(3-(j:ℤ))) ∧
    |deriv (corridorMid l r) q.1-d (point (corridorMid l r) q)| ≤ P^e*(b-a)
  seed_wide : b-a≤w → ∀ q∈prepared.goodParam,
    (∀ j : ℕ, 2≤j → j≤N+1 → |iteratedDeriv j (corridorMid l r) q.1| ≤ P^e*wideSeedBound A w (b-a)*(b-a)^(1-(j:ℤ))) ∧
    |deriv (corridorMid l r) q.1-d (point (corridorMid l r) q)| ≤ P^e*w
  fixed_area : ∀ i∈labels,
    let G := physicalFixedProjection (fixed i) c d '' prepared.goodPhysical
    MeasurableSet G ∧ ENNReal.ofReal (cP*w*(b-a)) ≤ volume G

/-- The simultaneous scalar and seed comparisons of I1210 on a moderate
band. The supplied graphs describe the input scalar list in ribbon coords. -/
theorem prepare_original_moderate_certificate
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) {σ ι κ : Type} [Finite σ] [DecidableEq ι] [Fintype κ]
    (N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow : ℕ)
    (L R : SideGraph σ) (hL : RD L) (hR : RD R) (F : κ → Set ((σ ⊕ Fin 3) → ℝ))
    (hF : ∀ i,RD (F i)) :
    ∃ e : ℕ, ∀ {P τ a b w h cP T Λ : ℝ} {l r : ℝ → ℝ} {core E : Set Plane} {c d v : Plane → ℝ}
      {retained : Plane → Prop} (X : CellData P τ a b w h cP T scalePow ratePow widthPow l r core E d)
      (p : σ → ℝ), SideReadout L p l a b → SideReadout R p r a b →
      (∀ q∈E,retained q) →
      ∀ (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ),
      (∀ i∈labels,rep i∈graphCorridor a b l r) →
      (∀ i∈labels,∀ j,|fixedEndpointFrame (fixed i) c d (rep i) j|≤P^comparePow) →
      BandModelNeighborhoods labels rep (originalAffineHomogeneousMatrix ∘ fixed) E d P radiusPow areaPow framePow →
      ShortProjectionCaps.OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow →
      ∀ (f : κ → Plane → ℝ) (B : κ → ℝ), (∀ i,0≤B i) →
      (∀ i,RealizesOn (F i) p (f i ∘ point (corridorMid l r)) (ribbonParams a b (cP*w))) →
      (∀ u v', Ioo u v' ⊆ Ioo a b → AnalyticOnNhd ℝ (corridorMid l r) (Ioo u v') →
        ∀ i,ContDiffOn ℝ ∞ (f i ∘ point (corridorMid l r)) (ribbonParams u v' (cP*w))) →
      (∀ i q, q∈ribbonParams a b (cP*w) → |f i (point (corridorMid l r) q)|≤B i) →
      Nonempty (JointRibbonCertificate P Λ (P^(max ratePow comparePow)) e N (a:=a) (b:=b) (w:=w)
        (h:=h) (cP:=cP) l r E core c d v retained labels rep fixed f B) := by
  obtain ⟨k,hk⟩ := moderate_algebraic_corridors hDD hCell hHardt hQE hNash hPiece
    N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow L R hL hR
  obtain ⟨C,hC,hpre⟩ := prepare_cell_seed_with_scalar_list hDD hCell hHardt hQE hNash hPiece N L R hL hR F hF
  obtain ⟨q,hq⟩ := uniform_constant_le_power (max C (15*C))
  let e := k+q+ratePow+widthPow+4
  refine ⟨e,?_⟩
  intro P τ a b w h cP T Λ l r core E c d v retained X p hl hr hret labels rep fixed hrep hcmp model packing
    f B hB hGraph hSm hAmp
  obtain ⟨M⟩ := hk X p hl hr labels rep fixed hrep hcmp model packing
  obtain ⟨G,hGm,hGsub,hIM,hArea,hJet,hTall,hWide⟩ := hpre X p hl hr
    (fun i => f i ∘ point (corridorMid l r)) B hB hGraph hSm hAmp
  have hP : 1 ≤ P := by linarith [X.P_lower]
  have hp (n : ℕ) : 0 < P^n := pow_pos (by linarith) _
  have hPowers : P^k≤P^e ∧ P^ratePow≤P^e ∧ P^widthPow≤P^e :=
    ⟨pow_le_pow_right₀ hP (by dsimp [e]; omega),pow_le_pow_right₀ hP (by dsimp [e]; omega),
      pow_le_pow_right₀ hP (by dsimp [e]; omega)⟩
  have hCQ : C≤P^q ∧ 15*C≤P^q := ⟨(le_max_left _ _).trans (hq P X.P_lower),
    (le_max_right _ _).trans (hq P X.P_lower)⟩
  have hCr : 15*C*P^ratePow ≤ P^e := by
    calc
      _ ≤ P^q*P^ratePow := mul_le_mul_of_nonneg_right hCQ.2 (hp _).le
      _ = P^(q+ratePow) := (pow_add _ _ _).symm
      _ ≤ P^e := pow_le_pow_right₀ hP (by dsimp [e]; omega)
  have hC' : C≤P^e := hCQ.1.trans (pow_le_pow_right₀ hP (by dsimp [e]; omega))
  have h3 : 3*P^ratePow≤P^e := by linarith [mul_le_mul_of_nonneg_right (show (3:ℝ)≤15*C by linarith) (hp ratePow).le]
  let I : Set Plane := ModerateCorridor.point (corridorMid l r) '' G
  let Sc : NullScale := ⟨M.L,M.W,⟨M.p,rfl⟩,⟨M.q,rfl⟩,M.ordered.2⟩
  let patch : NullPatch d v := .moderateRibbon (corridorMid l r) a b (cP*w)
  obtain ⟨hw,hH,_,_⟩ := X.unit_scales
  have hw₀ : 0 < w := by linarith
  have hH₀ : 0 < b-a := by linarith
  have hWidth : 0 < cP*w := mul_pos X.ribbon_width_pos hw₀
  have hGood : I⊆patch.region := image_mono hGsub
  have hFin : volume I ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono hGood)
    change volume (ribbon (corridorMid l r) a b (cP*w)) ≠ ⊤
    rw [M.area]
    exact ENNReal.ofReal_ne_top
  have hGoodArea : cP*w*(b-a)≤volume.real I := (ENNReal.ofReal_le_iff_le_toReal hFin).1 hArea
  have hSc : (P^e)⁻¹*Sc.S≤cP*w*(b-a) := by
    have h₁ : (P^e)⁻¹≤cP := (inv_le_comm₀ (hp _) X.ribbon_width_pos).mpr
      (X.ribbon_inverse.trans hPowers.2.2)
    have hS : Sc.S≤w*(b-a) := M.assigned_area.1
    calc
      _ ≤ cP*(w*(b-a)) := mul_le_mul h₁ hS (zero_le_one.trans Sc.S_one) X.ribbon_width_pos.le
      _ = _ := by ring
  -- The earlier fixed-frame range certificate is valid on the whole patch.
  -- Only its common preparation subset is replaced by the new joint subset.
  let hM : ModerateCertificate P e N (P^(max ratePow comparePow)) a b w h cP Λ l r core E c d labels rep fixed := by
    refine { M with
      area_comparison := ⟨?_,M.area_comparison.2⟩
      label_count := ?_
      path := ?_
      discrepancy := ?_
      vertical := ?_
      wide := ?_ }
    · exact (mul_le_mul_of_nonneg_right (inv_anti₀ (hp k) hPowers.1) (by positivity)).trans M.area_comparison.1
    · exact M.label_count.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPowers.1 packing.nonnegative) (by positivity))
    · intro i hi x hx
      exact (M.path i hi x hx).mono (mul_le_mul_of_nonneg_right hPowers.1 (by positivity))
    · intro x hx
      exact (M.discrepancy x hx).trans (mul_le_mul_of_nonneg_right hPowers.1 hw₀.le)
    · intro hh
      obtain ⟨hJ,hE,hP⟩ := M.vertical hh
      refine ⟨fun x hx => ⟨?_,?_⟩,hE,hP.trans ?_⟩
      · intro j hj hj'
        exact ((hJ x hx).1 j hj hj').trans (mul_le_mul_of_nonneg_right hPowers.1 (by positivity))
      · exact ((hJ x hx).2).trans (mul_le_mul_of_nonneg_right hPowers.1 hH₀.le)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowers.1 (sq_nonneg _)) (by positivity)
    · intro hh
      obtain ⟨hD,hJ,hE,hP⟩ := M.wide hh
      refine ⟨hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowers.1 hw₀.le) hH₀.le),
        fun x hx => ⟨?_,?_⟩,hE,hP.trans (mul_le_mul_of_nonneg_right hPowers.1 (sq_nonneg _))⟩
      · intro j hj hj'
        exact ((hJ x hx).1 j hj hj').trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPowers.1 (by unfold wideSeedBound; positivity)) (by positivity))
      · exact ((hJ x hx).2).trans (mul_le_mul_of_nonneg_right hPowers.1 hw₀.le)
  let prep : PreparedPhysicalPatch d v N P e E retained Sc f B :=
    ⟨patch,M.in_outer,fun x hx => hret _ (M.in_outer hx),G,hGm,hGsub,I,rfl,hIM,hGood,hSc.trans hGoodArea,
      b-a,2*(cP*w),hH₀,by linarith,fun x hx i j k hj => (hJet x hx i j k hj).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (hB i)) (by positivity))⟩
  refine ⟨⟨hM,prep,rfl,?_,?_,?_⟩⟩
  · intro ht x hx
    obtain ⟨hJ,hD⟩ := hTall ht x hx
    exact ⟨fun j hj hj' => (hJ j hj hj').trans (mul_le_mul_of_nonneg_right hCr (by positivity)),
      hD.trans (mul_le_mul_of_nonneg_right h3 hH₀.le)⟩
  · intro ht x hx
    obtain ⟨hJ,hD⟩ := hWide ht x hx
    have hWideBound : wideSeedBound (P^ratePow) w (b-a) ≤ wideSeedBound (P^(max ratePow comparePow)) w (b-a) := by
      unfold wideSeedBound
      gcongr
      · exact hP
      · exact le_max_left ..
    exact ⟨fun j hj hj' => (hJ j hj hj').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hC' hWideBound (by unfold wideSeedBound; positivity) (hp _).le) (by positivity)),
      hD.trans (mul_le_mul_of_nonneg_right h3 hw₀.le)⟩
  · intro i hi
    obtain ⟨hMeas,hVol⟩ := physical_fixed_area (fixed i) c d hIM
    exact ⟨hMeas,hVol.symm ▸ hArea⟩

end

end PaperI.CommonNullAssignment
