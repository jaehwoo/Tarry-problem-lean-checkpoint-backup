import PaperILean.ModerateCorridorAssembly
import PaperILean.ModerateCorridorRegimes
import PaperILean.ModerateCorridorPath
import PaperILean.ModerateCorridorPhysicalArea

/-! Paper I `geo:moderate`, I1151–I1176, in the original fixed frames. -/
noncomputable section
open Set MeasureTheory FirstOrder
open scoped ENNReal
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.Preparation PaperII.EndpointRangesWhole
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- One horizontal ribbon of the original cell, its dyadic assignment and
its common good set in both possible coordinate regimes. `A` bounds the
already fixed local comparison powers and determines explicit candidate boxes. -/
structure ModerateCertificate {ι : Type} [DecidableEq ι]
    (P : ℝ) (exponent N : ℕ) (A a b w h cP Λ : ℝ) (l r : ℝ → ℝ) (core E : Set Plane)
    (c d : Plane → ℝ) (indices : Finset ι) (center : ι → Plane) (fixed : ι → Fin 6 → ℝ) where
  p : ℕ
  q : ℕ
  ordered : (1 : ℝ) ≤ 2^q ∧ (2 : ℝ)^q ≤ 2^p
  long_dyadic : dyadicWindow 1 (geomLength w (b-a) h) p
  short_dyadic : dyadicWindow 1 (geomWidth w (b-a) h) q
  assigned_area : (2 : ℝ)^p * 2^q ≤ w*(b-a) ∧ w*(b-a) < 4*((2 : ℝ)^p * 2^q)
  contained : ribbon (corridorMid l r) a b (cP*w) ⊆ graphCorridor a b l r
  in_core : ribbon (corridorMid l r) a b (cP*w) ⊆ core
  in_outer : ribbon (corridorMid l r) a b (cP*w) ⊆ E
  area : volume (ribbon (corridorMid l r) a b (cP*w)) = ENNReal.ofReal (2*cP*w*(b-a))
  area_comparison : (P^exponent)⁻¹ * (w*(b-a)) ≤ volume.real (ribbon (corridorMid l r) a b (cP*w)) ∧
    volume.real (ribbon (corridorMid l r) a b (cP*w)) ≤ w*(b-a)
  label_count : (indices.card : ℝ) ≤ P^exponent*Λ*((2 : ℝ)^p * 2^q)
  path : ∀ i ∈ indices, ∀ x ∈ ribbon (corridorMid l r) a b (cP*w),
    IntrinsicReach (graphCorridor a b l r) d (center i) x (P^exponent*((2 : ℝ)^p))
  good : Set Plane
  good_measurable : MeasurableSet good
  good_in_ribbon : good ⊆ ribbonParams a b (cP*w)
  area_lower_pos : 0 < cP*w*(b-a)
  good_area : MeasurableSet (point (corridorMid l r) '' good) ∧
    ENNReal.ofReal (cP*w*(b-a)) ≤ volume (point (corridorMid l r) '' good)
  fixed_good_area : ∀ i ∈ indices,
    let G := physicalFixedProjection (fixed i) c d '' (point (corridorMid l r) '' good)
    MeasurableSet G ∧ volume G = volume (point (corridorMid l r) '' good)
  discrepancy : ∀ x ∈ ribbonParams a b (cP*w),
    |deriv (corridorMid l r) x.1-d (point (corridorMid l r) x)| ≤ P^exponent*w
  vertical : w ≤ b-a →
    let H := b-a
    let L₀ := H
    let W₀ := w
    let K₀ := L₀/W₀
    (∀ x ∈ good, (∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
      |iteratedDeriv j (corridorMid l r) x.1| ≤ P^exponent*H^(3-(j : ℤ))) ∧
      |deriv (corridorMid l r) x.1-d (point (corridorMid l r) x)| ≤ P^exponent*H) ∧
    (∀ i ∈ indices, fixedEndpointProjection (fixed i) c d '' ribbon (corridorMid l r) a b (cP*w) ⊆
      candidateBox A H (3*H^2)) ∧ pointFactor A w H cP (3*H^2) ≤ P^exponent*H^2*K₀
  wide : b-a ≤ w →
    let H := b-a
    let Dstar := wideSeedBound A w H
    Dstar ≤ P^exponent*w*H ∧
    (∀ x ∈ good, (∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
      |iteratedDeriv j (corridorMid l r) x.1| ≤ P^exponent*Dstar*H^(1-(j : ℤ))) ∧
      |deriv (corridorMid l r) x.1-d (point (corridorMid l r) x)| ≤ P^exponent*w) ∧
    (∀ i ∈ indices, fixedEndpointProjection (fixed i) c d '' ribbon (corridorMid l r) a b (cP*w) ⊆
      candidateBox A H (3*w*H)) ∧ pointFactor A w H cP (3*w*H) ≤ P^exponent*H^2

namespace ModerateCertificate

abbrev L {ι : Type} [DecidableEq ι] {P : ℝ} {e N : ℕ} {A a b w h cP Λ : ℝ} {l r : ℝ → ℝ}
    {core E : Set Plane} {c d : Plane → ℝ} {indices : Finset ι} {center : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (G : ModerateCertificate P e N A a b w h cP Λ l r core E c d indices center fixed) : ℝ := 2^G.p

abbrev W {ι : Type} [DecidableEq ι] {P : ℝ} {e N : ℕ} {A a b w h cP Λ : ℝ} {l r : ℝ → ℝ}
    {core E : Set Plane} {c d : Plane → ℝ} {indices : Finset ι} {center : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (G : ModerateCertificate P e N A a b w h cP Λ l r core E c d indices center fixed) : ℝ := 2^G.q

abbrev S {ι : Type} [DecidableEq ι] {P : ℝ} {e N : ℕ} {A a b w h cP Λ : ℝ} {l r : ℝ → ℝ}
    {core E : Set Plane} {c d : Plane → ℝ} {indices : Finset ι} {center : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (G : ModerateCertificate P e N A a b w h cP Λ l r core E c d indices center fixed) : ℝ := G.L*G.W

abbrev K {ι : Type} [DecidableEq ι] {P : ℝ} {e N : ℕ} {A a b w h cP Λ : ℝ} {l r : ℝ → ℝ}
    {core E : Set Plane} {c d : Plane → ℝ} {indices : Finset ι} {center : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (G : ModerateCertificate P e N A a b w h cP Λ l r core E c d indices center fixed) : ℝ := G.L/G.W

end ModerateCertificate

private theorem fixed_factor_absorption (F : ℝ) (e : ℕ) : ∃ k : ℕ,
    ∀ P : ℝ, 2 ≤ P → F*P^e ≤ P^k := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt F (by norm_num : (1 : ℝ) < 2)
  refine ⟨m+e,?_⟩
  intro P hP
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hm.le.trans (pow_le_pow_left₀ (by norm_num) hP m))
    (pow_nonneg (by linarith) _)

private theorem bounds_power {P C cP : ℝ} {K boundPow widthPow countPow : ℕ}
    (hP : 2 ≤ P) (hC : 1 ≤ C) (hcinv : cP⁻¹ ≤ P^widthPow)
    {k : ℕ} (hk : (720+328*(K+1)+15*C+24)*P^(3*boundPow+widthPow+countPow) ≤ P^k) :
    let B := P^boundPow
    24 ≤ P^k ∧ cP⁻¹ ≤ P^k ∧ 328*(K+1)*P^countPow ≤ P^k ∧
    3*B ≤ P^k ∧ 15*B ≤ P^k ∧ C ≤ P^k ∧ 15*C*B ≤ P^k ∧ 720*B^3/cP ≤ P^k := by
  dsimp only
  let e := 3*boundPow+widthPow+countPow
  let B := P^boundPow
  let F : ℝ := 720+328*(K+1)+15*C+24
  have hP' : 1 ≤ P := by linarith
  have hB : 1 ≤ B := one_le_pow₀ hP'
  have hPe : 1 ≤ P^e := one_le_pow₀ hP'
  have hCount : P^countPow ≤ P^e := pow_le_pow_right₀ hP' (by dsimp [e]; omega)
  have hW : P^widthPow ≤ P^e := pow_le_pow_right₀ hP' (by dsimp [e]; omega)
  have hA : B ≤ P^e := pow_le_pow_right₀ hP' (by dsimp [e]; omega)
  have hF (t : ℝ) (ht : t ≤ F) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ P^e) : t*x ≤ P^k :=
    (mul_le_mul ht hx' hx (by dsimp [F]; positivity)).trans hk
  have hQ : 720*B^3/cP ≤ 720*P^e := by
    rw [div_eq_mul_inv]
    have hp₂ : B^3*P^widthPow ≤ P^e := by
      dsimp only [B]
      rw [← pow_mul, Nat.mul_comm boundPow 3,← pow_add]
      exact pow_le_pow_right₀ hP' (by dsimp [e]; omega)
    calc
      _ = 720*(B^3*cP⁻¹) := by ring
      _ ≤ 720*(B^3*P^widthPow) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hp₂ (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hQ.trans (hF 720 (by dsimp [F]; linarith) _ (by positivity) le_rfl)⟩
  · simpa only [mul_one] using hF 24 (by dsimp [F]; linarith) 1 (by norm_num) hPe
  · exact hcinv.trans (by simpa only [one_mul] using hF 1 (by dsimp [F]; linarith) _ (by positivity) hW)
  · exact hF _ (by dsimp [F]; linarith) _ (by positivity) hCount
  · exact hF 3 (by dsimp [F]; linarith) _ (by linarith) hA
  · exact hF 15 (by dsimp [F]; linarith) _ (by linarith) hA
  · simpa only [mul_one] using hF C (by dsimp [F]; linarith) 1 (by norm_num) hPe
  · exact hF (15*C) (by dsimp [F]; linarith) _ (by linarith) hA

/-- The whole moderate-corridor lemma, with all decisions made before the
point and before any original fixed label. The input has no prepared set,
seed jet bound, candidate factor, or original label count as a premise. -/
theorem moderate_algebraic_corridors (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) {α : Type} [Finite α]
    (N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow : ℕ)
    (L R : SideGraph α) (hL : (univ : Set ℝ).Definable Language.ring L)
    (hR : (univ : Set ℝ).Definable Language.ring R) :
    ∃ k : ℕ, ∀ {ι : Type} [DecidableEq ι] {P τ₀ a b w h cP T Λ : ℝ} {l r : ℝ → ℝ}
      {core E : Set Plane} {c d : Plane → ℝ} (X : CellData P τ₀ a b w h cP T scalePow ratePow widthPow l r core E d)
      (coeff : α → ℝ), SideReadout L coeff l a b → SideReadout R coeff r a b →
      ∀ (indices : Finset ι) (center : ι → Plane) (fixed : ι → Fin 6 → ℝ),
      (∀ i ∈ indices, center i ∈ graphCorridor a b l r) →
      (∀ i ∈ indices, ∀ j, |fixedEndpointFrame (fixed i) c d (center i) j| ≤ P^comparePow) →
      BandModelNeighborhoods indices center (originalAffineHomogeneousMatrix ∘ fixed)
        E d P radiusPow areaPow framePow → OriginalPacking indices (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow →
      Nonempty (ModerateCertificate P k N (P^(max ratePow comparePow)) a b w h cP Λ l r core E c d indices center fixed) := by
  obtain ⟨K,hK⟩ := capped_cell_subdivision hCell hHardt hQE hNash hPiece L R hL hR
  obtain ⟨C,hC,hPrep⟩ := prepare_cell_seed hDD hCell hHardt hQE N K L R hL hR
  let boundPow := max ratePow comparePow
  let countPow := framePow*packPow+(ratePow+max radiusPow areaPow)
  let e := 3*boundPow+widthPow+countPow
  let F : ℝ := 720+328*(K+1)+15*C+24
  obtain ⟨k,hk⟩ := fixed_factor_absorption F e
  refine ⟨k,?_⟩
  intro ι _ P τ₀ a b w h cP T Λ l r core E c d X coeff hLeft hRight indices center fixed hwhere hcomp model original
  obtain ⟨hw,hH,hh,hhw⟩ := X.unit_scales
  have hab : a < b := by linarith
  obtain ⟨S⟩ := hK coeff hab X.left_cont X.right_cont X.sides_bounded X.halfwidth hLeft hRight
  obtain ⟨G,hGm,hGr,hGa,hjet⟩ := hPrep X S coeff hLeft hRight
  have hP : 1 ≤ P := by linarith [X.P_lower]
  let A := P^boundPow
  have hA : 1 ≤ A := one_le_pow₀ hP
  have hA₀ : 0 ≤ A := by linarith
  have hU : P^ratePow ≤ A := pow_le_pow_right₀ hP (le_max_left _ _)
  have hV : P^comparePow ≤ A := pow_le_pow_right₀ hP (le_max_right _ _)
  have hpoly : F*P^e ≤ P^k := hk P X.P_lower
  obtain ⟨h24,hci,hCount,hRel,hStar,hPrepK,hTallK,hFactor⟩ :=
    bounds_power (K := K) (boundPow := boundPow) (countPow := countPow) X.P_lower hC X.ribbon_inverse hpoly
  obtain ⟨p,q,hq,hpq,hpL,hqW,hS₁,hS₂⟩ := dyadic_scales (one_le_pow₀ hP) X.cutoff
    X.width_lower X.height_lower X.residual_upper
  have hcP : cP ≤ 1 := X.ribbon_width_upper.trans (by norm_num)
  have hcpos : 0 < cP := X.ribbon_width_pos
  have hΛ₀ : 0 ≤ Λ := original.nonnegative
  have hcPw : cP*w ≤ w := by nlinarith only [mul_le_mul_of_nonneg_right hcP (show 0 ≤ w by linarith)]
  have hRi : ribbon (corridorMid l r) a b (cP*w) ⊆ graphCorridor a b l r :=
    ribbon_contained (fun z hz => hcPw.trans (X.halfwidth z hz).1)
  have hRarea := (ribbon_area X.midpoint_cont (show 0 ≤ cP*w by positivity)).2
  have hGood := ribbon_image_area X.midpoint_cont hGm hGr
  have hOrder (t : Plane) (ht : t ∈ G) (j : ℕ) (hj : 2 ≤ j) (hjN : j ≤ N+1) :
      |iteratedDeriv j (corridorMid l r) t.1| ≤ C*(5*A*(w+(1+h)*(b-a)))/(b-a)^(j-1) := by
    apply (hjet t ht j hj hjN).trans
    gcongr
  obtain ⟨hDisc,_,hTall,hWide⟩ := actual_jet_regimes hw hH hA hh hhw X.ribbon_width_pos hcP
    (by linarith) X.halfwidth X.slope_diff (fun x hx => (X.horiz_rate x hx).trans hU)
    (fun x hx => (X.null_rate x hx).trans hU) X.center_diff X.residual hwhere
    (fun i hi j => (hcomp i hi j).trans hV) hGr hOrder
  refine ⟨⟨p,q,⟨hq,hpq⟩,hpL,hqW,⟨hS₁,hS₂⟩,hRi,hRi.trans X.in_core,hRi.trans X.cell_in_outer,
    ?_,?_,?_,?_,G,hGm,hGr,?_,?_,?_,?_,?_,?_⟩⟩
  · convert hRarea using 2 <;> ring
  · have hcs : (P^k)⁻¹ ≤ cP := by
      have hpos : 0 < P^k := pow_pos (by linarith) _
      exact (inv_le_comm₀ hpos X.ribbon_width_pos).mpr hci
    simp only [measureReal_def,hRarea,ENNReal.toReal_ofReal (show 0 ≤ 2*(cP*w)*(b-a) by positivity)]
    constructor
    · have hlow := mul_le_mul_of_nonneg_right hcs (show 0 ≤ w*(b-a) by positivity)
      nlinarith only [hlow,show 0 ≤ cP*w*(b-a) by positivity]
    · have hu := mul_le_mul_of_nonneg_right X.ribbon_width_upper (show 0 ≤ w*(b-a) by positivity)
      nlinarith only [hu,show 0 ≤ w*(b-a) by positivity]
  · have hn := X.polynomial_count S hwhere model original
    have hnon : 0 ≤ (2:ℝ)^p * 2^q := by positivity
    have hcount : 0 ≤ 82*(K+1)*P^countPow*Λ := by positivity
    calc
      _ ≤ 82*(K+1)*P^countPow*Λ*(w*(b-a)) := hn
      _ ≤ 82*(K+1)*P^countPow*Λ*(4*((2:ℝ)^p*2^q)) := mul_le_mul_of_nonneg_left hS₂.le hcount
      _ = 328*(K+1)*P^countPow*Λ*((2:ℝ)^p*2^q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount original.nonnegative) hnon
  · intro i hi x hx
    have hLen := original_anchor_reaches_ribbon hw hH hh hcPw X.halfwidth X.center_diff
      X.field_on_cell X.residual (hwhere i hi) hx
    apply hLen.mono
    have hl : geomLength w (b-a) h ≤ 2*((2:ℝ)^p) := by
      exact (by simpa only [one_mul,pow_succ,mul_comm (2:ℝ)] using hpL.2.le)
    calc
      _ ≤ 24*(2:ℝ)^p := by linarith only [hl]
      _ ≤ _ := mul_le_mul_of_nonneg_right h24 (by positivity)
  · positivity
  · exact ⟨hGood.1,hGood.2.symm ▸ hGa⟩
  · intro i hi
    exact physical_fixed_area (fixed i) c d hGood.1
  · intro x hx
    exact (hDisc x hx).trans (mul_le_mul_of_nonneg_right hRel (by linarith))
  · intro ht
    obtain ⟨h1,h2,h3⟩ := hTall ht
    refine ⟨?_,h2,?_⟩
    · intro x hx
      obtain ⟨hj,he⟩ := h1 x hx
      refine ⟨?_,he.trans (mul_le_mul_of_nonneg_right hRel (by linarith))⟩
      intro j hj1 hj2
      exact (hj j hj1 hj2).trans (mul_le_mul_of_nonneg_right hTallK (by positivity))
    · rw [h3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor (by positivity)) (by positivity)
  · intro ht
    obtain ⟨h1,h2,h3⟩ := hWide ht
    refine ⟨?_,?_,h2,?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hStar (by linarith)) (by linarith)
    · intro x hx
      obtain ⟨hj,he⟩ := h1 x hx
      refine ⟨?_,he.trans (mul_le_mul_of_nonneg_right hRel (by linarith))⟩
      intro j hj1 hj2
      exact (hj j hj1 hj2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPrepK (by positivity)) (by positivity))
    · rw [h3]
      exact mul_le_mul_of_nonneg_right hFactor (by positivity)

end PaperI.ModerateCorridor
