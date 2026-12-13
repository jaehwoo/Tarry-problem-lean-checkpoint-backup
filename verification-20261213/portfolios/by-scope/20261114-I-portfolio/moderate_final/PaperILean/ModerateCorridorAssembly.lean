import PaperILean.ModerateCorridorOpenCell
import PaperILean.ModerateCorridorPacking
import PaperILean.ModerateCorridorSeed
import PaperILean.CorridorBandModelPacking
import PaperILean.OriginalGaussBodyMatrix

/-! Source hypotheses and assembly of the common set and original label count. -/
noncomputable section
open Set Filter MeasureTheory FirstOrder
open scoped ENNReal Topology
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.Preparation PaperII.EndpointRangesWhole
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

structure CellData (P τ₀ a b w h cP T : ℝ) (scalePow ratePow widthPow : ℕ)
    (l r : ℝ → ℝ) (A E : Set Plane) (d : Plane → ℝ) : Prop where
  P_lower : 2 ≤ P
  cutoff : P^scalePow ≤ τ₀
  width_lower : τ₀/P^scalePow ≤ w
  height_lower : τ₀/P^scalePow ≤ b-a
  residual_upper : h ≤ P^scalePow*w/τ₀
  ribbon_width_pos : 0 < cP
  ribbon_width_upper : cP ≤ 1/4
  ribbon_inverse : cP⁻¹ ≤ P^widthPow
  ambient_bound_lower : 2 ≤ T
  in_core : graphCorridor a b l r ⊆ A
  buffer : ∀ p ∈ closure A, HasACBuffer E d p 1
  left_cont : ContinuousOn l (Ioo a b)
  right_cont : ContinuousOn r (Ioo a b)
  halfwidth : ∀ z ∈ Ioo a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w
  size : ∀ p ∈ graphCorridor a b l r, |p.1|+|p.2|+|d p| ≤ T
  slope_cont : ContinuousOn d E
  slope_diff : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p
  horiz_rate : ∀ p ∈ graphCorridor a b l r, |uRate d p| ≤ P^ratePow
  null_rate : ∀ p ∈ graphCorridor a b l r, |vRate d p| ≤ P^ratePow
  center_diff : ∀ z ∈ Ioo a b, DifferentiableAt ℝ (corridorMid l r) z
  residual : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h

section CellData
variable {P τ₀ a b w h cP T : ℝ} {scalePow ratePow widthPow : ℕ}
  {l r : ℝ → ℝ} {A E : Set Plane} {d : Plane → ℝ}
variable (X : CellData P τ₀ a b w h cP T scalePow ratePow widthPow l r A E d)
include X

theorem CellData.unit_scales : 1 ≤ w ∧ 1 ≤ b-a ∧ 0 ≤ h ∧ h ≤ w := by
  have hpow : 1 ≤ P^scalePow := one_le_pow₀ (by linarith [X.P_lower])
  have hp : 0 < P^scalePow := by linarith
  have hτ : 0 < τ₀ := hp.trans_le X.cutoff
  have hs : 1 ≤ τ₀/P^scalePow := (le_div_iff₀ hp).2 (by simpa using X.cutoff)
  have hw := hs.trans X.width_lower
  have hH := hs.trans X.height_lower
  have hab : a < b := by linarith
  have hz : (a+b)/2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have hn := (abs_nonneg _).trans (X.residual _ hz)
  refine ⟨hw,hH,by linarith,?_⟩
  apply X.residual_upper.trans
  exact (div_le_iff₀ hτ).2 (by
    simpa only [mul_comm τ₀] using mul_le_mul_of_nonneg_right X.cutoff (show 0 ≤ w by linarith))

theorem CellData.sides_bounded : ∀ z ∈ Ioo a b, |l z| ≤ T ∧ |r z| ≤ T ∧ |z| ≤ T := by
  intro z hz
  have hw := X.unit_scales.1
  have hwidth := (X.halfwidth z hz).1
  have hlr : l z < r z := by dsimp [corridorWidth] at hwidth; linarith
  have hB (y : ℝ) (hy : y ∈ Ioo (l z) (r z)) : |y| ≤ T ∧ |z| ≤ T := by
    have h := X.size (y,z) ⟨hz,hy⟩
    change |y|+|z|+|d (y,z)| ≤ T at h
    exact ⟨by linarith [abs_nonneg z,abs_nonneg (d (y,z))],
      by linarith [abs_nonneg y,abs_nonneg (d (y,z))]⟩
  have hs : Ioo (l z) (r z) ⊆ Icc (-T) T := fun y hy => abs_le.mp (hB y hy).1
  have hc := closure_minimal hs isClosed_Icc
  rw [closure_Ioo hlr.ne] at hc
  exact ⟨abs_le.mpr (hc ⟨le_rfl,hlr.le⟩),abs_le.mpr (hc ⟨hlr.le,le_rfl⟩),
    (hB ((l z+r z)/2) ⟨by linarith,by linarith⟩).2⟩

theorem CellData.cell_in_outer : graphCorridor a b l r ⊆ E :=
  X.in_core.trans (subset_closure.trans (closure_subset_outer_of_ACBuffer (by norm_num) X.buffer))

theorem CellData.field_on_cell : ∀ p ∈ graphCorridor a b l r, |d p| ≤ T := by
  intro p hp
  linarith only [X.size p hp,abs_nonneg p.1,abs_nonneg p.2]

theorem CellData.midpoint_cont : ContinuousOn (corridorMid l r) (Ioo a b) :=
  (X.left_cont.add X.right_cont).div_const 2

private theorem CellData.label_count {ι : Type} [DecidableEq ι] {Λ : ℝ} {K : ℕ}
    {indices : Finset ι} {center : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {radiusPow areaPow framePow packPow : ℕ}
    (S : CappedCell a b w T l r K) (hwhere : ∀ i ∈ indices, center i ∈ graphCorridor a b l r)
    (model : BandModelNeighborhoods indices center (originalAffineHomogeneousMatrix ∘ fixed)
      E d P radiusPow areaPow framePow)
    (original : OriginalPacking indices (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow) :
    (indices.card : ℝ) ≤ Λ*P^(framePow*packPow) * packingFactor (P^ratePow) model.radius model.area K * (w*(b-a)) := by
  obtain ⟨hw,hH,hh,hhw⟩ := X.unit_scales
  have hab : a < b := by linarith
  have hclosed := S.closed_graph hab (by linarith)
  have hCE : closedGraphCorridor a b S.left S.right ⊆ E := by
    rw [hclosed]
    exact (closure_mono X.in_core).trans (closure_subset_outer_of_ACBuffer (by norm_num) X.buffer)
  have hfield : ∀ p ∈ closedGraphCorridor a b S.left S.right, |d p| ≤ T := by
    have hm : MapsTo d (graphCorridor a b l r) (Icc (-T) T) := fun p hp => abs_le.mp (X.field_on_cell p hp)
    have hc := hm.closure_of_continuousOn (X.slope_cont.mono (hclosed ▸ hCE))
    rw [isClosed_Icc.closure_eq,← hclosed] at hc
    exact fun p hp => abs_le.mpr (hc hp)
  have hrate : ∀ p ∈ graphCorridor a b S.left S.right,
      DifferentiableAt ℝ d p ∧ |uRate d p| ≤ P^ratePow := by
    rw [S.original_graph]
    exact fun p hp => ⟨X.slope_diff p hp,X.horiz_rate p hp⟩
  have hα : ∀ z ∈ Ioo a b, |corridorResidual d S.left S.right z| ≤ 2*h := by
    intro z hz
    have he : corridorMid S.left S.right =ᶠ[𝓝 z] corridorMid l r :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) (fun _ ht => S.midpoint_eq ht)
    simpa only [corridorResidual, he.deriv_eq, S.midpoint_eq hz] using X.residual z hz
  exact original_label_count S.subdivision hw hH hh hhw (one_le_pow₀ (by linarith [X.P_lower]))
    X.ambient_bound_lower model.radius_pos model.area_pos
    (mul_nonneg original.nonnegative (pow_nonneg (by linarith [X.P_lower]) _))
    S.left_cont S.right_cont S.sizes S.width hCE X.slope_cont hfield hrate hα center indices
    (by rw [S.original_graph]; exact hwhere) model.box model.box_inside model.box_measurable model.area_lower
    (model.local_index_count original (Subset.rfl : indices ⊆ indices))

/-- All estimates entering the packing argument depend polynomially on the
specified ambient powers and the fixed format of the vertical cell. -/
theorem CellData.polynomial_count {ι : Type} [DecidableEq ι] {Λ : ℝ} {K : ℕ}
    {indices : Finset ι} {center : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {radiusPow areaPow framePow packPow : ℕ}
    (S : CappedCell a b w T l r K) (hwhere : ∀ i ∈ indices, center i ∈ graphCorridor a b l r)
    (model : BandModelNeighborhoods indices center (originalAffineHomogeneousMatrix ∘ fixed)
      E d P radiusPow areaPow framePow)
    (original : OriginalPacking indices (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow) :
    (indices.card : ℝ) ≤ (82*(K+1) : ℝ)*P^(framePow*packPow + (ratePow + max radiusPow areaPow))*Λ*(w*(b-a)) := by
  have hP : 1 ≤ P := by linarith [X.P_lower]
  let R := P^ratePow
  let Q := P^(max radiusPow areaPow)
  have hR : 1 ≤ R := one_le_pow₀ hP
  have hQ : 1 ≤ Q := one_le_pow₀ hP
  have hRQ : 1 ≤ R*Q := one_le_mul_of_one_le_of_one_le hR hQ
  have hρ : model.radius⁻¹ ≤ Q := model.radius_inv.trans (pow_le_pow_right₀ hP (le_max_left _ _))
  have ha : model.area⁻¹ ≤ Q := model.area_inv.trans (pow_le_pow_right₀ hP (le_max_right _ _))
  have hRQ' : Q ≤ R*Q := by nlinarith only [mul_le_mul_of_nonneg_right hR (show 0 ≤ Q by linarith)]
  have hTerms : 5 + 4/model.area + (28+4*R)/model.radius ≤ 41*(R*Q) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have hA := mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)
    have hB := mul_le_mul_of_nonneg_left hρ (show 0 ≤ 28+4*R by linarith)
    nlinarith only [hA,hB,hRQ,hRQ']
  have hfac : packingFactor R model.radius model.area K ≤ 82*(K+1)*R*Q := by
    unfold packingFactor
    have he := mul_le_mul_of_nonneg_left hTerms (show 0 ≤ (2*(K+1) : ℝ) by positivity)
    ring_nf at he ⊢
    exact he
  have hw := X.unit_scales.1
  have hH := X.unit_scales.2.1
  have hn : 0 ≤ Λ := original.nonnegative
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfac (show 0 ≤ Λ * P^(framePow*packPow) by positivity))
    (show 0 ≤ w*(b-a) by positivity)
  apply (X.label_count S hwhere model original).trans
  unfold Q R at hmul
  rw [pow_add,pow_add]
  convert hmul using 1 <;> ring

end CellData

/-- Prepare the original seed through the prescribed order. The reference
point is the real cell midpoint and independent of all assigned labels. -/
theorem prepare_cell_seed (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {α : Type} [Finite α]
    (N K : ℕ) (L R : SideGraph α)
    (hL : (univ : Set ℝ).Definable Language.ring L)
    (hR : (univ : Set ℝ).Definable Language.ring R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P τ₀ a b w h cP T : ℝ} {scalePow ratePow widthPow : ℕ}
      {l r : ℝ → ℝ} {A E : Set Plane} {d : Plane → ℝ}
      (X : CellData P τ₀ a b w h cP T scalePow ratePow widthPow l r A E d)
      (S : CappedCell a b w T l r K) (p : α → ℝ),
      SideReadout L p l a b → SideReadout R p r a b →
      ∃ G : Set Plane, MeasurableSet G ∧ G ⊆ ribbonParams a b (cP*w) ∧
        ENNReal.ofReal (cP*w*(b-a)) ≤ volume G ∧
        ∀ q ∈ G, ∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
          |iteratedDeriv j (corridorMid l r) q.1| ≤ C*(5*P^ratePow*(w+(1+h)*(b-a)))/(b-a)^(j-1) := by
  let M := cellCurveGraphs L R 2
  let J : PositiveJetIndex Empty N → Set ((α ⊕ Fin 3) → ℝ) := fun i => nomatch i.val.1
  obtain ⟨C,hC,hPrep⟩ := prepare_actual_seed_and_fields hDD hCell hHardt hQE N K M
    (cellCurveGraphs_definable hL hR 2) J (fun i => nomatch i.val.1)
  refine ⟨C,hC,?_⟩
  intro P τ₀ a b w h cP T scalePow ratePow widthPow l r A E d X S p hGl hGr
  obtain ⟨hw,hH,hh,_⟩ := X.unit_scales
  let Γ := corridorMid l r
  let s := (a+b)/2
  let p₀ : Plane := (Γ s,s)
  have hab : a < b := by linarith
  have hs : s ∈ Ioo a b := ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have hp₀ : p₀ ∈ graphCorridor a b l r := by
    have hsides := (X.halfwidth s hs).1
    dsimp [corridorWidth] at hsides
    exact ⟨hs,show Γ s ∈ Ioo (l s) (r s) by dsimp [Γ,corridorMid]; exact ⟨by linarith,by linarith⟩⟩
  have hCP : cP ≤ 1 := X.ribbon_width_upper.trans (by norm_num)
  have hRpos : 0 < cP*w := mul_pos X.ribbon_width_pos (by linarith)
  have hRw : cP*w ≤ w := by nlinarith only [mul_le_mul_of_nonneg_right hCP (show 0 ≤ w by linarith)]
  have hpow : 1 ≤ P^ratePow := one_le_pow₀ (by linarith [X.P_lower])
  let D := 5*P^ratePow*(w+(1+h)*(b-a))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hSlope := (anchored_ranges hw hH hpow hh hRw X.halfwidth X.slope_diff X.horiz_rate
    X.null_rate X.center_diff X.residual hp₀).1
  have hEq := S.midpoint_eq.iteratedDeriv_of_isOpen isOpen_Ioo
  have hDer : EqOn (deriv (corridorMid S.left S.right)) (deriv Γ) (Ioo a b) := by
    simpa only [iteratedDeriv_one] using hEq 1
  obtain ⟨G,hGm,hGr,hGa,hGp⟩ := hPrep S.subdivision hab hRpos p (fun i => nomatch i)
    (fun i => nomatch i) (d p₀) D (fun i => nomatch i) hD
    (fun t ht y => by simpa only [S.midpoint_eq ht] using cellCurveGraphs_readout hGl hGr 2 t ht y)
    (fun t ht => by simpa only [hDer ht] using hSlope t ht)
    (fun _ _ i => nomatch i) (fun i => nomatch i) (fun _ _ i => nomatch i.val.1)
  refine ⟨G,hGm,hGr,hGa,?_⟩
  intro q hq j hj hjN
  rw [← hEq j (hGr hq).1]
  exact (hGp q hq).1 j hj hjN

end PaperI.ModerateCorridor
