import PaperILean.OrderMHaarCoordinates
import PaperILean.RegularImageVolume

/-! Change of variables in the actual Haar parameters and Borel branch decomposition. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Function

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers

/-- The selected normalized graph is a continuous simple root germ with its stated tangent and curvature. -/
def RegularGraph {k : ℕ} (chart : Chart) (m : ℕ) (J : CoefficientSpace k) : Prop :=
  ∃ c : Center → ℝ,
    ContinuousAt c 0 ∧ c 0 = 0 ∧ fderiv ℝ c 0 = 0 ∧
    (∀ᶠ v in 𝓝 0, originalNormalPhase J (m - 1) ![c v, v 0, v 1] = 0) ∧
    κAt m J ≠ 0 ∧ curvature chart c ≠ 0

theorem regularGraph_degree {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (J : CoefficientSpace k)
    (h : RegularGraph chart m J) : m + 1 ≤ k := by
  obtain ⟨c, hc, hc0, hDc, hroot, hκ, hcurv⟩ := h
  exact min_degree_of_graph chart hm J c hc hc0 hDc hroot hκ hcurv

theorem haarJacobian_eq_weight {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (p : Parameters (rowIndex chart hm hk))
    (h : RegularGraph chart m (zeroNormal _ p.1.1)) :
    ENNReal.ofReal |(fderiv ℝ (squareHaarIncidence chart (rowIndex chart hm hk)) p).det| =
      coefficientWeight chart m (zeroNormal _ p.1.1) := by
  obtain ⟨c, hc, hc0, hDc, hroot, hκ, hcurv⟩ := h
  rw [squareHaarIncidence_det]
  have hw := coefficientWeight_eq_det_of_graph chart hm hk (haarChange chart _ p) c hc hc0 hDc
    (by simpa only [haarChange_free] using hroot)
    (by simpa only [haarChange_free] using hκ) hcurv
  simpa only [haarChange_free] using hw

theorem haarJacobian_regular {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (p : Parameters (rowIndex chart hm hk))
    (h : RegularGraph chart m (zeroNormal _ p.1.1)) :
    (fderiv ℝ (squareHaarIncidence chart (rowIndex chart hm hk)) p).det ≠ 0 := by
  obtain ⟨c, hc, hc0, hDc, hroot, hκ, hcurv⟩ := h
  rw [squareHaarIncidence_det]
  apply abs_ne_zero.mp
  have hw := density_det chart hm hk (haarChange chart _ p) c hc hc0 hDc
    (by simpa only [haarChange_free] using hroot)
    (by simpa only [haarChange_free] using hκ) hcurv
  rw [hw]
  have hκ' := abs_pos.mpr hκ
  have hc' := abs_pos.mpr hcurv
  apply ne_of_gt
  cases chart <;> simp only [weight, haarChange_free] <;> positivity

/-- Exact pushforward on each injective piece of a literal null or Gauss sheet. -/
theorem haar_density_on {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (S : Set (Parameters (rowIndex chart hm hk))) (hs : MeasurableSet S)
    (hi : InjOn (squareHaarIncidence chart (rowIndex chart hm hk)) S)
    (hgraph : ∀ p ∈ S, RegularGraph chart m (zeroNormal _ p.1.1)) :
    Measure.map (haarIncidence chart (rowIndex chart hm hk))
      ((volume.restrict S).withDensity (fun p => coefficientWeight chart m (zeroNormal _ p.1.1))) =
      volume.restrict (haarIncidence chart (rowIndex chart hm hk) '' S) := by
  let r := rowIndex chart hm hk
  let T := squareHaarIncidence chart r
  letI : (volume : Measure (FreeCoordinates r × FrameSpace)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure (Parameters r)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hd : ∀ᵐ p ∂((volume : Measure (Parameters r)).restrict S),
      ENNReal.ofReal |(fderiv ℝ T p).det| =
        coefficientWeight chart m (zeroNormal _ p.1.1) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    exact haarJacobian_eq_weight chart hm hk p (hgraph p hp)
  have hmT := (smooth_squareHaarIncidence chart r).continuous.measurable
  have hder p : HasFDerivAt T (fderiv ℝ T p) p :=
    ((smooth_squareHaarIncidence chart r).differentiable (by simp) p).hasFDerivAt
  have he := map_withDensity_abs_det_fderiv_eq_addHaar volume hs
    (fun p _ => (hder p).hasFDerivWithinAt) hi hmT
  rw [withDensity_congr_ae hd] at he
  let E := splitPhysicalMeasurable r
  have hcomp : E.symm ∘ T = haarIncidence chart r :=
    funext fun p => E.symm_apply_apply (haarIncidence chart r p)
  have hpres := MeasurePreserving.symm E (measurePreserving_splitPhysical r)
  have hpre : E.symm ⁻¹' (haarIncidence chart r '' S) = T '' S := by
    rw [E.preimage_symm, Set.image_image]
    rfl
  have him : MeasurableSet (haarIncidence chart r '' S) := by
    have hs' : MeasurableSet (T '' S) :=
      measurable_image_of_fderivWithin hs (fun p _ => (hder p).hasFDerivWithinAt) hi
    have hh : E.symm '' (T '' S) = haarIncidence chart r '' S := by
      rw [Set.image_image]
      exact congrArg (fun g : Parameters r → PhysicalCoordinates k => g '' S) hcomp
    rw [← hh]
    exact E.symm.measurableSet_image.mpr hs'
  have h := congrArg (Measure.map E.symm) he
  rw [Measure.map_map E.symm.measurable hmT, hcomp] at h
  rw [← hpres.map_eq, Measure.restrict_map E.symm.measurable him, hpre]
  exact h

theorem haar_sheet_density {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (S : Set (Parameters (rowIndex chart hm hk))) (hs : MeasurableSet S)
    (hgraph : ∀ p ∈ S, RegularGraph chart m (zeroNormal _ p.1.1)) :
    ∃ R : ℕ → Set (Parameters (rowIndex chart hm hk)),
      (∀ n, MeasurableSet (R n)) ∧ Pairwise (Disjoint on R) ∧ (⋃ n, R n) = S ∧
      ∀ n, Measure.map (haarIncidence chart (rowIndex chart hm hk))
        ((volume.restrict (R n)).withDensity (fun p => coefficientWeight chart m (zeroNormal _ p.1.1))) =
        volume.restrict (haarIncidence chart (rowIndex chart hm hk) '' R n) := by
  let r := rowIndex chart hm hk
  obtain ⟨R, hR, hdis, hcov, hinj⟩ :=
    measurable_injective_partition (T := squareHaarIncidence chart r) hs
      (fun p hp => local_injective_of_nonzero_det
        ((smooth_squareHaarIncidence chart r).contDiffAt.of_le (by simp))
        (haarJacobian_regular chart hm hk p (hgraph p hp)))
  refine ⟨R, hR, hdis, hcov, fun n => haar_density_on chart hm hk (R n) (hR n) (hinj n) ?_⟩
  intro p hp
  apply hgraph p
  rw [← hcov]
  exact mem_iUnion.mpr ⟨n, hp⟩

/-- Coverage by the regular incidence gives an upper bound without any global injectivity. -/
theorem haar_image_measure_le {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (S : Set (Parameters (rowIndex chart hm hk))) (hs : MeasurableSet S)
    (hgraph : ∀ p ∈ S, RegularGraph chart m (zeroNormal _ p.1.1)) :
    (volume : Measure (PhysicalCoordinates k)) (haarIncidence chart (rowIndex chart hm hk) '' S) ≤
      ∫⁻ p in S, coefficientWeight chart m (zeroNormal _ p.1.1) := by
  let r := rowIndex chart hm hk
  let E := splitPhysicalMeasurable r
  have hpres := MeasurePreserving.symm E (measurePreserving_splitPhysical r)
  letI : (volume : Measure (FreeCoordinates r × FrameSpace)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure (Parameters r)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have he : E.symm ⁻¹' (haarIncidence chart r '' S) = squareHaarIncidence chart r '' S := by
    rw [E.preimage_symm, Set.image_image]
    rfl
  change volume (haarIncidence chart r '' S) ≤ _
  rw [← hpres.map_eq, E.symm.measurableEmbedding.map_apply, he]
  have ha := addHaar_image_le_lintegral_abs_det_fderiv volume hs
    (fun p _ => (((smooth_squareHaarIncidence chart r).differentiable (by simp) p).hasFDerivAt).hasFDerivWithinAt)
  apply ha.trans_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with p hp
  exact haarJacobian_eq_weight chart hm hk p (hgraph p hp)

end PaperI.OrderMIncidence
