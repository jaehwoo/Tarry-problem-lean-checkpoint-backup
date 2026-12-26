import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.Pi

/-! S506–525 in arbitrary finite dimension, localized to a set. Only nonsingular preimages are counted.
The count hypothesis is on arbitrary finite families of distinct points. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MeasureTheory Set
open scoped ENNReal
variable {d : ℕ}

def detAt (f : (Fin d → ℝ) → (Fin d → ℝ)) (x : (Fin d → ℝ)) := LinearMap.det (fderiv ℝ f x).toLinearMap

def FiberBound (f : (Fin d → ℝ) → (Fin d → ℝ)) (U : Set (Fin d → ℝ)) (N : ℕ) : Prop :=
  ∀ (y : (Fin d → ℝ)) (ι : Type) [Fintype ι] (g : ι → (Fin d → ℝ)), Function.Injective g →
    (∀ i, g i ∈ U) → (∀ i, f (g i) = y) → (∀ i, detAt f (g i) ≠ 0) → Fintype.card ι ≤ N

theorem inj_near {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : ContDiff ℝ 1 f) (x : (Fin d → ℝ)) (hx : detAt f x ≠ 0) :
    ∃ t : Set (Fin d → ℝ), IsOpen t ∧ x ∈ t ∧ InjOn f t := by
  let e := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hx).toContinuousLinearEquiv
  have h : HasStrictFDerivAt f (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x := hf.hasStrictFDerivAt le_rfl
  exact ⟨(h.toPartialHomeomorph f).source,(h.toPartialHomeomorph f).open_source,
    h.mem_toPartialHomeomorph_source,(h.toPartialHomeomorph f).injOn⟩

theorem partition {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : ContDiff ℝ 1 f) {s : Set (Fin d → ℝ)} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, detAt f x ≠ 0) :
    ∃ a : ℕ → Set (Fin d → ℝ), s ⊆ ⋃ n, a n ∧ Pairwise (fun i j => Disjoint (a i) (a j)) ∧
      ∀ n, MeasurableSet (a n) ∧ a n ⊆ s ∧ InjOn f (a n) := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact ⟨fun _ => ∅, by simp [Pairwise]⟩
  haveI : Nonempty s := hn.to_subtype
  choose u hu xu ju using (fun x : s => inj_near hf x.1 (h x.1 x.2))
  have hc : s ⊆ ⋃ x, u x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,xu ⟨x,hx⟩⟩
  obtain ⟨g,hg⟩ := (HereditarilyLindelof_LindelofSets s).indexed_countable_subcover u hu hc
  let v := fun n => s ∩ u (g n)
  refine ⟨disjointed v,?_,disjoint_disjointed v,fun n => ?_⟩
  · rw [iUnion_disjointed]
    intro x hx
    obtain ⟨n,hn'⟩ := mem_iUnion.mp (hg hx)
    exact mem_iUnion.mpr ⟨n,hx,hn'⟩
  · have sub := disjointed_subset v n
    exact ⟨MeasurableSet.disjointed (fun k => hs.inter (hu (g k)).measurableSet) n,
      fun _ h' => (sub h').1,(ju (g n)).mono fun _ h' => (sub h').2⟩

theorem image_sum {f : (Fin d → ℝ) → (Fin d → ℝ)} {N : ℕ} {U : Set (Fin d → ℝ)} (hN : FiberBound f U N)
    (a : ℕ → Set (Fin d → ℝ)) (hd : Pairwise (fun i j => Disjoint (a i) (a j)))
    (hu : ∀ n, a n ⊆ U) (hm : ∀ n, MeasurableSet (f '' a n)) (hr : ∀ n, ∀ x ∈ a n, detAt f x ≠ 0)
    {W : Set (Fin d → ℝ)} (hw : ∀ n, f '' a n ⊆ W) :
    ∑' n, volume (f '' a n) ≤ (N : ℝ≥0∞) * volume W := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  let k := fun n => (f '' a n).indicator (1 : (Fin d → ℝ) → ℝ≥0∞)
  have mk : ∀ n, Measurable (k n) := fun n => measurable_one.indicator (hm n)
  have pt (y : (Fin d → ℝ)) : ∑ n ∈ t, k n y ≤ W.indicator (fun _ => (N : ℝ≥0∞)) y := by
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy]
      let b := t.filter fun n => y ∈ f '' a n
      have hpre (i : b) : ∃ x ∈ a i.1, f x = y := (Finset.mem_filter.mp i.2).2
      choose g ga gy using hpre
      have gi : Function.Injective g := by
        intro i j e
        by_contra hij
        exact disjoint_left.mp (hd (show i.1 ≠ j.1 from fun h => hij (Subtype.ext h)))
          (ga i) (e.symm ▸ ga j)
      have le := hN y b g gi (fun i => hu _ (ga i)) gy (fun i => hr _ _ (ga i))
      rw [Fintype.card_coe] at le
      have eq : ∑ n ∈ t, k n y = (b.card : ℝ≥0∞) := by
        simp only [k,indicator,Pi.one_apply,← Finset.sum_filter]
        simp [b]
      rw [eq]
      exact_mod_cast le
    · have hz (n : ℕ) : y ∉ f '' a n := fun h => hy (hw n h)
      simp [k,hy,hz]
  calc
    _ = ∫⁻ y, ∑ n ∈ t, k n y := by
      rw [lintegral_finset_sum t (fun n _ => mk n)]
      exact Finset.sum_congr rfl fun n _ => (lintegral_indicator_one (hm n)).symm
    _ ≤ ∫⁻ y, W.indicator (fun _ => (N : ℝ≥0∞)) y := lintegral_mono pt
    _ ≤ _ := by
      exact (lintegral_indicator_le _ _).trans_eq (setLIntegral_const _ _)

theorem volume_bound {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : ContDiff ℝ 1 f) {s : Set (Fin d → ℝ)} (hs : MeasurableSet s)
    {κ : ℝ} (hk : 0 < κ) (h : ∀ x ∈ s, κ ≤ |detAt f x|)
    {N : ℕ} {U : Set (Fin d → ℝ)} (hN : FiberBound f U N) (hu : s ⊆ U) {W : Set (Fin d → ℝ)} (hw : MapsTo f s W) :
    ENNReal.ofReal κ * volume s ≤ (N : ℝ≥0∞) * volume W := by
  have nz : ∀ x ∈ s, detAt f x ≠ 0 := fun x hx => abs_pos.mp (hk.trans_le (h x hx))
  obtain ⟨a,cov,dis,props⟩ := partition hf hs nz
  have df := hf.differentiable le_rfl
  have hm (n : ℕ) : MeasurableSet (f '' a n) :=
    (props n).1.image_of_continuousOn_injOn hf.continuous.continuousOn (props n).2.2
  have hp (n : ℕ) : ENNReal.ofReal κ * volume (a n) ≤ volume (f '' a n) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (props n).1
      (fun x _ => (df x).hasFDerivAt.hasFDerivWithinAt) (props n).2.2,← setLIntegral_const]
    exact setLIntegral_mono' (props n).1 fun x hx =>
      ENNReal.ofReal_le_ofReal (h x ((props n).2.1 hx))
  calc
    _ ≤ ENNReal.ofReal κ * ∑' n, volume (a n) :=
      mul_le_mul_of_nonneg_left ((measure_mono cov).trans (measure_iUnion_le _)) (zero_le _)
    _ = ∑' n, ENNReal.ofReal κ * volume (a n) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, volume (f '' a n) := ENNReal.tsum_le_tsum hp
    _ ≤ _ := image_sum hN a dis (fun n => (props n).2.1.trans hu) hm (fun n x hx => nz x ((props n).2.1 hx))
      (fun n => image_subset_iff.mpr (fun _ hx => hw ((props n).2.1 hx)))

#print axioms volume_bound

end PaperI.PlanarPacket.Projected
