import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.Pi

/-! S506–525 in dimension six. Only nonsingular preimages are counted.
The count hypothesis is on arbitrary finite families of distinct points. -/
noncomputable section
namespace PaperII.Area
open MeasureTheory Set
open scoped ENNReal
abbrev X := Fin 6 → ℝ

def detAt (f : X → X) (x : X) := LinearMap.det (fderiv ℝ f x).toLinearMap

def FiberBound (f : X → X) (N : ℕ) : Prop :=
  ∀ (y : X) (ι : Type) [Fintype ι] (g : ι → X), Function.Injective g →
    (∀ i, f (g i) = y) → (∀ i, detAt f (g i) ≠ 0) → Fintype.card ι ≤ N

theorem inj_near {f : X → X} (hf : ContDiff ℝ 1 f) (x : X) (hx : detAt f x ≠ 0) :
    ∃ t : Set X, IsOpen t ∧ x ∈ t ∧ InjOn f t := by
  let e := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hx).toContinuousLinearEquiv
  have h : HasStrictFDerivAt f (e : X →L[ℝ] X) x := hf.hasStrictFDerivAt le_rfl
  exact ⟨(h.toPartialHomeomorph f).source,(h.toPartialHomeomorph f).open_source,
    h.mem_toPartialHomeomorph_source,(h.toPartialHomeomorph f).injOn⟩

theorem partition {f : X → X} (hf : ContDiff ℝ 1 f) {s : Set X} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, detAt f x ≠ 0) :
    ∃ a : ℕ → Set X, s ⊆ ⋃ n, a n ∧ Pairwise (fun i j => Disjoint (a i) (a j)) ∧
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

theorem image_sum {f : X → X} {N : ℕ} (hN : FiberBound f N)
    (a : ℕ → Set X) (hd : Pairwise (fun i j => Disjoint (a i) (a j)))
    (hm : ∀ n, MeasurableSet (f '' a n)) (hr : ∀ n, ∀ x ∈ a n, detAt f x ≠ 0)
    {W : Set X} (hw : ∀ n, f '' a n ⊆ W) :
    ∑' n, volume (f '' a n) ≤ (N : ℝ≥0∞) * volume W := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  let k := fun n => (f '' a n).indicator (1 : X → ℝ≥0∞)
  have mk : ∀ n, Measurable (k n) := fun n => measurable_one.indicator (hm n)
  have pt (y : X) : ∑ n ∈ t, k n y ≤ W.indicator (fun _ => (N : ℝ≥0∞)) y := by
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
      have le := hN y b g gi gy (fun i => hr _ _ (ga i))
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

theorem volume_bound {f : X → X} (hf : ContDiff ℝ 1 f) {s : Set X} (hs : MeasurableSet s)
    {κ : ℝ} (hk : 0 < κ) (h : ∀ x ∈ s, κ ≤ |detAt f x|)
    {N : ℕ} (hN : FiberBound f N) {W : Set X} (hw : MapsTo f s W) :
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
    _ ≤ _ := image_sum hN a dis hm (fun n x hx => nz x ((props n).2.1 hx))
      (fun n => image_subset_iff.mpr (fun _ hx => hw ((props n).2.1 hx)))

#print axioms volume_bound
