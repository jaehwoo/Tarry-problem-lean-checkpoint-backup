import PaperILean.FiniteDefinableSelection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Compact

/-! Paper I I1420–1424: the Borel gluing of supplied unique local corrections.
The correction variable ranges over a fixed compact slice ball. The domains
can carry branch priorities and target-ball guards, including their ties. -/

namespace PaperI.RegularCorrectionBorel

open Set

/-- A continuous output equation with one solution in a compact correction
space defines a continuous correction, relative to its eligibility domain. -/
theorem exists_continuous_correction {X R Y : Type*}
    [TopologicalSpace X] [TopologicalSpace R] [CompactSpace R]
    [TopologicalSpace Y] [T1Space Y] (D : Set X) (F : X × R → Y)
    (hF : Continuous F) (q : Y) (hsolve : ∀ x : D, ∃! r, F (x.val, r) = q) :
    ∃ r : D → R, Continuous r ∧ ∀ x : D, F (x.val, r x) = q := by
  choose r hr using hsolve
  refine ⟨r, continuous_iff_isClosed.mpr ?_, fun x => (hr x).1⟩
  intro C hC
  let G : D × R → Y := fun p => F (p.1.val, p.2)
  have hG : Continuous G :=
    hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hclosed : IsClosed (G ⁻¹' {q} ∩ Prod.snd ⁻¹' C) :=
    (isClosed_singleton.preimage hG).inter (hC.preimage continuous_snd)
  have hproj := isClosedMap_fst_of_compactSpace (G ⁻¹' {q} ∩ Prod.snd ⁻¹' C) hclosed
  have heq : Prod.fst '' (G ⁻¹' {q} ∩ Prod.snd ⁻¹' C) = r ⁻¹' C := by
    ext x
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hs, hC⟩, h⟩
      change y = x at h
      subst y
      have he : s = r x := (hr x).2 s hs
      simpa only [he] using hC
    · intro hx
      exact ⟨(x, r x), ⟨(hr x).1, hx⟩, rfl⟩
  rwa [heq] at hproj

private theorem measurableSet_first {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] (D : ι → Set X) (rank : ι → ℕ)
    (hD : ∀ i, MeasurableSet (D i)) (i : ι) :
    MeasurableSet (firstFiniteEligible D rank i) := by
  have hguard : ∀ j : ι, MeasurableSet {x : X | rank j < rank i → x ∉ D j} := by
    intro j
    by_cases hj : rank j < rank i
    · simpa only [hj, true_implies] using (hD j).compl
    · simpa only [hj, false_implies, setOf_true] using
        (MeasurableSet.univ : MeasurableSet (univ : Set X))
  have hEq : firstFiniteEligible D rank i =
      D i ∩ ⋂ j, {x : X | rank j < rank i → x ∉ D j} := by
    ext x
    simp [firstFiniteEligible]
  rw [hEq]
  exact (hD i).inter (MeasurableSet.iInter hguard)

/-- Fixed-order ties preserve every eligible parameter. Each corrected-state
test has a Borel pullback on the selected domain, with all parameters joint. -/
theorem exists_borel_correction_assignment {X R Y W ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace R] [CompactSpace R] [TopologicalSpace Y] [T1Space Y]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [Fintype ι]
    (D : ι → Set X) (rank : ι → ℕ) (hrank : Function.Injective rank)
    (hD : ∀ i, MeasurableSet (D i))
    (F : ι → X × R → Y) (hF : ∀ i, Continuous (F i)) (q : ι → Y)
    (hsolve : ∀ i (x : D i), ∃! r, F i (x.val, r) = q i)
    (A : X × R → W) (hA : Continuous A) :
    ∃ r : ∀ i, D i → R,
      (∀ i (x : D i), F i (x.val, r i x) = q i) ∧
      (∀ x, (∃ i, x ∈ D i) → ∃! i, x ∈ firstFiniteEligible D rank i) ∧
      ∀ i (B : Set W), MeasurableSet B →
        MeasurableSet {x | ∃ hx : x ∈ firstFiniteEligible D rank i,
          A (x, r i ⟨x, firstFiniteEligible_subset D rank i hx⟩) ∈ B} := by
  choose r hr hr_eq using fun i => exists_continuous_correction
    (D i) (F i) (hF i) (q i) (hsolve i)
  refine ⟨r, hr_eq, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := firstFiniteEligible_exists D rank hx
    exact ⟨i, hi, fun _ hj => firstFiniteEligible_unique hrank hj hi⟩
  · intro i B hB
    let E := firstFiniteEligible D rank i
    have hE : MeasurableSet E := measurableSet_first D rank hD i
    let lift : E → D i := fun x => ⟨x.val, firstFiniteEligible_subset D rank i x.property⟩
    have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
    let g : E → W := fun x => A (x.val, r i (lift x))
    have hg : Continuous g :=
      hA.comp (continuous_subtype_val.prodMk ((hr i).comp hlift))
    have himage := hE.subtype_image (hg.measurable hB)
    convert himage using 1
    ext x
    constructor
    · rintro ⟨hx, hBx⟩
      exact ⟨⟨x,hx⟩, hBx, rfl⟩
    · rintro ⟨⟨y,hy⟩, hBy, hyx⟩
      change y = x at hyx
      subst y
      exact ⟨hy, hBy⟩

#print axioms exists_continuous_correction
#print axioms exists_borel_correction_assignment

end PaperI.RegularCorrectionBorel
