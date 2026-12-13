import PaperILean.BoundedCharacteristicContinuation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.ProjIcc

open Set Filter MeasureTheory Metric
open scoped Topology

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic

private abbrev Path (T : ℝ) := C(Icc (-T) T, ℝ)

private local instance (T : ℝ) : MeasurableSpace (Path T) := borel _
private local instance (T : ℝ) : BorelSpace (Path T) := ⟨rfl⟩

private def pointOnPath {T : ℝ} (hT : 0 ≤ T) (z : ℝ)
    (f : Path T) (t : ℝ) : Plane :=
  let s := projIcc (-T) T (by linarith : -T ≤ T) t
  (f s, z + s.1)

private theorem pointOnPath_continuous {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun x : (ℝ × Path T) × ℝ => pointOnPath hT x.1.1 x.1.2 x.2) := by
  let s := projIcc (-T) T (by linarith : -T ≤ T)
  have hs : Continuous (fun x : (ℝ × Path T) × ℝ => s x.2) :=
    continuous_projIcc.comp continuous_snd
  have hf : Continuous (fun x : (ℝ × Path T) × ℝ => x.1.2 (s x.2)) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk hs)
  exact hf.prodMk ((continuous_fst.comp continuous_fst).add (continuous_subtype_val.comp hs))

private theorem pointOnPath_of_mem {T : ℝ} (hT : 0 ≤ T) (z : ℝ)
    (f : Path T) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    pointOnPath hT z f t = (f ⟨t, ht⟩, z+t) := by
  unfold pointOnPath
  rw [projIcc_of_mem _ ht]

private theorem pointOnPath_continuous_time {T : ℝ} (hT : 0 ≤ T) (z : ℝ) (f : Path T) :
    Continuous (pointOnPath hT z f) := by
  exact (pointOnPath_continuous hT).comp
    ((continuous_const (y := (z,f))).prodMk (continuous_id (X := ℝ)))

theorem signed_solution_unique {D : Set Plane} {d : Plane → ℝ} {T z : ℝ}
    (hT : 0 ≤ T) (hd : ∀ p ∈ D, ContDiffAt ℝ 1 d p)
    {f g : ℝ → ℝ} (hf : DirectedSolution D d z 1 (-T) T f)
    (hg : DirectedSolution D d z 1 (-T) T g) (h₀ : f 0 = g 0) :
    EqOn f g (Icc (-T) T) := by
  have hpos {y : ℝ → ℝ} (hy : DirectedSolution D d z 1 (-T) T y) :
      DirectedSolution D d z 1 0 T y := by
    have hsub : Icc (0 : ℝ) T ⊆ Icc (-T) T := Icc_subset_Icc_left (by linarith)
    intro t ht
    exact ⟨(hy t (hsub ht)).1, (hy t (hsub ht)).2.mono hsub⟩
  have hneg {y : ℝ → ℝ} (hy : DirectedSolution D d z 1 (-T) T y) :
      DirectedSolution D d z (-1) 0 T (fun t => y (-t)) := by
    have hm : MapsTo (fun t : ℝ => -t) (Icc 0 T) (Icc (-T) T) := by
      intro t ht
      change -t ∈ Icc (-T) T
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    intro t ht
    have hy' := hy (-t) (hm ht)
    have he : directedPoint z (-1) (fun t => y (-t)) t = directedPoint z 1 y (-t) := by
      simp [directedPoint]
    rw [he]
    refine ⟨hy'.1, ?_⟩
    have hc := hy'.2.scomp t ((hasDerivAt_id t).neg.hasDerivWithinAt (s := Icc 0 T))
      (show MapsTo (fun t : ℝ => -id t) (Icc 0 T) (Icc (-T) T) from hm)
    simpa [Function.comp_def] using hc
  intro t ht
  by_cases ht0 : 0 ≤ t
  · exact directed_solution_unique hd hT (hpos hf) (hpos hg) h₀ ⟨ht0, ht.2⟩
  · have hh := directed_solution_unique hd hT (hneg hf) (hneg hg) (by simpa using h₀)
    have ht' : -t ∈ Icc 0 T := ⟨by linarith, by linarith [ht.1]⟩
    simpa using hh ht'

section JointFlow

variable {α : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]

private abbrev Inputs (α : Type*) := α × Plane

omit [TopologicalSpace α] [PolishSpace α] [BorelSpace α] in
private theorem path_stays_measurable
    {ι : Type*} [Countable ι] (K : ι → Set Plane)
    (hclosed : ∀ i, IsClosed (K i))
    (hbasis : ∀ U : Set Plane, IsOpen U → ∀ p ∈ U,
      ∃ i, p ∈ interior (K i) ∧ K i ⊆ U)
    (D : α → Set Plane) (hD : ∀ a, IsOpen (D a))
    (hmeas : ∀ i, MeasurableSet {a | K i ⊆ D a})
    {T : ℝ} (hT : 0 ≤ T) :
    MeasurableSet {x : Inputs α × Path T |
      ∀ t, pointOnPath hT x.1.2.2 x.2 t ∈ D x.1.1} := by
  classical
  let eval (t : ℝ) (x : Inputs α × Path T) := pointOnPath hT x.1.2.2 x.2 t
  have hev : ∀ t, Measurable (eval t) := fun t => (pointOnPath_continuous hT).measurable.comp
    ((((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd).prodMk
      measurable_const)
  let Q (F : Finset ι) := ⋃ i ∈ (↑F : Set ι), K i
  have hQ (F : Finset ι) : IsClosed (Q F) :=
    F.finite_toSet.isClosed_biUnion (fun i _ => hclosed i)
  have hmeas' : MeasurableSet (⋃ F : Finset ι,
      ({x : Inputs α × Path T | ∀ i ∈ F, K i ⊆ D x.1.1} ∩
        ⋂ r : ℚ, eval r ⁻¹' Q F)) := by
    apply MeasurableSet.iUnion
    intro F
    apply MeasurableSet.inter
    · rw [show {x : Inputs α × Path T | ∀ i ∈ F, K i ⊆ D x.1.1} =
        ⋂ i : F, (fun x : Inputs α × Path T => x.1.1) ⁻¹' {a | K i.val ⊆ D a} by
          ext x; simp]
      exact MeasurableSet.iInter
        (fun i => (measurable_fst.comp measurable_fst) (hmeas i.val))
    · exact MeasurableSet.iInter (fun r => hev r (hQ F).measurableSet)
  convert hmeas' using 1
  ext x
  simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage]
  constructor
  · intro hx
    let f := fun t : ℝ => eval t x
    have hf : Continuous f := pointOnPath_continuous_time hT _ _
    let K' := f '' Icc (-T) T
    have hk : IsCompact K' := isCompact_Icc.image hf
    choose! i hi hsub using hbasis (D x.1.1) (hD x.1.1)
    have hc : K' ⊆ ⋃ j : {i // K i ⊆ D x.1.1}, interior (K j.val) := by
      rintro q ⟨t,ht,rfl⟩
      exact mem_iUnion.mpr ⟨⟨i (f t) (hx t),hsub _ (hx t)⟩, hi _ (hx t)⟩
    obtain ⟨F, hF⟩ := hk.elim_finite_subcover
      (fun j : {i // K i ⊆ D x.1.1} => interior (K j.val))
      (fun _ => isOpen_interior) hc
    refine ⟨F.image Subtype.val, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact i.property
    · intro r
      let t := projIcc (-T) T (by linarith : -T ≤ T) (r : ℝ)
      have he : f (r : ℝ) = f t.val := by
        change pointOnPath hT x.1.2.2 x.2 r = pointOnPath hT x.1.2.2 x.2 t.val
        rw [pointOnPath_of_mem _ _ _ t.property]
        rfl
      have hm : f (r : ℝ) ∈ K' := ⟨t.val, t.property, he.symm⟩
      obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (hF hm)
      exact mem_iUnion₂.mpr ⟨j.val, Finset.mem_image_of_mem _ hj, interior_subset hj'⟩
  · rintro ⟨F,hF,hq⟩ t
    let f := fun t : ℝ => eval t x
    have hf : Continuous f := pointOnPath_continuous_time hT _ _
    have hc : IsClosed (f ⁻¹' Q F) := (hQ F).preimage hf
    have hall : univ ⊆ f ⁻¹' Q F := by
      rw [← (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq]
      exact closure_minimal (by rintro _ ⟨r,rfl⟩; exact hq r) hc
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (hall (mem_univ t))
    exact hF j hj hj'

private def integralRhs
    (d : α × Plane → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : Inputs α × Path T) (t : ℝ) : ℝ :=
  x.1.2.1 + ∫ s in (0:ℝ)..t, d (x.1.1, pointOnPath hT x.1.2.2 x.2 s)

omit [TopologicalSpace α] [PolishSpace α] [BorelSpace α] in
private theorem integralRhs_measurable
    {d : α × Plane → ℝ} (hd : Measurable d) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    Measurable (fun x : Inputs α × Path T => integralRhs d hT x t) := by
  have hpoint : Measurable (fun x : (Inputs α × Path T) × ℝ =>
      pointOnPath hT x.1.1.2.2 x.1.2 x.2) :=
    (pointOnPath_continuous hT).measurable.comp
      ((((measurable_snd.comp measurable_snd).comp measurable_fst).comp
        measurable_fst).prodMk (measurable_snd.comp measurable_fst) |>.prodMk measurable_snd)
  let g := fun x : (Inputs α × Path T) × ℝ =>
    d (x.1.1.1, pointOnPath hT x.1.1.2.2 x.1.2 x.2)
  have hg : Measurable g :=
    hd.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk hpoint)
  unfold integralRhs intervalIntegral
  exact ((measurable_fst.comp measurable_snd).comp measurable_fst).add
    (hg.stronglyMeasurable.integral_prod_right'.measurable.sub
      hg.stronglyMeasurable.integral_prod_right'.measurable)

private theorem continuous_along_path {D : α → Set Plane} {d : α × Plane → ℝ}
    (hreg : ∀ a, ContinuousOn (fun p => d (a,p)) (D a))
    {T : ℝ} (hT : 0 ≤ T) (x : Inputs α × Path T)
    (hstays : ∀ t, pointOnPath hT x.1.2.2 x.2 t ∈ D x.1.1) :
    Continuous (fun s => d (x.1.1, pointOnPath hT x.1.2.2 x.2 s)) := by
  have hc : Continuous (fun s => pointOnPath hT x.1.2.2 x.2 s) :=
    pointOnPath_continuous_time hT _ _
  exact continuous_iff_continuousOn_univ.mpr
    ((hreg x.1.1).comp hc.continuousOn (fun s _ => hstays s))

private def FlowGraph (D : α → Set Plane) (d : α × Plane → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Set (Inputs α × Path T) :=
  {x | (∀ t, pointOnPath hT x.1.2.2 x.2 t ∈ D x.1.1) ∧
    ∀ t ∈ Icc (-T) T, (pointOnPath hT x.1.2.2 x.2 t).1 = integralRhs d hT x t}

private theorem flowGraph_measurable
    {ι : Type*} [Countable ι] (K : ι → Set Plane)
    (hclosed : ∀ i, IsClosed (K i))
    (hbasis : ∀ U : Set Plane, IsOpen U → ∀ p ∈ U,
      ∃ i, p ∈ interior (K i) ∧ K i ⊆ U)
    (D : α → Set Plane) (hD : ∀ a, IsOpen (D a))
    (hmeas : ∀ i, MeasurableSet {a | K i ⊆ D a})
    {d : α × Plane → ℝ} (hd : Measurable d)
    (hreg : ∀ a, ContinuousOn (fun p => d (a,p)) (D a))
    {T : ℝ} (hT : 0 ≤ T) :
    MeasurableSet (FlowGraph D d hT) := by
  let s := projIcc (-T) T (by linarith : -T ≤ T)
  let e (t : ℝ) (x : Inputs α × Path T) := (pointOnPath hT x.1.2.2 x.2 t).1
  have he (t : ℝ) : Measurable (e t) := measurable_fst.comp
    ((pointOnPath_continuous hT).measurable.comp
      ((((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd).prodMk
        measurable_const))
  have hm : MeasurableSet (⋂ r : ℚ,
      {x : Inputs α × Path T | e (s r).val x = integralRhs d hT x (s r).val}) :=
    MeasurableSet.iInter (fun r => measurableSet_eq_fun (he _) (integralRhs_measurable hd hT _))
  have hstay := path_stays_measurable K hclosed hbasis D hD hmeas hT
  convert hstay.inter hm using 1
  ext x
  simp only [FlowGraph, mem_setOf_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun r => h₂ (s r).val (s r).property⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    let E := {t : Icc (-T) T | e t.val x = integralRhs d hT x t.val}
    have hEval : Continuous (fun t : ℝ => e t x) := continuous_fst.comp
      (pointOnPath_continuous_time hT _ _)
    have hRhs : Continuous (integralRhs d hT x) :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (continuous_along_path hreg hT x h₁).intervalIntegrable _)
    have hE : IsClosed E := isClosed_eq (hEval.comp continuous_subtype_val)
      (hRhs.comp continuous_subtype_val)
    have hDense : DenseRange (fun r : ℚ => s r) :=
      (projIcc_surjective _).denseRange.comp Rat.denseRange_cast continuous_projIcc
    intro t ht
    have hc : univ ⊆ E := by
      rw [← hDense.closure_eq]
      exact closure_minimal (by rintro _ ⟨r,rfl⟩; exact h₂ r) hE
    exact hc (mem_univ ⟨t,ht⟩)

private theorem flowGraph_solution {D : α → Set Plane} {d : α × Plane → ℝ}
    (hreg : ∀ a, ContinuousOn (fun p => d (a,p)) (D a))
    {T : ℝ} (hT : 0 ≤ T) {x : Inputs α × Path T} (hx : x ∈ FlowGraph D d hT) :
    let y := fun t => (pointOnPath hT x.1.2.2 x.2 t).1
    y 0 = x.1.2.1 ∧
    DirectedSolution (D x.1.1) (fun p => d (x.1.1,p)) x.1.2.2 1 (-T) T y := by
  dsimp only
  have hzero : (0:ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  refine ⟨?_,?_⟩
  · simpa [integralRhs] using hx.2 0 hzero
  · intro t ht
    have ht' : directedPoint x.1.2.2 1 (fun s => (pointOnPath hT x.1.2.2 x.2 s).1) t =
        pointOnPath hT x.1.2.2 x.2 t := by
      simp [directedPoint, pointOnPath_of_mem hT _ _ ht]
    rw [ht']
    refine ⟨hx.1 t,?_⟩
    let g := fun s => d (x.1.1, pointOnPath hT x.1.2.2 x.2 s)
    have hg : Continuous g := continuous_along_path hreg hT x hx.1
    have hder := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurable.stronglyMeasurableAtFilter) hg.continuousAt
    have hder' := (hder.const_add x.1.2.1).hasDerivWithinAt (s := Icc (-T) T)
    simpa only [one_mul] using hder'.congr (fun s hs => hx.2 s hs) (hx.2 t ht)

private theorem solution_flowGraph {D : α → Set Plane} {d : α × Plane → ℝ}
    (hreg : ∀ a, ContinuousOn (fun p => d (a,p)) (D a))
    {T : ℝ} (hT : 0 ≤ T) {x : Inputs α} {y : ℝ → ℝ}
    (h₀ : y 0 = x.2.1)
    (hy : DirectedSolution (D x.1) (fun p => d (x.1,p)) x.2.2 1 (-T) T y) :
    ∃ f : Path T, (x,f) ∈ FlowGraph D d hT ∧ ∀ t ∈ Icc (-T) T,
      (pointOnPath hT x.2.2 f t).1 = y t := by
  have hcy : ContinuousOn y (Icc (-T) T) := fun t ht => (hy t ht).2.continuousWithinAt
  let f : Path T := ⟨fun t => y t.val, continuousOn_iff_continuous_restrict.mp hcy⟩
  have heq (t : ℝ) (ht : t ∈ Icc (-T) T) :
      pointOnPath hT x.2.2 f t = directedPoint x.2.2 1 y t := by
    rw [pointOnPath_of_mem _ _ _ ht]
    simp [f, directedPoint]
  have hstays (t : ℝ) : pointOnPath hT x.2.2 f t ∈ D x.1 := by
    let s := projIcc (-T) T (by linarith : -T ≤ T) t
    have he : pointOnPath hT x.2.2 f t = directedPoint x.2.2 1 y s.val := by
      simp only [pointOnPath,directedPoint,one_mul]
      rfl
    rw [he]
    exact (hy s.val s.property).1
  refine ⟨f, ⟨hstays,?_⟩,fun t ht => congrArg Prod.fst (heq t ht)⟩
  intro t ht
  let g := fun s => d (x.1, pointOnPath hT x.2.2 f s)
  have hg : Continuous g := continuous_along_path hreg hT (x,f) hstays
  have hs : uIcc (0 : ℝ) t ⊆ Icc (-T) T := uIcc_subset_Icc ⟨by linarith,hT⟩ ht
  have hInt : (∫ s in (0:ℝ)..t, g s) = y t-y 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcy.mono hs) _ (hg.intervalIntegrable _ _)
    intro s hs'
    have hsn : s ∈ Ioo (-T) T := by
      refine ⟨?_,?_⟩
      · exact lt_of_le_of_lt (hs (left_mem_Icc.mpr (min_le_max (a := 0) (b := t)))).1 hs'.1
      · exact lt_of_lt_of_le hs'.2 (hs (right_mem_Icc.mpr (min_le_max (a := 0) (b := t)))).2
    rw [show g s = d (x.1,directedPoint x.2.2 1 y s) by
      unfold g
      rw [heq s (Ioo_subset_Icc_self hsn)]]
    simpa only [one_mul] using ((hy s (Ioo_subset_Icc_self hsn)).2.hasDerivAt
      (Icc_mem_nhds hsn.1 hsn.2)).hasDerivWithinAt
  rw [show (pointOnPath hT x.2.2 f t).1 = y t by rw [heq t ht]; rfl]
  change y t = x.2.1 + _
  rw [hInt, h₀]
  ring

/-- Actual flow selection on the projection of the Borel graph of regular
solutions. The validity of a rational closed box is the coefficient event
tested by real quantifier elimination. -/
theorem exists_measurable_actual_flow
    {ι : Type*} [Countable ι] (K : ι → Set Plane)
    (hclosed : ∀ i, IsClosed (K i))
    (hbasis : ∀ U : Set Plane, IsOpen U → ∀ p ∈ U,
      ∃ i, p ∈ interior (K i) ∧ K i ⊆ U)
    (D : α → Set Plane) (hD : ∀ a, IsOpen (D a))
    (hmeas : ∀ i, MeasurableSet {a | K i ⊆ D a})
    {d : α × Plane → ℝ} (hd : Measurable d)
    (hreg : ∀ a p, p ∈ D a → ContDiffAt ℝ 1 (fun q => d (a,q)) p)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ S : Set (Inputs α), MeasurableSet S ∧
      ∃ eval : S × ℝ → ℝ, Measurable eval ∧
        (∀ x : S, eval (x,0) = x.val.2.1 ∧
          DirectedSolution (D x.val.1) (fun p => d (x.val.1,p)) x.val.2.2 1 (-T) T
            (fun t => eval (x,t))) ∧
        ∀ (x : Inputs α) (y : ℝ → ℝ), y 0 = x.2.1 →
          DirectedSolution (D x.1) (fun p => d (x.1,p)) x.2.2 1 (-T) T y → x ∈ S := by
  let G := FlowGraph D d hT
  have hc (a : α) : ContinuousOn (fun p => d (a,p)) (D a) := fun p hp =>
    (hreg a p hp).continuousAt.continuousWithinAt
  have hG : MeasurableSet G := flowGraph_measurable K hclosed hbasis D hD hmeas hd hc hT
  have hinj : InjOn Prod.fst G := by
    rintro ⟨x,f⟩ hf ⟨y,g⟩ hg he
    change x = y at he
    subst y
    have hs := flowGraph_solution hc hT hf
    have hs' := flowGraph_solution hc hT hg
    have hEq := signed_solution_unique hT (hreg x.1) hs.2 hs'.2 (hs.1.trans hs'.1.symm)
    congr 1
    ext t
    simpa only [pointOnPath_of_mem hT _ _ t.property] using hEq t.property
  let S := Prod.fst '' G
  have hS : MeasurableSet S := hG.image_of_measurable_injOn measurable_fst hinj
  let f : G → S := fun u => ⟨u.val.1, mem_image_of_mem Prod.fst u.property⟩
  have hfmeas : Measurable f := (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have hfb : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj a.property b.property (congrArg Subtype.val h))
    · rintro ⟨x, u, hu, hxu⟩
      exact ⟨⟨u,hu⟩,Subtype.ext hxu⟩
  let e := Equiv.ofBijective f hfb
  have he' : Measurable e.symm := by
    intro A hA
    have hAim := hG.subtype_image hA
    have hAm := hAim.image_of_measurable_injOn measurable_fst
      (hinj.mono (Subtype.coe_image_subset G A))
    convert measurable_subtype_coe hAm using 1
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · intro hx
      exact ⟨(e.symm x).val, ⟨e.symm x,hx,rfl⟩,
        congrArg Subtype.val (e.apply_symm_apply x)⟩
    · rintro ⟨u,⟨v,hA',rfl⟩,he⟩
      have hEq : e v = x := Subtype.ext he
      simpa only [← hEq, e.symm_apply_apply] using hA'
  let ev : S × ℝ → ℝ := fun z =>
    (pointOnPath hT z.1.val.2.2 (e.symm z.1).val.2 z.2).1
  have hEval : Measurable ev := measurable_fst.comp ((pointOnPath_continuous hT).measurable.comp
    (((((measurable_snd.comp measurable_snd).comp measurable_subtype_coe).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_subtype_coe).comp (he'.comp measurable_fst))).prodMk
        measurable_snd))
  refine ⟨S,hS,ev,hEval,?_,?_⟩
  · intro x
    have heq := congrArg Subtype.val (e.apply_symm_apply x)
    change (e.symm x).val.1 = x.val at heq
    simpa only [ev, ← heq] using flowGraph_solution hc hT (e.symm x).property
  · intro x y hy hs
    obtain ⟨g,hg,_⟩ := solution_flowGraph hc hT hy hs
    exact ⟨(x,g),hg,rfl⟩

end JointFlow

end PaperI.ShortProjectionCaps
