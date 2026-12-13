import PaperILean.ShortProjectionCapsFlow
import PaperILean.PublishedSemialgebraicSelection
import PaperILean.SelectedGraphMeasurability
import PaperILean.RealPolynomialDefinability

open Set Filter MeasureTheory Metric FirstOrder
open scoped Topology
open MvPolynomial

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def planarCoordinates (p : Plane) : Fin 2 → ℝ := ![p.1,p.2]

def planarPoint (p : Fin 2 → ℝ) : Plane := (p 0,p 1)

@[simp] theorem planarPoint_coordinates (p : Plane) :
    planarPoint (planarCoordinates p) = p := by simp [planarPoint,planarCoordinates]

@[simp] theorem planarCoordinates_point (p : Fin 2 → ℝ) :
    planarCoordinates (planarPoint p) = p := by
  funext i
  fin_cases i <;> simp [planarPoint,planarCoordinates]

theorem planarPoint_continuous : Continuous planarPoint :=
  (continuous_apply 0).prodMk (continuous_apply 1)

theorem planarCoordinates_continuous : Continuous planarCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i
  · simpa [planarCoordinates] using (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
  · simpa [planarCoordinates] using (continuous_snd : Continuous (Prod.snd : Plane → ℝ))

def planeFiber {ρ : Type*} (G : Set ((ρ ⊕ Fin 2) → ℝ)) (a : ρ → ℝ) : Set Plane :=
  {p | Sum.elim a (planarCoordinates p) ∈ G}

theorem planeFiber_nonempty {ρ : Type*} {G : Set ((ρ ⊕ Fin 2) → ℝ)}
    {a : ρ → ℝ} (ha : a ∈ projectionDomain G) : (planeFiber G a).Nonempty := by
  obtain ⟨p,hp⟩ := ha
  exact ⟨planarPoint p,by simpa [planeFiber] using hp⟩

private abbrev BoxParameters := (Fin 2 → ℚ) × (Fin 2 → ℚ)

private def rationalClosedBox (q : BoxParameters) : Set Plane :=
  Icc (q.1 0 : ℝ) (q.2 0 : ℝ) ×ˢ Icc (q.1 1 : ℝ) (q.2 1 : ℝ)

private theorem rationalClosedBox_isClosed (q : BoxParameters) :
    IsClosed (rationalClosedBox q) :=
  isClosed_Icc.prod isClosed_Icc

private theorem rationalClosedBox_basis (U : Set Plane) (hU : IsOpen U) (p : Plane) (hp : p∈U) :
    ∃ q : BoxParameters, p ∈ interior (rationalClosedBox q) ∧ rationalClosedBox q ⊆ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨l₀,hl₀,hl₀'⟩ := exists_rat_btwn (show p.1-ε<p.1 by linarith)
  obtain ⟨u₀,hu₀,hu₀'⟩ := exists_rat_btwn (show p.1<p.1+ε by linarith)
  obtain ⟨l₁,hl₁,hl₁'⟩ := exists_rat_btwn (show p.2-ε<p.2 by linarith)
  obtain ⟨u₁,hu₁,hu₁'⟩ := exists_rat_btwn (show p.2<p.2+ε by linarith)
  let q : BoxParameters := (![l₀,l₁],![u₀,u₁])
  let R := Ioo (l₀:ℝ) (u₀:ℝ) ×ˢ Ioo (l₁:ℝ) (u₁:ℝ)
  have hr : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hrsub : R ⊆ rationalClosedBox q := fun x hx =>
    ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩
  refine ⟨q, interior_maximal hrsub hr ⟨⟨hl₀',hu₀⟩,⟨hl₁',hu₁⟩⟩, ?_⟩
  intro x hx
  have hx' : (l₀:ℝ)≤x.1 ∧ x.1≤(u₀:ℝ) ∧ (l₁:ℝ)≤x.2 ∧ x.2≤(u₁:ℝ) :=
    ⟨hx.1.1,hx.1.2,hx.2.1,hx.2.2⟩
  apply hball
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨abs_lt.mpr ⟨by linarith [hx'.1],by linarith [hx'.2.1]⟩,
    abs_lt.mpr ⟨by linarith [hx'.2.2.1],by linarith [hx'.2.2.2]⟩⟩

private theorem rationalClosedBox_acceptable_borel
    (hQE : PublishedRealSemialgebraicity) {ρ : Type} [Fintype ρ]
    {G : Set ((ρ ⊕ Fin 2) → ℝ)} (hG : HasPolynomialSignDescription G)
    (q : BoxParameters) :
    MeasurableSet {a : ρ → ℝ | rationalClosedBox q ⊆ planeFiber G a} := by
  let lower (i : Fin 2) : MvPolynomial (ρ ⊕ Fin 2) ℝ := C (q.1 i : ℝ)
  let upper (i : Fin 2) : MvPolynomial (ρ ⊕ Fin 2) ℝ := C (q.2 i : ℝ)
  let x (i : Fin 2) : MvPolynomial (ρ ⊕ Fin 2) ℝ := X (Sum.inr i)
  have hbox := realDefinable_finite_all (fun i : Fin 2 =>
    (realPolynomial_le_definable (lower i) (x i)).inter
      (realPolynomial_le_definable (x i) (upper i)))
  have hdef := realDefinable_forall (hbox.compl.union (hasPolynomialSignDescription_definable hG))
  have hb := hasPolynomialSignDescription_borel (hQE.finite_sign_description _ hdef)
  have hb' : MeasurableSet {a : ρ → ℝ | ∀ z : Fin 2 → ℝ,
      (¬ ∀ i : Fin 2, (q.1 i : ℝ) ≤ z i ∧ z i ≤ (q.2 i : ℝ)) ∨ Sum.elim a z ∈ G} := by
    simpa only [← BorelSpace.measurable_eq,mem_setOf_eq,mem_union,mem_compl_iff,mem_inter_iff,lower,upper,x,eval_C,eval_X,
      Sum.elim_inr] using hb
  convert hb' using 1
  ext a
  simp only [mem_setOf_eq]
  constructor
  · intro ha z
    by_cases hz : ∀ i : Fin 2, (q.1 i : ℝ) ≤ z i ∧ z i ≤ (q.2 i : ℝ)
    · right
      have hp : planarPoint z ∈ rationalClosedBox q := ⟨hz 0,hz 1⟩
      have hh := ha hp
      simpa [planeFiber] using hh
    · exact Or.inl hz
  · intro ha p hp
    have hh : ∀ i : Fin 2,
        (q.1 i : ℝ) ≤ planarCoordinates p i ∧ planarCoordinates p i ≤ (q.2 i : ℝ) := by
      intro i
      fin_cases i
      · exact hp.1
      · exact hp.2
    exact (ha (planarCoordinates p)).resolve_left (not_not.mpr hh)

/-- The actual horizontal projection evaluated jointly in the original real
coefficient coordinates and the point to be transported. -/
theorem exists_measurable_semialgebraic_branch_flow
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {ρ : Type} [Fintype ρ] (G : Set ((ρ ⊕ Fin 2) → ℝ))
    (hG : HasPolynomialSignDescription G)
    (d : (ρ → ℝ) → Plane → ℝ)
    (hgraph : (univ : Set ℝ).Definable Language.ring
      (selectedFunctionGraph G (fun x => fun _ : Unit =>
        d (x ∘ Sum.inl) (planarPoint (x ∘ Sum.inr)))))
    (hopen : ∀ a, IsOpen (planeFiber G a))
    (hreg : ∀ a p, p∈planeFiber G a → ContDiffAt ℝ 1 (d a) p)
    {T : ℝ} (hT : 0≤T) :
    ∃ S : Set ((ρ → ℝ) × Plane), MeasurableSet S ∧
      ∃ F : S × ℝ → ℝ, Measurable F ∧
        (∀ x : S, F (x,0) = x.val.2.1 ∧
          DirectedSolution (planeFiber G x.val.1) (d x.val.1) x.val.2.2 1 (-T) T
            (fun t => F (x,t))) ∧
        ∀ (x : (ρ → ℝ) × Plane) (y : ℝ → ℝ), y 0 = x.2.1 →
          DirectedSolution (planeFiber G x.1) (d x.1) x.2.2 1 (-T) T y → x ∈ S := by
  classical
  let G' : Set ((ρ → ℝ) × Plane) := {x | x.2∈planeFiber G x.1}
  have hjoin : Measurable (fun x : (ρ → ℝ) × Plane => Sum.elim x.1 (planarCoordinates x.2)) :=
    continuous_sumElim_coordinates.measurable.comp
      (measurable_fst.prodMk (planarCoordinates_continuous.measurable.comp measurable_snd))
  have hG' : MeasurableSet G' := by
    have h : MeasurableSet G := by
      simpa only [← BorelSpace.measurable_eq] using hasPolynomialSignDescription_borel hG
    exact hjoin h
  let f : (ρ → ℝ) × Plane → ℝ := fun x => if x∈G' then d x.1 x.2 else 0
  have hf_eq (a : ρ → ℝ) (p : Plane) (hp : p∈planeFiber G a) : f (a,p) = d a p :=
    if_pos hp
  have hdG := published_measurable_selected_function hQE hHardt G _ hgraph
  let inj : G' → G := fun x => ⟨Sum.elim x.val.1 (planarCoordinates x.val.2),x.property⟩
  have hinj : Measurable inj := (hjoin.comp measurable_subtype_coe).subtype_mk
  have hdOn : Measurable (fun x : G' => d x.val.1 x.val.2) := by
    have hh := (measurable_pi_apply ()).comp (hdG.comp hinj)
    simpa [inj,Function.comp_def] using hh
  have hf : Measurable f := by
    have he := (MeasurableEmbedding.subtype_coe hG').measurable_extend hdOn
      (measurable_const (a := (0:ℝ)))
    have hEq : f = Function.extend Subtype.val (fun x : G' => d x.val.1 x.val.2) (fun _ => 0) := by
      funext x
      by_cases hx : x∈G'
      · rw [← show ((⟨x,hx⟩ : G') : (ρ → ℝ) × Plane) = x from rfl,
          Subtype.val_injective.extend_apply]
        exact if_pos hx
      · have hnr : x ∉ range (Subtype.val : G' → (ρ → ℝ) × Plane) :=
          by rintro ⟨x',rfl⟩; exact hx x'.property
        change f x = (Subtype.val : G' → (ρ → ℝ) × Plane).extend
          (fun p : G' => d p.val.1 p.val.2) (fun _ => 0) x
        rw [Function.extend_apply' _ _ _ hnr]
        exact if_neg hx
    exact hEq ▸ he
  have hfreg (a : ρ → ℝ) (p : Plane) (hp : p∈planeFiber G a) :
      ContDiffAt ℝ 1 (fun q => f (a,q)) p := by
    apply (hreg a p hp).congr_of_eventuallyEq
    filter_upwards [(hopen a).mem_nhds hp] with q hq
    exact hf_eq a q hq
  obtain ⟨S,hS,F,hF,hsol,hall⟩ := exists_measurable_actual_flow
    rationalClosedBox rationalClosedBox_isClosed rationalClosedBox_basis
    (planeFiber G) hopen (rationalClosedBox_acceptable_borel hQE hG) hf hfreg hT
  refine ⟨S,hS,F,hF,?_,?_⟩
  · intro x
    refine ⟨(hsol x).1, fun t ht => ?_⟩
    have h := (hsol x).2 t ht
    exact ⟨h.1, by simpa only [hf_eq _ _ h.1] using h.2⟩
  · intro x y hy hs
    apply hall x y hy
    intro t ht
    have h := hs t ht
    exact ⟨h.1,by simpa only [hf_eq _ _ h.1] using h.2⟩

/-- Pushing a countable dense family through a continuous image recovers
exactly the infimum and supremum, including open projected endpoints. -/
theorem endpoints_measurable
    {α : Type*} [MeasurableSpace α]
    (C : α → Set Plane) (f : α → Plane → ℝ)
    (fcont : ∀ a, ContinuousOn (f a) (C a))
    (g : ℕ → α → Plane) (hg : ∀ n a, g n a ∈ C a)
    (hdense : ∀ a, C a ⊆ closure (range fun n => g n a))
    (hBorel : ∀ n, Measurable (fun a => f a (g n a)))
    (hlo : ∀ a, BddBelow (f a '' C a)) (hhi : ∀ a, BddAbove (f a '' C a)) :
    Measurable (fun a => sInf (f a '' C a)) ∧
    Measurable (fun a => sSup (f a '' C a)) := by
  have hd (a : α) : f a '' C a ⊆ closure (range fun n => f a (g n a)) := by
    rintro _ ⟨p,hp,rfl⟩
    have hs : range (fun n => g n a) ⊆ C a := by rintro _ ⟨n,rfl⟩; exact hg n a
    have he := ((fcont a p hp).mono hs).mem_closure_image (hdense a hp)
    change f a p ∈ closure (range (f a ∘ fun n => g n a))
    rwa [range_comp]
  have hn (a : α) : (f a '' C a).Nonempty := ⟨f a (g 0 a),⟨g 0 a,hg 0 a,rfl⟩⟩
  have hi (a : α) (t : ℝ) : sInf (f a '' C a) < t ↔ ∃ n, f a (g n a)<t := by
    rw [csInf_lt_iff (hlo a) (hn a)]
    constructor
    · rintro ⟨p,hp,hpt⟩
      have hh := mem_closure_iff_nhds.mp (hd a hp) (Iio t) (Iio_mem_nhds hpt)
      obtain ⟨y,hy,⟨n,rfl⟩⟩ := hh
      exact ⟨n,hy⟩
    · rintro ⟨n,hn'⟩
      exact ⟨_,⟨_,hg n a,rfl⟩,hn'⟩
  have hs (a : α) (t : ℝ) : t < sSup (f a '' C a) ↔ ∃ n, t<f a (g n a) := by
    rw [lt_csSup_iff (hhi a) (hn a)]
    constructor
    · rintro ⟨p,hp,hpt⟩
      have hh := mem_closure_iff_nhds.mp (hd a hp) (Ioi t) (Ioi_mem_nhds hpt)
      obtain ⟨y,hy,⟨n,rfl⟩⟩ := hh
      exact ⟨n,hy⟩
    · rintro ⟨n,hn'⟩
      exact ⟨_,⟨_,hg n a,rfl⟩,hn'⟩
  constructor
  · apply measurable_of_Iio
    intro t
    have he : (fun a => sInf (f a '' C a)) ⁻¹' Iio t =
        ⋃ n : ℕ, (fun a => f a (g n a)) ⁻¹' Iio t := by
      ext a
      simp only [mem_preimage,mem_Iio,mem_iUnion]
      exact hi a t
    rw [he]
    exact MeasurableSet.iUnion (fun n => hBorel n measurableSet_Iio)
  · apply measurable_of_Ioi
    intro t
    have he : (fun a => sSup (f a '' C a)) ⁻¹' Ioi t =
        ⋃ n : ℕ, (fun a => f a (g n a)) ⁻¹' Ioi t := by
      ext a
      simp only [mem_preimage,mem_Ioi,mem_iUnion]
      exact hs a t
    rw [he]
    exact MeasurableSet.iUnion (fun n => hBorel n measurableSet_Ioi)

theorem endpoints_measurable_of_joint
    {α : Type*} [MeasurableSpace α] (C : α → Set Plane)
    (f : α → Plane → ℝ)
    (hf : Measurable (fun z : {z : α × Plane | z.2∈C z.1} => f z.val.1 z.val.2))
    (hcont : ∀ a, ContinuousOn (f a) (C a))
    (g : ℕ → α → Plane) (hg : ∀ n, Measurable (g n))
    (hmem : ∀ n a, g n a∈C a)
    (hdense : ∀ a, C a ⊆ closure (range fun n => g n a))
    (hlo : ∀ a, BddBelow (f a '' C a)) (hhi : ∀ a, BddAbove (f a '' C a)) :
    Measurable (fun a => sInf (f a '' C a)) ∧
    Measurable (fun a => sSup (f a '' C a)) := by
  have hBorel (n : ℕ) : Measurable (fun a => f a (g n a)) := by
    let z : α → {z : α × Plane | z.2∈C z.1} := fun a => ⟨(a,g n a),hmem n a⟩
    have hz : Measurable z := (measurable_id.prodMk (hg n)).subtype_mk
    exact hf.comp hz
  exact endpoints_measurable C f hcont g hmem hdense hBorel hlo hhi

private def rationalOpenBox (q : BoxParameters) : Set Plane :=
  Ioo (q.1 0 : ℝ) (q.2 0 : ℝ) ×ˢ Ioo (q.1 1 : ℝ) (q.2 1 : ℝ)

private theorem rationalOpenBox_basis (U : Set Plane) (hU : IsOpen U) (p : Plane) (hp : p∈U) :
    ∃ q : BoxParameters, p∈rationalOpenBox q ∧ rationalOpenBox q ⊆ U := by
  obtain ⟨q,hp',hsub⟩ := rationalClosedBox_basis U hU p hp
  have he : interior (rationalClosedBox q) = rationalOpenBox q := by
    rw [rationalClosedBox,rationalOpenBox,interior_prod_eq,interior_Icc,interior_Icc]
  rw [he] at hp'
  exact ⟨q,hp',fun _ hx => hsub ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩⟩

private def restrictToBox {ρ : Type*} (G : Set ((ρ ⊕ Fin 2) → ℝ)) (q : BoxParameters) :
    Set ((ρ ⊕ Fin 2) → ℝ) :=
  {x | x ∈ G ∧ planarPoint (x ∘ Sum.inr) ∈ rationalOpenBox q}

private theorem restrictToBox_format (hQE : PublishedRealSemialgebraicity)
    {ρ : Type} [Fintype ρ] {G : Set ((ρ ⊕ Fin 2) → ℝ)} (hG : HasPolynomialSignDescription G)
    (q : BoxParameters) : HasPolynomialSignDescription (restrictToBox G q) := by
  let lower (i : Fin 2) : MvPolynomial (ρ ⊕ Fin 2) ℝ := C (q.1 i : ℝ)
  let upper (i : Fin 2) : MvPolynomial (ρ ⊕ Fin 2) ℝ := C (q.2 i : ℝ)
  let x (i : Fin 2) : MvPolynomial (ρ ⊕ Fin 2) ℝ := X (Sum.inr i)
  have hbox := realDefinable_finite_all (fun i : Fin 2 =>
    (realPolynomial_lt_definable (lower i) (x i)).inter
      (realPolynomial_lt_definable (x i) (upper i)))
  apply hQE.finite_sign_description
  convert (hasPolynomialSignDescription_definable hG).inter hbox using 1
  ext p
  simp only [restrictToBox,mem_inter_iff,mem_setOf_eq,lower,upper,x,eval_C,eval_X,
    planarPoint,Function.comp_apply,rationalOpenBox,mem_prod,mem_Ioo]
  rw [Fin.forall_fin_two]

theorem exists_borel_dense_corridor_points
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {ρ : Type} [Fintype ρ] (G : Set ((ρ ⊕ Fin 2) → ℝ)) (hG : HasPolynomialSignDescription G) :
    ∃ g : ℕ → projectionDomain G → Plane, (∀ n, Measurable (g n)) ∧
      (∀ n a, g n a ∈ planeFiber G a.val) ∧
      ∀ a, planeFiber G a.val ⊆ closure (range fun n => g n a) := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat BoxParameters
  obtain ⟨base,hbase,hbaseG⟩ := published_semialgebraic_borel_selection hQE hHardt G hG
  let Gq (n : ℕ) := restrictToBox G (q n)
  have hformat (n : ℕ) : HasPolynomialSignDescription (Gq n) :=
    restrictToBox_format hQE hG _
  choose g hg hgG using fun n =>
    published_semialgebraic_borel_selection hQE hHardt (Gq n) (hformat n)
  let D (n : ℕ) : Set (projectionDomain G) := {a | a.val ∈ projectionDomain (Gq n)}
  have hD (n : ℕ) : MeasurableSet (D n) := by
    apply measurable_subtype_coe
    simpa only [← BorelSpace.measurable_eq] using
      hasPolynomialSignDescription_borel (published_real_projection_has_sign_description hQE
        (hasPolynomialSignDescription_definable (hformat n)))
  let inc (n : ℕ) : D n → projectionDomain (Gq n) :=
    fun x => ⟨x.val.val,x.property⟩
  have hinc (n : ℕ) : Measurable (inc n) :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let site (n : ℕ) : projectionDomain G → Plane := Function.extend Subtype.val
    (fun x : D n => planarPoint (g n (inc n x))) (fun a => planarPoint (base a))
  have hsite (n : ℕ) : Measurable (site n) :=
    (MeasurableEmbedding.subtype_coe (hD n)).measurable_extend
      (planarPoint_continuous.measurable.comp ((hg n).comp (hinc n)))
      (planarPoint_continuous.measurable.comp hbase)
  have hhit (n : ℕ) (a : projectionDomain G) (ha : a∈D n) :
      site n a ∈ planeFiber G a.val ∧ site n a ∈ rationalOpenBox (q n) := by
    let x : D n := ⟨a,ha⟩
    have hga := hgG n (inc n x)
    have hval : site n a = planarPoint (g n (inc n x)) :=
      Subtype.val_injective.extend_apply _ _ x
    rw [hval]
    constructor
    · simpa [planeFiber,inc,x] using hga.1
    · simpa [restrictToBox,Gq,Function.comp_def] using hga.2
  have hmem (n : ℕ) (a : projectionDomain G) : site n a ∈ planeFiber G a.val := by
    by_cases h : a∈D n
    · exact (hhit n a h).1
    · have he : a ∉ range (Subtype.val : D n → projectionDomain G) :=
        by rintro ⟨a',rfl⟩; exact h a'.property
      unfold site
      rw [Function.extend_apply' _ _ _ he]
      simpa [planeFiber] using hbaseG a
  refine ⟨site,hsite,hmem,?_⟩
  intro a p hp
  apply mem_closure_iff_nhds'.mpr
  intro U hU
  obtain ⟨V,hVU,hVo,hpV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨box,hbox,hboxV⟩ := rationalOpenBox_basis V hVo p hpV
  obtain ⟨n,rfl⟩ := hq box
  have ha : a ∈ D n := ⟨planarCoordinates p,by
    refine ⟨hp,?_⟩
    simpa [Function.comp_def] using hbox⟩
  exact ⟨⟨site n a,⟨n,rfl⟩⟩,hVU (hboxV (hhit n a ha).2)⟩

end PaperI.ShortProjectionCaps
