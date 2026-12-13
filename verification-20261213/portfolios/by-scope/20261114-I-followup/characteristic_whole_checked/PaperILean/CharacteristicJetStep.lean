import PaperILean.CharacteristicRelativeGraphs

noncomputable section

namespace PaperI.Characteristic

open Set Filter FirstOrder BoundedCharacteristic GoodStrips
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Exactly one of the finite Nash pieces is selected at each point. -/
private def firstPiece {α : Type} {n : ℕ} (W : Fin n → Set (α → ℝ)) (i : Fin n) :
    Set (α → ℝ) :=
  {v | v ∈ W i ∧ ∀ j : Fin n, j < i → v ∉ W j}

private theorem firstPiece_definable {α : Type} [Finite α] {n : ℕ}
    {W : Fin n → Set (α → ℝ)} (hW : ∀ i, RealDefinable (W i)) (i : Fin n) :
    RealDefinable (firstPiece W i) := by
  apply (hW i).inter
  apply realDefinable_finite_all
  intro j
  by_cases hij : j < i
  · simpa only [hij,true_implies] using (hW j).compl
  · simpa only [hij,false_implies,Set.setOf_true] using
      (definable_univ : RealDefinable (univ : Set (α → ℝ)))

private theorem firstPiece_unique {α : Type} {n : ℕ} {W : Fin n → Set (α → ℝ)}
    {v : α → ℝ} {i j : Fin n} (hi : v ∈ firstPiece W i) (hj : v ∈ firstPiece W j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.2 i h hi.1).elim
  · exact h
  · exact (hi.2 j h hj.1).elim

private theorem firstPiece_exists {α : Type} {n : ℕ} {W : Fin n → Set (α → ℝ)}
    {v : α → ℝ} (h : ∃ i, v ∈ W i) : ∃ i, v ∈ firstPiece W i := by
  classical
  obtain ⟨i,hi,hm⟩ := (Finset.univ.filter (fun j => v ∈ W j)).exists_min_image id
    (by obtain ⟨j,hj⟩ := h; exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩)
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  intro j hj hw
  exact (not_le_of_gt hj) (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hw⟩))

private theorem definable_finite_union {α : Type} {ι : Type} [Finite α] [Fintype ι]
    {S : ι → Set (α → ℝ)} (hS : ∀ i, RealDefinable (S i)) :
    RealDefinable (⋃ i, S i) := by
  classical
  convert (realDefinable_finite_all (fun i => (hS i).compl)).compl using 1
  ext v
  simp only [mem_iUnion,mem_compl_iff,mem_setOf_eq,not_forall,not_not]

private def fiberVector {α : Type} (p : α → ℝ) (x : Plane) : α ⊕ Fin 2 → ℝ :=
  Sum.elim p ![x.1,x.2]

private theorem analyticAt_fiberVector {α : Type} [Fintype α] (p : α → ℝ) (x : Plane) :
    AnalyticAt ℝ (fiberVector p) x := by
  apply AnalyticAt.pi
  intro i
  rcases i with i | i
  · exact analyticAt_const
  · fin_cases i
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt x
    · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt x

private theorem relativeDifferential_exists_from_extension
    {f : Plane → ℝ} {S : Set Plane} {x : Plane} (hx : x ∈ S)
    (he : ∃ g : Plane → ℝ, AnalyticAt ℝ g x ∧ ∀ᶠ z in 𝓝 x, z ∈ S → g z = f z) :
    ∃ A B, RelativeDifferential f S x A B := by
  obtain ⟨g,hg,heq⟩ := he
  let D := fderiv ℝ g x
  refine ⟨D (1,0),D (0,1),?_⟩
  rw [relativeDifferential_iff_hasFDerivWithinAt,relativeLinearForm_eta]
  have heq' : g =ᶠ[𝓝[S] x] f :=
    eventually_nhdsWithin_iff.mpr heq
  exact heq'.hasFDerivWithinAt_iff_of_mem hx |>.mp
    (hg.differentiableAt.hasFDerivAt.hasFDerivWithinAt)

private theorem plane_piece_local_extension {α : Type} [Fintype α]
    (G : Set (α ⊕ Fin 3 → ℝ)) (V : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ)
    (hExt : HasLocalAnalyticExtensionOn (uniqueGraphValue (planeGraphAsUnit G)) V)
    {x : Plane} (hx : x ∈ planeFamilyFiber V p) :
    ∃ g : Plane → ℝ, AnalyticAt ℝ g x ∧
      ∀ᶠ z in 𝓝 x, z ∈ planeFamilyFiber V p → g z = planeGraphValue G p z := by
  obtain ⟨h,hh,hlocal⟩ := hExt (fiberVector p x) hx
  have hψ := analyticAt_fiberVector p x
  exact ⟨h ∘ fiberVector p,hh.comp hψ,hψ.continuousAt.eventually hlocal⟩

theorem piecewisePlaneGraph_smooth_pullback {α : Type} [Fintype α]
    (G : Set (α ⊕ Fin 3 → ℝ)) (V : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ)
    (hExt : HasLocalAnalyticExtensionOn (uniqueGraphValue (planeGraphAsUnit G)) V)
    (y g : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (hy : ContDiffAt ℝ n (fun u => (y u,u)) t)
    (hV : ∀ᶠ u in 𝓝 t, (y u,u) ∈ planeFamilyFiber V p)
    (hEq : ∀ᶠ u in 𝓝 t, g u = planeGraphValue G p (y u,u)) :
    ContDiffAt ℝ n g t := by
  obtain ⟨f,hf,hlocal⟩ := plane_piece_local_extension G V p hExt
    (Filter.Eventually.self_of_nhds (p := fun u : ℝ => (y u,u) ∈ planeFamilyFiber V p) hV)
  have hComp : ContDiffAt ℝ n (fun u => f (y u,u)) t :=
    (hf.contDiffAt (n := (n : WithTop ℕ∞))).comp (f := fun u : ℝ => (y u,u)) t hy
  apply hComp.congr_of_eventuallyEq
  filter_upwards [hy.continuousAt.eventually hlocal,hV,hEq] with u hu hVu he
  exact he.trans (hu hVu).symm

/-- One derivative step on a finite partition constructed before specializing
any coefficients or curve. It also gives smoothness of the actual readout
where the path lies locally in one piece with an actual unique value. -/
theorem published_relative_jet_step
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (L G : Set (α ⊕ Fin 3 → ℝ))
    (hL : RealDefinable L) (hG : RealDefinable G) :
    ∃ (m : ℕ) (V : Fin m → Set (α ⊕ Fin 2 → ℝ)) (G' : Set (α ⊕ Fin 3 → ℝ)),
      (∀ i, RealDefinable (V i)) ∧ RealDefinable G' ∧
      (∀ (p : α → ℝ) (x : Plane) (z : ℝ),
        (∀ w, Sum.elim p ![x.1,x.2,w] ∈ G ↔ w = z) →
        ∃ i, x ∈ planeFamilyFiber (V i) p) ∧
      ∀ (p : α → ℝ) (d : Plane → ℝ) (y g : ℝ → ℝ) (t : ℝ) (i : Fin m),
        HasDerivAt y (d (y t,t)) t →
        (∀ z, Sum.elim p ![t,y t,z] ∈ L ↔ z = d (y t,t)) →
        (∀ᶠ u in 𝓝 t, (y u,u) ∈ planeFamilyFiber (V i) p) →
        (∀ᶠ u in 𝓝 t, ∀ z, Sum.elim p ![y u,u,z] ∈ G ↔ z = g u) →
        ((∀ z, Sum.elim p ![y t,t,z] ∈ G' ↔ z = deriv g t) ∧
          ∀ n : ℕ, ContDiffAt ℝ n (fun u => (y u,u)) t → ContDiffAt ℝ n g t) := by
  classical
  letI := Fintype.ofFinite α
  let A := planeGraphAsUnit G
  have hA := planeGraphAsUnit_definable hG
  have hsign := hQE.finite_sign_description _ (uniqueGraphRelation_definable hA)
  rw [uniqueGraphRelation_eq_graph] at hsign
  obtain ⟨m,W,hW,hCover⟩ := hNash.finite_analytic_pieces _ _ _ hsign
  let V := firstPiece W
  have hV (i : Fin m) := firstPiece_definable (fun j => hasPolynomialSignDescription_definable (hW j).1) i
  have hVD (i : Fin m) : V i ⊆ uniqueGraphDomain A := fun _ hx => (hW i).2.1 hx.1
  have hVE (i : Fin m) : HasLocalAnalyticExtensionOn (uniqueGraphValue A) (V i) :=
    fun x hx => by
      obtain ⟨g,hg,he⟩ := (hW i).2.2 x hx.1
      exact ⟨g,hg,he.mono (fun z hz hzi => hz hzi.1)⟩
  let G' := ⋃ i, relativeDerivativeGraph (V i) G L
  refine ⟨m,V,G',hV,definable_finite_union (fun i => relativeDerivativeGraph_definable (hV i) hG hL),?_,?_⟩
  · intro p x z hz
    have h := (uniquePlaneGraphValue G p x z hz).1
    exact firstPiece_exists (hCover _ h)
  · intro p d y g t i hy hField hlocal hGraph
    let x := (y t,t)
    have hx : x ∈ planeFamilyFiber (V i) p := by
      change (y t,t) ∈ planeFamilyFiber (V i) p
      exact Filter.Eventually.self_of_nhds
        (p := fun u : ℝ => (y u,u) ∈ planeFamilyFiber (V i) p) hlocal
    have hR : RealizesOn G p (planeGraphValue G p) (planeFamilyFiber (V i) p) :=
      fun z hz => planeGraphValue_realizesOn G p z (hVD i hz)
    have hEq : ∀ᶠ u in 𝓝 t, g u = planeGraphValue G p (y u,u) :=
      hGraph.mono (fun u hu => (uniquePlaneGraphValue G p (y u,u) (g u) hu).2.symm)
    have hDeriv {A B : ℝ} (h : RelativeDifferential (planeGraphValue G p)
        (planeFamilyFiber (V i) p) x A B) : HasDerivAt g (A * d x + B) t :=
      (relativeDifferential_reads_trajectory h hy hlocal).congr_of_eventuallyEq hEq
    refine ⟨?_,fun n hn => piecewisePlaneGraph_smooth_pullback G (V i) p (hVE i) y g n t hn hlocal hEq⟩
    intro z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      have hq : x ∈ planeFamilyFiber (V j) p := by
        obtain ⟨q,hq,_,_,_,_⟩ := hj
        exact hq
      have he : i = j := firstPiece_unique hx hq
      subst j
      obtain ⟨A,B,hRel,hz⟩ := (relativeDerivativeGraph_realize (V i) G L p
        (planeGraphValue G p) d hR hx hField z).mp hj
      exact hz.trans (hDeriv hRel).deriv.symm
    · intro hz
      obtain ⟨A,B,hRel⟩ := relativeDifferential_exists_from_extension hx
        (plane_piece_local_extension G (V i) p (hVE i) hx)
      exact mem_iUnion.mpr ⟨i,(relativeDerivativeGraph_realize (V i) G L p
        (planeGraphValue G p) d hR hx hField z).mpr
          ⟨A,B,hRel,hz.trans (hDeriv hRel).deriv⟩⟩

end PaperI.Characteristic
