import PaperILean.CharacteristicBoundaryGraphs
import PaperILean.CharacteristicGraphIntervals
import PaperILean.PublishedUniformAnalyticCuts

noncomputable section

namespace PaperI.Characteristic

open Set Filter FirstOrder CorridorBands BoundedCharacteristic
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The positive and negative actual residual conditions as scalar truth sets.
The first-order coordinates of the field relation are (time, height, value). -/
def residualSignLocus {α : Type} (G : Set (α ⊕ Fin 2 → ℝ))
    (L : Set (α ⊕ Fin 3 → ℝ)) (positive : Bool) : Set (α ⊕ Unit → ℝ) :=
  {v | ∃ z : Unit → ℝ,
    Sum.elim v z ∈ residualGraph G L ∧
      (if positive then z () < 0 else 0 < z ())}

theorem residualSignLocus_definable {α : Type} [Finite α]
    {G : Set (α ⊕ Fin 2 → ℝ)} {L : Set (α ⊕ Fin 3 → ℝ)}
    (hG : RealDefinable G) (hL : RealDefinable L) (positive : Bool) :
    RealDefinable (residualSignLocus G L positive) := by
  have ht : RealDefinable {v : (α ⊕ Unit) ⊕ Unit → ℝ |
    if positive then v (Sum.inr ()) < 0 else 0 < v (Sum.inr ())} := by
    cases positive
    · simpa only [Bool.false_eq_true,if_false,MvPolynomial.eval_X,map_zero] using
        realPolynomial_lt_definable 0 (MvPolynomial.X (Sum.inr () : (α ⊕ Unit) ⊕ Unit))
    · simpa only [if_true,MvPolynomial.eval_X,map_zero] using
        realPolynomial_lt_definable (MvPolynomial.X (Sum.inr () : (α ⊕ Unit) ⊕ Unit)) 0
  exact realDefinable_exists ((residualGraph_definable hG hL).inter ht)

private theorem residualGraph_realize_local
    {α : Type} (G : Set (α ⊕ Fin 2 → ℝ)) (L : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (d : Plane → ℝ) (ψ : ℝ → ℝ) (t x : ℝ)
    (hG : ∀ᶠ u in 𝓝 t, ∀ z, Sum.elim p ![u,z] ∈ G ↔ z = ψ u)
    (hL : ∀ z, Sum.elim p ![t,ψ t,z] ∈ L ↔ z = d (ψ t,t))
    (hψ : DifferentiableAt ℝ ψ t) :
    Sum.elim (Sum.elim p (fun _ : Unit => t)) (fun _ : Unit => x) ∈ residualGraph G L ↔
      x = deriv ψ t - d (ψ t,t) := by
  have ht := Filter.Eventually.self_of_nhds hG
  have hd (m : ℝ) : Sum.elim p ![t,m] ∈ graphDerivativeRelation G ↔ m = deriv ψ t := by
    rw [graphDerivativeRelation_realize_iff_of_local_graph G p ψ t m hG]
    exact ⟨fun h => h.deriv.symm,fun h => h ▸ hψ.hasDerivAt⟩
  change (∃ z : Fin 3 → ℝ, Sum.elim p ![t,z 0] ∈ G ∧
    Sum.elim p ![t,z 1] ∈ graphDerivativeRelation G ∧
    Sum.elim p ![t,z 0,z 2] ∈ L ∧ x = z 1-z 2) ↔ _
  constructor
  · rintro ⟨z,h₀,h₁,h₂,hx⟩
    have he₀ := (ht _).mp h₀
    have he₁ := (hd _).mp h₁
    rw [he₀] at h₂
    exact hx.trans (congrArg₂ (· - ·) he₁ ((hL _).mp h₂))
  · intro h
    exact ⟨![ψ t,deriv ψ t,d (ψ t,t)],(ht _).mpr rfl,(hd _).mpr rfl,(hL _).mpr rfl,h⟩

theorem residualSignLocus_realize_local
    {α : Type} (G : Set (α ⊕ Fin 2 → ℝ)) (L : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (d : Plane → ℝ) (ψ : ℝ → ℝ) (t : ℝ) (positive : Bool)
    (hG : ∀ᶠ u in 𝓝 t, ∀ z, Sum.elim p ![u,z] ∈ G ↔ z = ψ u)
    (hL : ∀ z, Sum.elim p ![t,ψ t,z] ∈ L ↔ z = d (ψ t,t))
    (hψ : DifferentiableAt ℝ ψ t) :
    t ∈ scalarProjectionFiber (residualSignLocus G L positive) p ↔
      if positive then 0 < d (ψ t,t) - deriv ψ t else d (ψ t,t) - deriv ψ t < 0 := by
  change (∃ z : Unit → ℝ, Sum.elim (Sum.elim p (fun _ : Unit => t)) z ∈
    residualGraph G L ∧ (if positive then z () < 0 else 0 < z ())) ↔ _
  have h (z : Unit → ℝ) : Sum.elim (Sum.elim p (fun _ : Unit => t)) z ∈ residualGraph G L ↔
      z () = deriv ψ t - d (ψ t,t) := by
    have he : (fun _ : Unit => z ()) = z := by funext q; cases q; rfl
    have hr := residualGraph_realize_local G L p d ψ t (z ()) hG hL hψ
    rwa [he] at hr
  constructor
  · rintro ⟨z,hz,hs⟩
    rw [(h z).mp hz] at hs
    cases positive <;> simp only [if_true,Bool.false_eq_true,if_false] at hs ⊢ <;> linarith
  · intro hs
    refine ⟨fun _ => deriv ψ t - d (ψ t,t),(h _).mpr rfl,?_⟩
    cases positive <;> simp only [if_true,Bool.false_eq_true,if_false] at hs ⊢ <;> linarith

/-- Accumulate a finite set of exceptional times and a second cut set. -/
theorem merge_cuts {ι : Type} [Fintype ι] (bad : ι → Set ℝ) (K : ι → ℕ)
    (hfin : ∀ i, (bad i).Finite) (hcard : ∀ i, Nat.card (bad i) ≤ K i)
    {a b : ℝ} {C : Finset ℝ} (ha : a ∈ C)
    (hC : ∀ c ∈ C, c ∈ Icc a b) :
    ∃ E : Finset ℝ, C ⊆ E ∧ (∀ c ∈ E, c ∈ Icc a b) ∧
      E.card ≤ C.card + (2 + ∑ i, K i) ∧
      ∀ u ∈ E, ∀ v ∈ E, u < v → (∀ c ∈ E, c ∉ Ioo u v) →
        ∀ i x, x ∈ Ioo u v → x ∉ bad i := by
  classical
  obtain ⟨F, hFa, hFb, hF, hFcard, hAvoid⟩ :=
    exists_interval_cut_set_of_finite_bad_sets bad K hfin hcard ((hC a ha).2)
  let E := C ∪ F
  have hCE : C ⊆ E := Finset.subset_union_left
  have hFE : F ⊆ E := Finset.subset_union_right
  have hE : ∀ c ∈ E, c ∈ Icc a b := fun c hc =>
    (Finset.mem_union.mp hc).elim (hC c) (hF c)
  refine ⟨E,hCE,hE,(Finset.card_union_le C F).trans (Nat.add_le_add_left hFcard _),?_⟩
  intro u hu v hv huv hgap
  obtain ⟨l,hl,r,hr,hlu,hvr,hlr,hg⟩ := exists_consecutive_cuts_containing F hFa hFb
    (hE u hu).1 (hE v hv).2 huv (fun c hc => hgap c (hFE hc))
  intro i x hx
  exact hAvoid l hl r hr hlr hg i x (Ioo_subset_Ioo hlu hvr hx)

/-- Uniform graph comparison for a jointly described graph (possibly undefined
outside its graph base) against a genuine time-parametrized solution. The field
relation is only read at points inside its regular open branch. -/
theorem published_uniform_graph_comparison_cuts
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (D : Set (α ⊕ Fin 2 → ℝ))
    (L : Set (α ⊕ Fin 3 → ℝ)) (A : Set (α ⊕ Fin 2 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hA : RealDefinable A) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (d : Plane → ℝ) (y : ℝ → ℝ) (a b : ℝ)
      (B : Set ℝ) (ψ : ℝ → ℝ),
      a ≤ b → (frontier B).Finite → Nat.card (frontier B) ≤ 2 →
      (∀ t ∈ B, ∀ z, Sum.elim p ![t,z] ∈ A ↔ z = ψ t) →
      (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
      (∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x) →
      (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
      ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ (∀ c ∈ C, c ∈ Icc a b) ∧ C.card ≤ K ∧
        ∀ u ∈ C, ∀ v ∈ C, u < v → (∀ c ∈ C, c ∉ Ioo u v) →
          Ioo u v ⊆ Bᶜ ∨ (Ioo u v ⊆ B ∧ ConstantComparisonOn y ψ (Ioo u v)) := by
  classical
  let G := totalUniqueGraph A
  have hG := totalUniqueGraph_definable hA
  let Q : Fin 3 → Set ((α ⊕ Unit) → ℝ) :=
    ![onScalarGraph D G,residualSignLocus G L true,residualSignLocus G L false]
  have hQ (i : Fin 3) : RealDefinable (Q i) := by
    fin_cases i
    · exact onScalarGraph_definable hD hG
    · exact residualSignLocus_definable hG hL true
    · exact residualSignLocus_definable hG hL false
  obtain ⟨K₀,hAnalytic⟩ := published_uniform_analytic_cut_sets hCell hHardt hQE hNash G hG
  choose N hN using (fun i =>
    published_scalar_fiber_frontier_card_bound hCell hHardt hQE (Q i)
      (hQE.finite_sign_description _ (hQ i)))
  let K : Option (Fin 3) → ℕ := fun j => j.elim 2 N
  refine ⟨2 * (K₀ + (2 + ∑ i, K i)),?_⟩
  intro p d y a b B ψ hab hBfin hBcard hAψ hField hReg hODE
  let φ := scalarGraphValue A p
  have hφ (t : ℝ) (ht : t ∈ B) : φ t = ψ t :=
    scalarGraphValue_eq _ _ _ _ (hAψ t ht)
  obtain ⟨C,ha,hb,hC,hAin,hCcard⟩ := hAnalytic p φ a b hab (fun t _ z =>
    totalUniqueGraph_realize A p t z)
  let bad : Option (Fin 3) → Set ℝ := fun i =>
    i.elim (frontier B) (fun j => frontier (scalarProjectionFiber (Q j) p))
  have hfinite (i : Option (Fin 3)) : (bad i).Finite := by
    cases i with
    | none => exact hBfin
    | some j => exact (hN j p).1
  have hCard (i : Option (Fin 3)) : Nat.card (bad i) ≤ K i := by
    cases i with
    | none => exact hBcard
    | some j => exact (hN j p).2
  obtain ⟨E,hCE,hE,hEcard,hAvoid⟩ := merge_cuts bad K hfinite hCard ha hC
  have hcase : ∀ u ∈ E, ∀ v ∈ E, u < v → (∀ c ∈ E, c ∉ Ioo u v) →
      Ioo u v ⊆ Bᶜ ∨ (Ioo u v ⊆ B ∧ DifferentiableOn ℝ ψ (Ioo u v) ∧
        GraphComparisonCase (planeFamilyFiber D p) d ψ (Ioo u v)) := by
    intro u hu v hv huv hgap
    have hAvoid' := hAvoid u hu v hv huv hgap
    rcases preconnected_subset_or_subset_compl_of_avoids_frontier isPreconnected_Ioo
        (hAvoid' none) with hBin | hBout
    · have hAnal : AnalyticOnNhd ℝ φ (Ioo u v) := by
        obtain ⟨l,hl,r,hr,hlu,hvr,hlr,hg⟩ := exists_consecutive_cuts_containing C ha hb
          (hE u hu).1 (hE v hv).2 huv (fun c hc => hgap c (hCE hc))
        exact (hAin l hl r hr hlr hg).mono (Ioo_subset_Ioo hlu hvr)
      have hDiff (t : ℝ) (ht : t ∈ Ioo u v) : DifferentiableAt ℝ ψ t := by
        have he : φ =ᶠ[𝓝 t] ψ := (isOpen_Ioo.eventually_mem ht).mono
          (fun t ht => hφ t (hBin ht))
        exact ((hAnal t ht).congr he).differentiableAt
      refine Or.inr ⟨hBin,fun t ht => (hDiff t ht).differentiableWithinAt,?_⟩
      have hs (i : Fin 3) : Ioo u v ⊆ scalarProjectionFiber (Q i) p ∨
          Ioo u v ⊆ (scalarProjectionFiber (Q i) p)ᶜ :=
        preconnected_subset_or_subset_compl_of_avoids_frontier isPreconnected_Ioo
          (hAvoid' (some i))
      have hr (t : ℝ) (ht : t ∈ Ioo u v) :
          t ∈ scalarProjectionFiber (Q 0) p ↔ (ψ t,t) ∈ planeFamilyFiber D p := by
        change t ∈ scalarProjectionFiber (onScalarGraph D (totalUniqueGraph A)) p ↔ _
        have he : scalarGraphValue A p t = ψ t := hφ t (hBin ht)
        simpa only [he] using onScalarGraph_realize D A p t
      rcases hs 0 with hIn | hOut
      · have hMem (t : ℝ) (ht : t ∈ Ioo u v) := (hr t ht).mp (hIn ht)
        have hGraph (t : ℝ) (ht : t ∈ Ioo u v) :
            ∀ᶠ s in 𝓝 t, ∀ z, Sum.elim p ![s,z] ∈ G ↔ z = ψ s :=
          (isOpen_Ioo.eventually_mem ht).mono (fun s hs z => by
            have he : scalarGraphValue A p s = ψ s := hφ s (hBin hs)
            simpa only [he] using totalUniqueGraph_realize A p s z)
        have hPos (t : ℝ) (ht : t ∈ Ioo u v) :
            t ∈ scalarProjectionFiber (Q 1) p ↔ 0 < d (ψ t,t) - deriv ψ t :=
          residualSignLocus_realize_local G L p d ψ t true
            (hGraph t ht) (hField _ (hMem t ht)) (hDiff t ht)
        have hNeg (t : ℝ) (ht : t ∈ Ioo u v) :
            t ∈ scalarProjectionFiber (Q 2) p ↔ d (ψ t,t) - deriv ψ t < 0 :=
          residualSignLocus_realize_local G L p d ψ t false
            (hGraph t ht) (hField _ (hMem t ht)) (hDiff t ht)
        rcases hs 1 with hp | hp
        · exact Or.inr (Or.inl (fun t ht => (hPos t ht).mp (hp ht)))
        rcases hs 2 with hn | hn
        · exact Or.inr (Or.inr (Or.inl (fun t ht => (hNeg t ht).mp (hn ht))))
        · refine Or.inr (Or.inr (Or.inr (fun t ht => ⟨hMem t ht,?_⟩)))
          have hp' := mt (hPos t ht).mpr (hp ht)
          have hn' := mt (hNeg t ht).mpr (hn ht)
          have he : deriv ψ t = d (ψ t,t) := by linarith
          simpa only [he] using (hDiff t ht).hasDerivAt
      · exact Or.inl (fun t ht => mt (hr t ht).mpr (hOut ht))
    · exact Or.inl hBout
  obtain ⟨J,hEJ,hJ,hJcard,hJgap⟩ :=
    refine_graph_comparison_cuts hReg (hCE ha) (hCE hb) hE hODE hcase
  exact ⟨J,hEJ (hCE ha),hEJ (hCE hb),hJ,
    hJcard.trans (Nat.mul_le_mul_left _ (hEcard.trans (Nat.add_le_add_right hCcard _))),hJgap⟩

end PaperI.Characteristic
