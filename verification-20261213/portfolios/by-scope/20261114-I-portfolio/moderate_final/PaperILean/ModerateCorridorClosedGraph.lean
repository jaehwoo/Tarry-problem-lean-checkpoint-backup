import PaperILean.ModerateCorridorSubdivision
import PaperILean.FiberClosureRelation
import PaperILean.PolynomialFiberFormat
import PaperILean.ClosedMonotoneArc
import PaperILean.UniversalSignFamily

/-! Deriving continuous one-sided caps and uniform closed graph format from the actual open cell. -/
noncomputable section
open Set Filter FirstOrder
open scoped Topology
namespace PaperI.ModerateCorridor
open PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- One-sided limits of the actual bounded open-interval graph, with possible
nonsmooth points in the interior. No endpoint continuity is supplied. -/
theorem bounded_graph_cap_extension (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) {s D : ℕ} {a b T : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Ioo a b)) (hbound : ∀ t ∈ Ioo a b, |f t| ≤ T)
    (hgraph : GraphFormat s D f (Ioo a b)) :
    ContinuousOn (extendFrom (Ioo a b) f) (Icc a b) := by
  classical
  obtain ⟨A,G,hA,hD,hG,hrep⟩ := hgraph
  let F : ℝ → ℝ := fun z => if z ∈ Ioo a b then f z else 0
  let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C a
  let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C b
  let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let G' : Set (Fin 2 → ℝ) := {v | (a < v 0 ∧ v 0 < b ∧ v ∈ G) ∨
    ((v 0 = a ∨ v 0 = b) ∧ v 1 = 0)}
  have hG' : PolynomialSignDetermined (insert p (insert q (insert y A))) G' := by
    intro x z he
    have hpa := he p (by simp)
    have hqb := he q (by simp)
    have hy := he y (by simp)
    have hprev : x ∈ G ↔ z ∈ G := hG x z (fun R hR => he R (by simp [hR]))
    simp only [p,q,y,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C] at hpa hqb hy
    change ((_ ∧ _ ∧ x ∈ G) ∨ _) ↔ ((_ ∧ _ ∧ z ∈ G) ∨ _)
    rw [hprev]
    have hpos : a < x 0 ↔ a < z 0 := by simpa only [sub_pos] using hpa.2
    have hneg : x 0 < b ↔ z 0 < b := by
      simpa only [not_le, sub_nonneg] using not_congr (realSignEquivalent_nonneg hqb)
    have heA : x 0 = a ↔ z 0 = a := by simpa only [sub_eq_zero] using hpa.1
    have heB : x 0 = b ↔ z 0 = b := by simpa only [sub_eq_zero] using hqb.1
    exact or_congr (and_congr hpos (and_congr hneg Iff.rfl))
      (and_congr (or_congr heA heB) hy.1)
  have hGrep (t : ℝ) (ht : t ∈ Icc a b) (e : ℝ) : ![t,e] ∈ G' ↔ e = F t := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · simp [G',F]
    · simp [G',F]
    · have h₁ := h.1
      have h₂ := h.2
      simp [G',F,h,h₁,h₂,ne_of_gt h₁,ne_of_lt h₂,hrep t h e]
  obtain ⟨K,hCut⟩ := published_bounded_sign_format_derivative_sign_cut_sets hCell hHardt hQE hNash
    (insert p (insert q (insert y A))).card (Finset.sup (insert p (insert q (insert y A))) MvPolynomial.totalDegree)
  obtain ⟨C,hCa,hCb,hCC,_,hS⟩ := hCut _ G' le_rfl
    (fun P hP => Finset.le_sup hP) hG' F a b hab.le hGrep
  obtain ⟨n,t,_,ht0,htn,htsort,htgap⟩ := exists_sorted_cut_partition C hCa hCb hCC
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,ht0] at htn
    exact hab.ne htn
  have hMono (j : ℕ) (hj : j < n) :
      (MonotoneOn f (Ioo (t j) (t (j+1))) ∨ AntitoneOn f (Ioo (t j) (t (j+1)))) := by
    obtain ⟨hj₀,hj₁,hjlt,hgap⟩ := htgap j hj
    have hh := hS _ hj₀ _ hj₁ hjlt hgap
    have he : EqOn F f (Ioo (t j) (t (j+1))) := by
      intro x hx
      have hx' : x ∈ Ioo a b := Ioo_subset_Ioo (hCC _ hj₀).1 (hCC _ hj₁).2 hx
      exact if_pos hx'
    rcases monotoneOn_or_antitoneOn_of_derivative_sign hh.1 hh.2 with hm | hm
    · exact Or.inl fun _ hx _ hy hr => by simpa only [he hx,he hy] using hm hx hy hr
    · exact Or.inr fun _ hx _ hy hr => by simpa only [he hx,he hy] using hm hx hy hr
  have hLeft : ∃ L : ℝ, Tendsto f (𝓝[>] a) (𝓝 L) := by
    have hk : a < t 1 := by simpa only [ht0] using (htgap 0 hn).2.2.1
    have hs : Ioo a (t 1) ⊆ Ioo a b := Ioo_subset_Ioo le_rfl (hCC _ (htgap 0 hn).2.1).2
    have hbnd : ∀ z ∈ Ioo a (t 1), |f z| ≤ T := fun z hz => hbound z (hs hz)
    have hm : MonotoneOn f (Ioo a (t 1)) ∨ AntitoneOn f (Ioo a (t 1)) := by
      simpa only [ht0] using hMono 0 hn
    have hi : BddBelow (f '' Ioo a (t 1)) := ⟨-T,by rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (hbnd z hz)).1⟩
    have hB : BddAbove (f '' Ioo a (t 1)) := ⟨T,by rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (hbnd z hz)).2⟩
    rcases hm with hm | hm
    · exact ⟨_,hm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hk) hi⟩
    · exact ⟨_,hm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hk) hB⟩
  have hRight : ∃ L : ℝ, Tendsto f (𝓝[<] b) (𝓝 L) := by
    have hn1 : n-1 < n := by omega
    have hn2 : n-1+1 = n := by omega
    have hk : t (n-1) < b := by simpa only [hn2,htn] using (htgap (n-1) hn1).2.2.1
    have hs : Ioo (t (n-1)) b ⊆ Ioo a b := Ioo_subset_Ioo (hCC _ (htgap (n-1) hn1).1).1 le_rfl
    have hbnd : ∀ z ∈ Ioo (t (n-1)) b, |f z| ≤ T := fun z hz => hbound z (hs hz)
    have hm : MonotoneOn f (Ioo (t (n-1)) b) ∨ AntitoneOn f (Ioo (t (n-1)) b) := by
      simpa only [hn2,htn] using hMono (n-1) hn1
    have hi : BddBelow (f '' Ioo (t (n-1)) b) := ⟨-T,by
      rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (hbnd z hz)).1⟩
    have hB : BddAbove (f '' Ioo (t (n-1)) b) := ⟨T,by
      rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (hbnd z hz)).2⟩
    rcases hm with hm | hm
    · exact ⟨_,hm.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hk) hB⟩
    · exact ⟨_,hm.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hk) hi⟩
  exact continuousOn_Icc_extendFrom_Ioo hab.ne hcont hLeft.choose_spec hRight.choose_spec

private def restrictedGraph {ρ : Type*} (G : Set ((ρ ⊕ Fin 2) → ℝ)) :
    Set (((ρ ⊕ Fin 2) ⊕ Fin 2) → ℝ) :=
  {v | v (Sum.inl (Sum.inr 0)) < v (Sum.inr 0) ∧
    v (Sum.inr 0) < v (Sum.inl (Sum.inr 1)) ∧
    Sum.elim (fun i => v (Sum.inl (Sum.inl i))) (v ∘ Sum.inr) ∈ G}

private theorem restrictedGraph_definable {ρ : Type*} [Finite ρ] {G : Set ((ρ ⊕ Fin 2) → ℝ)}
    (hG : (univ : Set ℝ).Definable Language.ring G) :
    (univ : Set ℝ).Definable Language.ring (restrictedGraph G) := by
  let e : ρ ⊕ Fin 2 → (ρ ⊕ Fin 2) ⊕ Fin 2 := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have h := (realCoordinate_lt_definable (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
    ((realCoordinate_lt_definable (Sum.inr 0) (Sum.inl (Sum.inr 1))).inter
      (hG.preimage_comp e))
  convert h using 1
  ext v
  have he : v ∘ e = Sum.elim (fun i => v (Sum.inl (Sum.inl i))) (v ∘ Sum.inr) := by
    funext i; cases i <;> rfl
  simp only [restrictedGraph,mem_setOf_eq,mem_inter_iff,mem_preimage,he]

private theorem vector_representation (x : Fin 2 → ℝ) : ![x 0,x 1] = x := by
  funext i
  fin_cases i <;> rfl

/-- Uniform format for the true closed graph of either side, with all
coefficients and both interval endpoints treated as parameters. -/
theorem continuous_cap_uniform_format (hQE : PublishedRealSemialgebraicity) (s D : ℕ) :
    ∃ s' D' : ℕ, ∀ {a b : ℝ} {f F : ℝ → ℝ}, a < b →
      GraphFormat s D f (Ioo a b) → ContinuousOn F (Icc a b) → EqOn F f (Ioo a b) →
      GraphFormat s' D' F (Icc a b) := by
  classical
  let source (q : (Fin s → Bool × Bool) → Bool) :=
    universalPolynomialBooleanSet (Fin 2) s D q
  have hFam := fun q : (Fin s → Bool × Bool) → Bool =>
    hasPolynomialSignDescription_uniform_fiber_sign_format
      (hQE.finite_sign_description _ (fiberClosureRelation_definable
        (restrictedGraph_definable (hasPolynomialSignDescription_definable
          (universalPolynomialBooleanSet_hasPolynomialSignDescription (Fin 2) s D q)))))
  choose s' D' h' using hFam
  refine ⟨Finset.univ.sup s',Finset.univ.sup D',?_⟩
  intro a b f F hab hgraph hc he
  obtain ⟨A,G,hA,hD,hG,hGrep⟩ := hgraph
  obtain ⟨p,hp,hsp⟩ := exists_bounded_polynomial_tuple_of_signDetermined A G s D hA hD hG
  obtain ⟨q,hq⟩ := polynomialSignDetermined_exists_universal_fiber s D p hp G hsp
  let coeff := polynomialFamilyCoefficients D p
  let value := Sum.elim coeff ![a,b]
  have hOpen : projectionFiber (restrictedGraph (source q)) value =
      (fun t : ℝ => ![t,f t]) '' Ioo a b := by
    ext v
    have hrep (t : ℝ) (ht : t ∈ Ioo a b) (y : ℝ) :
        Sum.elim coeff ![t,y] ∈ source q ↔ y = f t := by
      simpa only [source, hq, coeff, mem_setOf_eq] using hGrep t ht y
    change (a < v 0 ∧ v 0 < b ∧ Sum.elim coeff v ∈ source q) ↔ _
    constructor
    · rintro ⟨hv₁,hv₂,hmem⟩
      have hv : v 0 ∈ Ioo a b := ⟨hv₁,hv₂⟩
      refine ⟨v 0,hv,?_⟩
      have hv1 : v 1 = f (v 0) := (hrep _ hv _).mp (by rwa [vector_representation v])
      change (![v 0,f (v 0)] : Fin 2 → ℝ) = v
      rw [← hv1, vector_representation]
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht.1,ht.2,(hrep _ ht _).mpr rfl⟩
  have hClosed : (fun t : ℝ => ![t,F t]) '' Icc a b =
      closure ((fun t : ℝ => ![t,f t]) '' Ioo a b) := by
    apply closed_interval_extension_image_eq_closure hab
    · refine continuousOn_pi.mpr (fun i => ?_)
      fin_cases i
      · exact continuousOn_id
      · exact hc
    · intro t ht
      change (![t,F t] : Fin 2 → ℝ) = ![t,f t]
      rw [he ht]
  obtain ⟨A',hA',hD',hS'⟩ := h' q value
  rw [fiberClosureRelation_fiber,hOpen,← hClosed] at hS'
  refine ⟨A',_,hA'.trans (Finset.le_sup (Finset.mem_univ q)),
    fun P hP => (hD' P hP).trans (Finset.le_sup (Finset.mem_univ q)), hS', ?_⟩
  intro t ht y
  constructor
  · rintro ⟨z,hz,h⟩
    have h0 := congrFun h (0 : Fin 2)
    have h1 := congrFun h (1 : Fin 2)
    change z = t at h0
    change F z = y at h1
    simpa only [h0] using h1.symm
  · rintro rfl
    exact mem_image_of_mem _ ht

end PaperI.ModerateCorridor
