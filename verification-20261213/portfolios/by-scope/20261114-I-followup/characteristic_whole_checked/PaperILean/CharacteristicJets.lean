import PaperILean.CharacteristicJetStep
import PaperILean.IteratedDerivativeLoci

noncomputable section

namespace PaperI.Characteristic

open Set Filter BoundedCharacteristic GoodStrips
open scoped Topology

/-- A finite collection of bounded actual pullback frontiers is handled by one
uniformly bounded cut set, with both endpoints included. -/
theorem published_family_characteristic_pullback_cuts
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α ι : Type} [Finite α] [Fintype ι]
    (D : Set (α ⊕ Fin 2 → ℝ)) (L : Set (α ⊕ Fin 3 → ℝ))
    (A : ι → Set (α ⊕ Fin 2 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hA : ∀ i, RealDefinable (A i)) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (d : Plane → ℝ) (y : ℝ → ℝ) (a b : ℝ),
      a ≤ b →
      (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
      (∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x) →
      (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
      ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ (∀ c ∈ C, c ∈ Icc a b) ∧ C.card ≤ K ∧
        ∀ i, frontier {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber (A i) p} ⊆ C := by
  classical
  choose K hK using (fun i => published_uniform_characteristic_pullback_cuts
    hCAD hCell hHardt hQE hNash D L (A i) hD hL (hA i))
  refine ⟨2 + ∑ i, K i,?_⟩
  intro p d y a b hab hField hReg hODE
  let S (i : ι) : Set ℝ := {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber (A i) p}
  have hEach (i : ι) : ∃ C : Finset ℝ, C.card ≤ K i ∧ frontier (S i) ⊆ C := by
    obtain ⟨C,_,_,hC,hF⟩ := hK i p d y a b hab hField hReg hODE
    exact ⟨C,hC,hF⟩
  obtain ⟨C,ha,hb,hC,hF⟩ := combine_truth_cuts (a := a) (b := b) S K hEach
  let E := C.filter (· ∈ Icc a b)
  refine ⟨E,Finset.mem_filter.mpr ⟨ha,le_rfl,hab⟩,
    Finset.mem_filter.mpr ⟨hb,hab,le_rfl⟩,fun x hx => (Finset.mem_filter.mp hx).2,
    (Finset.card_filter_le _ _).trans hC,?_⟩
  intro i t ht
  have hm := closure_mono (s := S i) (t := Icc a b)
    (fun _ hx => Ioo_subset_Icc_self hx.1) ht.1
  exact Finset.mem_filter.mpr ⟨hF i ht,by simpa only [isClosed_Icc.closure_eq] using hm⟩

/-- The differential equation bootstraps a true characteristic to each
required finite smoothness order on the regular branch. -/
theorem characteristic_contDiffOn {D : Set Plane} {d : Plane → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) {y : ℝ → ℝ}
    (hSmooth : ∀ x ∈ D, ∀ n : ℕ, ContDiffAt ℝ n d x)
    (hODE : ∀ t ∈ J, (y t,t) ∈ D ∧ HasDerivAt y (d (y t,t)) t) :
    ∀ n : ℕ, ContDiffOn ℝ n y J := by
  have hDiff : DifferentiableOn ℝ y J := fun t ht =>
    (hODE t ht).2.differentiableAt.differentiableWithinAt
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using hDiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨hDiff,by simp,?_⟩
    apply hJ.contDiffOn_iff.mpr
    intro t ht
    have hγ : ContDiffAt ℝ n (fun u : ℝ => (y u,u)) t :=
      (ih.contDiffAt (hJ.mem_nhds ht)).prodMk contDiffAt_id
    have hd := (hSmooth _ (hODE t ht).1 n).comp (f := fun u : ℝ => (y u,u)) t hγ
    apply hd.congr_of_eventuallyEq
    filter_upwards [hJ.eventually_mem ht] with u hu
    exact (hODE u hu).2.deriv

/-- At order n, the displayed planar relation realizes the actual n-th
derivative on the complement of uniformly many time cuts. The original
pullback has every finite smoothness order on that open good set. -/
theorem published_characteristic_jet_graph
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (D : Set (α ⊕ Fin 2 → ℝ))
    (L G : Set (α ⊕ Fin 3 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hG : RealDefinable G) (n : ℕ) :
    ∃ (H : Set (α ⊕ Fin 3 → ℝ)) (K : ℕ), RealDefinable H ∧
      ∀ (p : α → ℝ) (d f : Plane → ℝ) (y : ℝ → ℝ) (a b : ℝ),
        a ≤ b → RealizesOn G p f (planeFamilyFiber D p) →
        (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
        (∀ x ∈ planeFamilyFiber D p, ∀ k : ℕ, ContDiffAt ℝ k d x) →
        (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
        ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ (∀ c ∈ C, c ∈ Icc a b) ∧ C.card ≤ K ∧
          ∀ t ∈ Ioo a b \ (↑C : Set ℝ),
            (∀ z, Sum.elim p ![y t,t,z] ∈ H ↔ z = iteratedDeriv n (fun u => f (y u,u)) t) ∧
            (0 < n → ∀ k : ℕ, ContDiffAt ℝ k (fun u => f (y u,u)) t) := by
  classical
  induction n with
  | zero =>
    refine ⟨G,2,hG,?_⟩
    intro p d f y a b hab hF hField hReg hODE
    refine ⟨{a,b},by simp,by simp,?_,Finset.card_le_two,?_⟩
    · intro c hc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ⟨le_rfl,hab⟩
      · exact ⟨hab,le_rfl⟩
    · intro t ht
      refine ⟨fun z => ?_,by omega⟩
      simpa only [iteratedDeriv_zero] using hF _ (hODE t ht.1).1 z
  | succ n ih =>
    obtain ⟨H,K,hH,hInd⟩ := ih
    obtain ⟨m,V,H',hV,hH',hCover,hStep⟩ := published_relative_jet_step hQE hNash L H hL hH
    obtain ⟨K',hCuts⟩ := published_family_characteristic_pullback_cuts
      hCAD hCell hHardt hQE hNash D L V hD hL hV
    refine ⟨H',K+K',hH',?_⟩
    intro p d f y a b hab hF hField hReg hODE
    obtain ⟨C,ha,hb,hC,hK,hReal⟩ := hInd p d f y a b hab hF hField hReg hODE
    obtain ⟨E,haE,hbE,hE,hK',hFront⟩ := hCuts p d y a b hab hField
      (fun x hx => by simpa using hReg x hx 1) hODE
    let J := C ∪ E
    have hCJ : C ⊆ J := Finset.subset_union_left
    have hEJ : E ⊆ J := Finset.subset_union_right
    have hJ : ∀ c ∈ J, c ∈ Icc a b := fun c hc =>
      (Finset.mem_union.mp hc).elim (hC c) (hE c)
    refine ⟨J,hCJ ha,hCJ hb,hJ,(Finset.card_union_le C E).trans (Nat.add_le_add hK hK'),?_⟩
    intro t ht
    let g := iteratedDeriv n (fun u => f (y u,u))
    have hnot : t ∉ J := ht.2
    obtain ⟨u,hu,v,hv,htuv,hGap⟩ := exists_gap_of_mem_Ioo (hCJ ha) (hCJ hb) ht.1 hnot
    have hI : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo (hJ u hu).1 (hJ v hv).2
    have hLoc (s : ℝ) (hs : s ∈ Ioo u v) :
        s ∈ Ioo a b \ (↑C : Set ℝ) := ⟨hI hs,fun h => hGap s (hCJ h) hs⟩
    have hgerm : ∀ᶠ s in 𝓝 t, ∀ z, Sum.elim p ![y s,s,z] ∈ H ↔ z = g s :=
      (isOpen_Ioo.eventually_mem htuv).mono (fun s hs => (hReal s (hLoc s hs)).1)
    obtain ⟨i,hi⟩ := hCover p (y t,t) (g t) (hReal t (hLoc t htuv)).1
    let S : Set ℝ := {s ∈ Ioo a b | (y s,s) ∈ planeFamilyFiber (V i) p}
    have hFS : frontier S ⊆ E := hFront i
    have hSi : Ioo u v ⊆ S := preconnected_subset_of_avoids_frontier_of_mem isPreconnected_Ioo
      (fun s hs hF => hGap s (hEJ (hFS hF)) hs) ⟨t,htuv,ht.1,hi⟩
    have hLocalPiece : ∀ᶠ s in 𝓝 t, (y s,s) ∈ planeFamilyFiber (V i) p :=
      (isOpen_Ioo.eventually_mem htuv).mono (fun s hs => (hSi hs).2)
    have h := hStep p d y g t i (hODE t ht.1).2 (hField _ (hODE t ht.1).1) hLocalPiece hgerm
    refine ⟨fun z => ?_,fun _ k => ?_⟩
    · simpa only [g,iteratedDeriv_succ] using h.1 z
    · by_cases hn : n = 0
      · have hSmooth : ContDiffAt ℝ k y t :=
          (characteristic_contDiffOn isOpen_Ioo hReg hODE k).contDiffAt (isOpen_Ioo.mem_nhds ht.1)
        have hPath : ContDiffAt ℝ k (fun u : ℝ => (y u,u)) t := hSmooth.prodMk contDiffAt_id
        simpa only [g,hn,iteratedDeriv_zero] using h.2 k hPath
      · exact (hReal t (hLoc t htuv)).2 (Nat.pos_of_ne_zero hn) k

end PaperI.Characteristic
