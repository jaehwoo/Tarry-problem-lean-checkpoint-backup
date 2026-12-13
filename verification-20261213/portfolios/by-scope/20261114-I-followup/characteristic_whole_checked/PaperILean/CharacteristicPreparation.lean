import PaperILean.CharacteristicThresholds
import PaperILean.CharacteristicTotalPlaneGraph
import PaperILean.CharacteristicJumpVariation
import PaperILean.GoodStripSectionPreparation

noncomputable section

namespace PaperI.Characteristic

open Set Filter MeasureTheory BoundedCharacteristic GoodStrips
open scoped Topology ENNReal

/-- Common quantitative bounds for the actual pullback of any fixed finite
scalar list. For a singleton interval the entire interval may be exceptional
at zero measure. Variation includes jumps and every present endpoint value. -/
theorem published_characteristic_preparation
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    {α ι : Type} [Finite α] [Fintype ι] (D : Set (α ⊕ Fin 2 → ℝ))
    (L : Set (α ⊕ Fin 3 → ℝ)) (G : ι → Set (α ⊕ Fin 3 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hG : ∀ i, RealDefinable (G i))
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A K : ℝ, 1 ≤ A ∧ 0 ≤ K ∧
      ∀ (p : α → ℝ) (d : Plane → ℝ) (f : ι → Plane → ℝ) (y : ℝ → ℝ)
        (I : Set ℝ) (a b : ℝ) (M : ι → ℝ),
        a ≤ b → Ioo a b ⊆ I → I ⊆ Icc a b →
        (∀ i, RealizesOn (G i) p (f i) (planeFamilyFiber D p)) →
        (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
        (∀ x ∈ planeFamilyFiber D p, ∀ k : ℕ, ContDiffAt ℝ k d x) →
        (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
        (∀ i, 0 ≤ M i) → (∀ i, ∀ t ∈ I, |f i (y t,t)| ≤ M i) →
        (∃ U : Set ℝ, U ⊆ I ∧
          volume (I \ U) ≤ ENNReal.ofReal (ε*(b-a)) ∧
          (∀ i, ContDiffOn ℝ N (fun t => f i (y t,t)) U) ∧
          ∀ t ∈ U, ∀ i n, 0 < n → n ≤ N →
            |iteratedDeriv n (fun u => f i (y u,u)) t| ≤ A * M i / (b-a)^n) ∧
        ∀ i, eVariationOn (fun t => f i (y t,t)) I ≤ ENNReal.ofReal (K*M i) := by
  classical
  let J := ι × Fin (N+2)
  choose H P hH hP using (fun j : J => published_characteristic_jet_graph
    hCAD hCell hHardt hQE hNash D L (G j.1) hD hL (hG j.1) j.2.val)
  choose Q hQ using (fun j => published_characteristic_signedJet_plane_cuts
    hCAD hCell hHardt hQE hNash D L (H j) hD hL (hH j))
  let orderOne : Fin (N+2) := ⟨1,by omega⟩
  let KU := 2 * (2 + ∑ j : J, P j)
  let KD := 2 * Finset.univ.sup Q
  choose Q₁ hQ₁ using (fun i : ι => published_characteristic_signedJet_plane_cuts
    hCAD hCell hHardt hQE hNash D L (totalPlaneGraph (H (i,orderOne))) hD hL
      (totalPlaneGraph_definable (hH (i,orderOne))))
  let KV := (fun i : ι => P (i,orderOne) + Q₁ i)
  obtain ⟨A,hA,hPrep⟩ := Preparation.open_component_preparation_power hDD (ι := ι) N KU KD
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  let A' := A*(1/δ)^(2*N)
  let K : ℝ := 6 * (Finset.univ.sup KV : ℕ)
  have hA' : 1 ≤ A' :=
    one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ ((one_le_div hδ).mpr hδ₁))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨A',K,hA',hK,?_⟩
  intro p d f y I a b M hab hIo hI hF hField hReg hODE hM hamp
  let g (i : ι) (t : ℝ) := f i (y t,t)
  have hReg₁ : ∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x :=
    fun x hx => by simpa using hReg x hx 1
  by_cases hab' : a < b
  swap
  · have he : a = b := hab.antisymm (le_of_not_gt hab')
    subst b
    constructor
    · refine ⟨∅,empty_subset _,?_,fun _ t ht => (not_mem_empty t ht).elim,by simp⟩
      simp only [diff_empty,sub_self,mul_zero,ENNReal.ofReal_zero]
      exact ((finite_singleton a).subset (by simpa only [Icc_self] using hI)).measure_zero volume |>.le
    · intro i
      rw [eVariationOn.subsingleton (g i) (Set.subsingleton_singleton.anti (by
        simpa only [Icc_self] using hI))]
      exact zero_le _
  choose C haC hbC hC hPC hReal using (fun j : J =>
    hP j p d (f j.1) y a b hab (hF j.1) hField hReg hODE)
  constructor
  · let E := {a,b} ∪ Finset.univ.biUnion C
    let U := Ioo a b \ (↑E : Set ℝ)
    have hE (j : J) : C j ⊆ E := fun t ht => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ht⟩)
    have ha : a ∈ E := by simp [E]
    have hb : b ∈ E := by simp [E]
    have hOpen : IsOpen U := isOpen_Ioo.inter E.finite_toSet.isClosed.isOpen_compl
    have hU : U ⊆ Ioo a b := diff_subset
    have hUf : frontier U ⊆ E := by
      rw [show U = Ioo a b ∩ (↑E : Set ℝ)ᶜ from rfl]
      intro t ht
      rcases frontier_inter_subset _ _ ht with ht | ht
      · have ht' := ht.1
        rw [frontier_Ioo hab'] at ht'
        rcases (show t = a ∨ t = b by simpa only [mem_insert_iff,mem_singleton_iff] using ht') with rfl | rfl
        · exact ha
        · exact hb
      · have ht' := ht.2
        rw [frontier_compl] at ht'
        exact E.finite_toSet.isClosed.closure_eq ▸ ht'.1
    have hFinite : Finite (ConnectedComponents U) ∧ Nat.card (ConnectedComponents U) ≤ KU := by
      have hcount := components_le_of_frontier_subset_cuts ha hb (hU.trans Ioo_subset_Icc_self) hUf
      have hEcard : E.card ≤ 2 + ∑ j : J, P j :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hPC j)))
      exact ⟨hcount.1,hcount.2.trans (Nat.mul_le_mul_left _ hEcard)⟩
    have hS (i : ι) : ContDiffOn ℝ N (g i) U := hOpen.contDiffOn_iff.mpr
      (fun t ht => (hReal (i,orderOne) t ⟨ht.1,fun h => ht.2 (hE (i,orderOne) h)⟩).2
        (show 0 < (1 : ℕ) by decide) N)
    have hSup u v (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) (hUV : Ioo u v ⊆ U)
        i n (_hn0 : 0 < n) (hn : n ≤ N) T s (_hs : |s| = 1) :
        Finite (ConnectedComponents (signedIteratedDerivativeSuperlevel (g i) n u v T s)) ∧
        Nat.card (ConnectedComponents (signedIteratedDerivativeSuperlevel (g i) n u v T s)) ≤ KD := by
      let j : J := (i,⟨n,by omega⟩)
      have hRep (t : ℝ) (ht : t ∈ Ioo u v) :
          ∀ z, Sum.elim p ![y t,t,z] ∈ H j ↔ z = iteratedDeriv n (g i) t :=
        (hReal j t ⟨(hUV ht).1,fun hc => (hUV ht).2 (hE j hc)⟩).1
      obtain ⟨F,haF,hbF,_,hcount,hfront⟩ := hQ j p d y (iteratedDeriv n (g i)) a b u v T s
        hau huv hvb hField hReg₁ hODE hRep
      have hf := components_le_of_frontier_subset_cuts haF hbF
        (S := signedIteratedDerivativeSuperlevel (g i) n u v T s)
        (fun _ ht => Ioo_subset_Icc_self (Ioo_subset_Ioo hau hvb ht.1)) hfront
      exact ⟨hf.1,hf.2.trans (Nat.mul_le_mul_left _ (hcount.trans
        (Finset.le_sup (f := Q) (Finset.mem_univ j))))⟩
    have hBound := hPrep δ hδ hδ₁ g M a b U hab' hOpen hU hFinite.1 hFinite.2 hM hS
      (fun i t ht => hamp i t (hIo ht.1)) hSup
    let Bad : Set ℝ := {t | t ∈ U ∧ ∃ i, ∃ n ≤ N,
      A' * M i / (b-a)^n < |iteratedDeriv n (g i) t|}
    let W := U \ Bad
    have hWsub : W ⊆ I := fun _ ht => hIo ht.1.1
    have hMeasure : volume (I \ W) ≤ ENNReal.ofReal (ε*(b-a)) := by
      have hsub : I \ W ⊆ Bad ∪ (↑E : Set ℝ) := by
        intro t ht
        by_cases hB : t ∈ Bad
        · exact Or.inl hB
        · have hnot : t ∉ U := fun hU => ht.2 ⟨hU,hB⟩
          have hm := hI ht.1
          by_cases hta : t = a
          · exact Or.inr (hta.symm ▸ ha)
          by_cases htb : t = b
          · exact Or.inr (htb.symm ▸ hb)
          · have hi : t ∈ Ioo a b := ⟨lt_of_le_of_ne hm.1 (Ne.symm hta),lt_of_le_of_ne hm.2 htb⟩
            apply Or.inr
            by_contra hmem
            exact hnot ⟨hi,hmem⟩
      calc
        volume (I \ W) ≤ volume (Bad ∪ (↑E : Set ℝ)) := measure_mono hsub
        _ ≤ volume Bad + volume (↑E : Set ℝ) := measure_union_le _ _
        _ = volume Bad := by rw [E.finite_toSet.measure_zero volume,add_zero]
        _ ≤ ENNReal.ofReal (δ*(b-a)) := hBound
        _ ≤ ENNReal.ofReal (ε*(b-a)) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hab))
    refine ⟨W,hWsub,hMeasure,fun i => (hS i).mono diff_subset,?_⟩
    intro t ht i n hn0 hn
    exact le_of_not_gt (fun he => ht.2 ⟨ht.1,i,n,hn,he⟩)
  · intro i
    let j : J := (i,orderOne)
    let C₀ := C j
    let value (t : ℝ) := planeGraphValue (H j) p (y t,t)
    have hv (t : ℝ) (ht : t ∈ Ioo a b \ (↑C₀ : Set ℝ)) : value t = deriv (g i) t := by
      have hRep : ∀ z, Sum.elim p ![y t,t,z] ∈ H j ↔ z = deriv (g i) t := by
        simpa only [j,orderOne,iteratedDeriv_succ,iteratedDeriv_zero,g] using (hReal j t ht).1
      exact (uniquePlaneGraphValue _ _ _ _ hRep).2
    obtain ⟨E,haE,hbE,hE,hKE,hFront⟩ := hQ₁ i p d y value a b a b 0 1 le_rfl hab' le_rfl
      hField hReg₁ hODE (fun t _ z => totalPlaneGraph_realize (H j) p (y t,t) z)
    let F := C₀ ∪ E
    have hCF : C₀ ⊆ F := Finset.subset_union_left
    have hEF : E ⊆ F := Finset.subset_union_right
    have haF : a ∈ F := hCF (haC j)
    have hbF : b ∈ F := hCF (hbC j)
    have hF : ∀ x ∈ F, x ∈ Icc a b := fun x hx =>
      (Finset.mem_union.mp hx).elim (hC j x) (hE x)
    have hmono : MonotoneOnCutIntervals (g i) F := by
      intro u hu v hv' huv hgap
      have hsub : Ioo u v ⊆ Ioo a b \ (↑C₀ : Set ℝ) := fun t ht =>
        ⟨Ioo_subset_Ioo (hF u hu).1 (hF v hv').2 ht,fun hc => hgap t (hCF hc) ht⟩
      have hDiff : DifferentiableOn ℝ (g i) (Ioo u v) := fun t ht =>
        ((hReal j t (hsub ht)).2 (show 0 < (1 : ℕ) by decide) 1).differentiableAt (by norm_num) |>.differentiableWithinAt
      have hCont := hDiff.continuousOn
      have hTruth := gap_truth_of_frontier_subset_cuts (hFront.trans (show (↑E : Set ℝ) ⊆ F from hEF))
        hgap
      rcases hTruth with hPos | hNeg
      · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Ioo u v) hCont
          (by simpa only [isOpen_Ioo.interior_eq] using hDiff) ?_)
        intro t ht
        rw [isOpen_Ioo.interior_eq] at ht
        have hh : 0 < 1 * value t := (hPos ht).2
        simpa only [one_mul,hv t (hsub ht)] using hh.le
      · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Ioo u v) hCont
          (by simpa only [isOpen_Ioo.interior_eq] using hDiff) ?_)
        intro t ht
        rw [isOpen_Ioo.interior_eq] at ht
        have hh : ¬ 0 < 1 * value t := fun h => hNeg ht ⟨(hsub ht).1,h⟩
        simpa only [one_mul,hv t (hsub ht)] using le_of_not_gt hh
    have hV := characteristic_variation_on_cut_intervals haF hbF hF hIo hI (hM i) (hamp i) hmono
    refine hV.trans (ENNReal.ofReal_le_ofReal ?_)
    have hFcard : F.card ≤ P j + Q₁ i :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hPC j) hKE)
    have hCast : (F.card : ℝ) ≤ (Finset.univ.sup KV : ℕ) := by
      exact_mod_cast hFcard.trans (Finset.le_sup (f := KV) (Finset.mem_univ i))
    dsimp [K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCast (by norm_num)) (hM i)

end PaperI.Characteristic
