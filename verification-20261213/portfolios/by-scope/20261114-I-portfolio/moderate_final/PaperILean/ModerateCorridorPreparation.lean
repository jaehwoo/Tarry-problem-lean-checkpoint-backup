import PaperILean.ModerateCorridorSubdivision
import PaperILean.PreparationWhole

/-! One common large physical area subset across all actual regular intervals. -/
noncomputable section
open Set FirstOrder MeasureTheory
open scoped ENNReal BigOperators ContDiff
namespace PaperI.ModerateCorridor
open PaperI.Preparation PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def goodAreaFactor (K N : ℕ) (C : ℝ) : ℝ := C*(4*((K:ℝ)+1))^N

private theorem rect_volume (a b R : ℝ) (hR : 0 ≤ R) :
    volume (ribbonParams a b R) = ENNReal.ofReal ((b-a)*(2*R)) := by
  unfold ribbonParams
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
    ← ENNReal.ofReal_mul' (by linarith : 0 ≤ R - -R)]
  congr 1
  ring

private theorem boundary_fibers_null (S : Finset ℝ) (R : ℝ) :
    volume ((S : Set ℝ) ×ˢ Ioo (-R) R) = 0 := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,S.finite_toSet.measure_zero,zero_mul]

private theorem scale_from_component {H L C B K : ℝ} {N i : ℕ}
    (hH : 0 < H) (hL : 0 < L) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hK : 1 ≤ K) (hLrel : H/K ≤ L) (hi : i ≤ N) :
    C*B/L^i ≤ C*K^N*B/H^i := by
  have hKp : 0 < K := by linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ H/K by positivity) hLrel i
  calc
    _ ≤ C*B/(H/K)^i := div_le_div_of_nonneg_left (mul_nonneg hC hB) (by positivity) hp
    _ = C*K^i*B/H^i := by rw [div_pow]; field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hi) hC) hB

private theorem second_scale_from_component {H L R C B K : ℝ} {N i j : ℕ}
    (hH : 0 < H) (hL : 0 < L) (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hK : 1 ≤ K) (hLrel : H/K ≤ L) (hi : i ≤ N) :
    C*B/(L^i*(2*R)^j) ≤ C*K^N*B/(H^i*(2*R)^j) := by
  rw [← div_div,← div_div]
  exact div_le_div_of_nonneg_right (scale_from_component hH hL hC hB hK hLrel hi) (by positivity)

/-- Prepare the entire prescribed field list concurrently on all sufficiently
long actual regular pieces. An analytic piece can be arbitrarily short. -/
theorem common_rectangular_preparation
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {α ι : Type} [Finite α] [Fintype ι]
    (N K : ℕ) (J : PositiveJetIndex ι N → Set ((α ⊕ Fin 3) → ℝ))
    (hJ : ∀ j, (univ : Set ℝ).Definable Language.ring (J j)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b R : ℝ} {l r : ℝ → ℝ} (S : RegularSubdivision a b l r K),
      a < b → 0 < R → ∀ (p : α → ℝ) (f : ι → Plane → ℝ) (B : ι → ℝ),
      (∀ i, 0 ≤ B i) →
      (∀ j < S.n, ∀ i, ContDiffOn ℝ ∞ (f i) (ribbonParams (S.cut j) (S.cut (j+1)) R)) →
      (∀ i, ∀ q ∈ ribbonParams a b R, |f i q| ≤ B i) →
      (∀ j < S.n, ∀ k, ∀ q ∈ ribbonParams (S.cut j) (S.cut (j+1)) R, ∀ z : ℝ,
        Sum.elim p ![q.1,q.2,z] ∈ J k ↔ z = positiveJet f k q) →
      ∃ G : Set Plane, MeasurableSet G ∧ G ⊆ ribbonParams a b R ∧
        ENNReal.ofReal (R*(b-a)) ≤ volume G ∧
        ∀ q ∈ G, ∀ i x y, x+y ≤ N → |mixedJet (f i) x y q| ≤ C*B i/((b-a)^x*(2*R)^y) := by
  classical
  obtain ⟨C₀,hC₀,hprep⟩ := preparation_rectangle_fixed_format hDD hCell hHardt hQE N (1/4)
    (by norm_num) J hJ
  let U : ℝ := 4*((K : ℝ)+1)
  have hU : 1 ≤ U := by dsimp [U]; linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨C₀*U^N,one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hU),?_⟩
  intro a b R l r S hab hR p f B hB hSmooth hAmpl hRead
  let H := b-a
  let cutoff := H/U
  let Jlong := (Finset.range S.n).filter (fun j => cutoff ≤ S.cut (j+1)-S.cut j)
  let Jshort := (Finset.range S.n).filter (fun j => S.cut (j+1)-S.cut j < cutoff)
  let rect := fun j => ribbonParams (S.cut j) (S.cut (j+1)) R
  have hRect (j : ℕ) (hj : j < S.n) : rect j ⊆ ribbonParams a b R :=
    Set.prod_mono (S.interval_subset hj) Subset.rfl
  have hH : 0 < H := sub_pos.mpr hab
  have hc : 0 ≤ cutoff := div_nonneg hH.le (zero_le_one.trans hU)
  have hloc (j : ℕ) : j ∈ Jlong → ∃ V : Set Plane, MeasurableSet V ∧ V ⊆ rect j ∧
      volume (rect j \ V) ≤ ENNReal.ofReal ((1/4)*(S.cut (j+1)-S.cut j)*(2*R)) ∧
      ∀ q ∈ V, ∀ i x y, x+y ≤ N → |mixedJet (f i) x y q| ≤ C₀*U^N*B i/(H^x*(2*R)^y) := by
    intro hj
    have hj₀ := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj₁ : cutoff ≤ S.cut (j+1)-S.cut j := (Finset.mem_filter.mp hj).2
    have hL : 0 < S.cut (j+1)-S.cut j := sub_pos.mpr (S.strict j hj₀)
    obtain ⟨V,hVm,hVR,hVsmall,hVgood⟩ := hprep p f B (S.cut j) (S.cut (j+1)) (-R) R
      (S.strict j hj₀) (by linarith) (hSmooth j hj₀)
      (fun i q hq => hAmpl i q (hRect j hj₀ hq)) (hRead j hj₀)
    refine ⟨V,hVm,hVR,?_,?_⟩
    · convert hVsmall using 2 <;> ring
    · intro q hq i x y hxy
      have h := hVgood q hq i x y hxy
      rw [show R - -R = 2*R by ring] at h
      exact h.trans (second_scale_from_component hH hL hR (zero_le_one.trans hC₀) (hB i)
        hU hj₁ (by omega))
  have hpre (j : ℕ) : ∃ V : Set Plane, MeasurableSet V ∧
      (j ∈ Jlong → V ⊆ rect j ∧
        volume (rect j \ V) ≤ ENNReal.ofReal ((1/4)*(S.cut (j+1)-S.cut j)*(2*R)) ∧
        ∀ q ∈ V, ∀ i x y, x+y ≤ N →
          |mixedJet (f i) x y q| ≤ C₀*U^N*B i/(H^x*(2*R)^y)) := by
    by_cases hj : j ∈ Jlong
    · obtain ⟨V,h₁,h₂,h₃,h₄⟩ := hloc j hj
      exact ⟨V,h₁,fun _ => ⟨h₂,h₃,h₄⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun e => (hj e).elim⟩
  choose V hVm hV using hpre
  have hVR (j) (hj : j ∈ Jlong) := (hV j hj).1
  have hVsmall (j) (hj : j ∈ Jlong) := (hV j hj).2.1
  have hVgood (j) (hj : j ∈ Jlong) := (hV j hj).2.2
  let G := ⋃ j ∈ Jlong, V j
  have hGm : MeasurableSet G := by
    exact MeasurableSet.biUnion (Finset.finite_toSet Jlong).countable (fun j _ => hVm j)
  have hGR : G ⊆ ribbonParams a b R := by
    intro q hq
    obtain ⟨j,hjj,hq⟩ := mem_iUnion₂.mp hq
    exact hRect j (Finset.mem_range.mp (Finset.mem_filter.mp hjj).1) (hVR j hjj hq)
  refine ⟨G,hGm,hGR,?_,?_⟩
  · let cutSet : Finset ℝ := (Finset.range (S.n+1)).image S.cut
    let Cfiber := (cutSet : Set ℝ) ×ˢ Ioo (-R) R
    let shortBad := ⋃ j ∈ Jshort, rect j
    let longBad := ⋃ j ∈ Jlong, rect j \ V j
    have hcover : ribbonParams a b R \ G ⊆ Cfiber ∪ (shortBad ∪ longBad) := by
      rintro q ⟨hq,hqG⟩
      rcases S.cover hq.1 with ⟨j,hjn,hqj⟩ | ⟨j,hjn,hqj⟩
      · by_cases hh : cutoff ≤ S.cut (j+1)-S.cut j
        · have hj : j ∈ Jlong := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn,hh⟩
          apply Or.inr ∘ Or.inr
          exact mem_iUnion₂.mpr ⟨j,hj,⟨⟨hqj,hq.2⟩,fun h => hqG (mem_iUnion₂.mpr ⟨j,hj,h⟩)⟩⟩
        · have hj : j ∈ Jshort := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn,lt_of_not_ge hh⟩
          exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨j,hj,hqj,hq.2⟩))
      · exact Or.inl ⟨Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),hqj.symm⟩,hq.2⟩
    have hshort : volume shortBad ≤ ENNReal.ofReal ((1/4)*H*(2*R)) := by
      have hPoint (j : ℕ) (hj : j ∈ Jshort) : volume (rect j) ≤ ENNReal.ofReal (cutoff*(2*R)) := by
        rw [rect_volume _ _ _ hR.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2.le (by positivity))
      have hsum := preparation_finite_exceptional_union_le volume Jshort rect (fun _ => cutoff*(2*R))
        (fun _ _ => by positivity) hPoint
      apply hsum.trans
      apply ENNReal.ofReal_le_ofReal
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hs : (Jshort.card : ℝ) ≤ K := by exact_mod_cast
        ((Finset.card_filter_le _ _).trans ((Finset.card_range S.n).symm ▸ S.lengths))
      have hh : (K : ℝ)*cutoff ≤ H/4 := by
        have he : (K : ℝ) * H ≤ (H/4)*U := by
          calc
            _ ≤ ((K:ℝ)+1)*H := mul_le_mul_of_nonneg_right (by linarith) hH.le
            _ = (H/4)*U := by dsimp [U]; ring
        rw [show (K : ℝ)*cutoff = ((K : ℝ)*H)/U by dsimp [cutoff]; ring]
        exact (div_le_iff₀ (zero_lt_one.trans_le hU)).2 he
      have h2R : 0 ≤ 2*R := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hs hc).trans hh) h2R]
    have hlong : volume longBad ≤ ENNReal.ofReal ((1/4)*H*(2*R)) := by
      have hB₀ (j : ℕ) (hj : j ∈ Jlong) : 0 ≤ (1/4)*(S.cut (j+1)-S.cut j)*(2*R) :=
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (S.strict j
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).le)) (by positivity)
      apply (preparation_finite_exceptional_union_le volume Jlong (fun j => rect j \ V j)
        (fun j => (1/4)*(S.cut (j+1)-S.cut j)*(2*R)) hB₀ hVsmall).trans
      apply ENNReal.ofReal_le_ofReal
      have hs : (∑ j ∈ Jlong, (S.cut (j+1)-S.cut j)) ≤ H := by
        change _ ≤ b-a
        rw [← S.sum_lengths]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j hj _ => (sub_nonneg.mpr (S.strict j (Finset.mem_range.mp hj)).le))
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
    have hmeasure : volume (ribbonParams a b R \ G) ≤ ENNReal.ofReal (R*H) := by
      calc
        _ ≤ volume (Cfiber ∪ (shortBad ∪ longBad)) := measure_mono hcover
        _ ≤ volume Cfiber + (volume shortBad + volume longBad) :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ ≤ ENNReal.ofReal (R*H) := by
          rw [boundary_fibers_null,zero_add]
          refine (add_le_add hshort hlong).trans_eq ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    have ht := measure_diff_add_inter (μ := volume) (ribbonParams a b R) hGm
    rw [inter_eq_right.mpr hGR,rect_volume a b R hR.le] at ht
    have ha : ENNReal.ofReal (R*H)+ENNReal.ofReal (R*H) = ENNReal.ofReal ((b-a)*(2*R)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [H]
      ring
    have hplus : ENNReal.ofReal (R*H) + ENNReal.ofReal (R*H) ≤
        ENNReal.ofReal (R*H) + volume G := by
      rw [ha, ← ht]
      exact add_le_add_right hmeasure _
    exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hplus
  · intro q hq i x y hxy
    obtain ⟨j,hj,hq⟩ := mem_iUnion₂.mp hq
    exact hVgood j hj q hq i x y hxy

end PaperI.ModerateCorridor
