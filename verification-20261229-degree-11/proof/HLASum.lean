import FSlice
import RealNetVolume
import FOrdered
import DBandDisplacement

/-! I1589–1593, II1592–1633. The box is in the original upper group.
The fifth coordinate is the y translation and uses the larger of H and UW. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

def Box (H U W B q : ℝ) (x : Gp) :=
  let M := max H (U*W)
  |x 0| ≤ B*H ∧ |x 1| ≤ B*(H*U) ∧ |x 2| ≤ B*(H*M) ∧
    |x 3| ≤ B*U ∧ |x 4| ≤ B*M ∧ |x 5| ≤ B*W ∧ x 0 = q

def Frames (m : ℕ) (P K β C G H U W B : ℝ) (Y : Set (CoefficientSpace 11)) :=
  ∃ levels : Fin m → ℝ, ∀ J ∈ Y, ∃ (l : Gp) (h : Tuple m),
    Window K J h ∧ Alternative 11 P (G/C) β h ∧ ‖l‖ ≤ B ∧ ‖h 0‖ ≤ B ∧
      ∀ i, ∃ x y, Box H U W B (levels i) x ∧ ‖y‖ ≤ B ∧
        h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y

def Weight (H U W : ℝ) (large : Bool) :=
  (if large then H^744*U^1017*W^750 else H^1726)⁻¹ *
    (H^2*U^2*W*(max H (U*W))^2)^(if large then 2 else 3 : ℕ)

end PaperII.LAChart
end

/-! Use one representative per occupied pair of dyadic indices, case
and sign. The chosen representative always belongs to the original relation. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

open PaperII.DChart (index)

private theorem clock_pair {σ : ℝ} (hs : σ*σ = 1) : σ ∈ ({1,-1} : Finset ℝ) := by
  have he : (σ-1)*(σ+1) = 0 := by nlinarith only [hs]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith only [h])

theorem finite_grouping {α : Type} {H B : ℝ} (Y : Set (CoefficientSpace 11))
    (A : α → ℝ → CoefficientSpace 11 → Prop) (large : α → Bool) (U W : α → ℝ)
    (hY : ∀ J ∈ Y, ∃ p σ, A p σ J)
    (ha : ∀ p σ J, A p σ J → σ*σ = 1 ∧ U p ≤ B*H ∧ W p ≤ B*H) :
    ∃ (n : ℕ) (g : Fin n → α) (s : Fin n → ℝ),
      (∀ i, ∃ J, A (g i) (s i) J) ∧
      (∀ z, ((Finset.univ.filter fun i => (index (U (g i)),index (W (g i))) = z).card : ℝ) ≤ 4) ∧
      Y ⊆ ⋃ i, {J | ∃ p, A p (s i) J ∧ large p = large (g i) ∧
        index (U p) = index (U (g i)) ∧ index (W p) = index (W (g i))} := by
  let tag := fun p => (large p,index (U p),index (W p))
  let S : Set ((Bool × ℕ × ℕ) × ℝ) :=
    {z | ∃ p, tag p = z.1 ∧ ∃ J ∈ Y, A p z.2 J}
  let R := Finset.range (index (B*H) + 1)
  let T : Finset ((Bool × ℕ × ℕ) × ℝ) :=
    (Finset.univ ×ˢ (R ×ˢ R)) ×ˢ {1,-1}
  have hfin : S.Finite := by
    refine T.finite_toSet.subset ?_
    rintro ⟨z,σ⟩ ⟨p,hp,J,_,hJ⟩
    change tag p = z at hp
    subst z
    obtain ⟨hs,hq⟩ := ha p σ J hJ
    have h1 : index (U p) ≤ index (B*H) := Nat.log_mono_right (Nat.floor_mono hq.1)
    have h2 : index (W p) ≤ index (B*H) := Nat.log_mono_right (Nat.floor_mono hq.2)
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
        Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩⟩,clock_pair hs⟩
  letI := hfin.fintype
  let n := Fintype.card S
  let φ : Fin n ≃ S := (Fintype.equivFin S).symm
  let s (i : Fin n) := (φ i).val.2
  have rep (i : Fin n) : ∃ p, tag p = (φ i).val.1 ∧ ∃ J, A p (s i) J := by
    obtain ⟨p,hp,J,_,hJ⟩ := (φ i).property
    exact ⟨p,hp,J,hJ⟩
  choose g hg hA using rep
  refine ⟨n,g,s,hA,?_,?_⟩
  · intro b
    let I := Finset.univ.filter fun i => (index (U (g i)),index (W (g i))) = b
    let X : Finset (Bool × ℝ) := Finset.univ ×ˢ {1,-1}
    have hin : I.card ≤ X.card := by
      apply Finset.card_le_card_of_injOn (fun i => (large (g i),s i))
      · intro i _
        obtain ⟨J,hJ⟩ := hA i
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,clock_pair (ha _ _ _ hJ).1⟩
      · intro i hi j hj he
        apply φ.injective
        apply Subtype.ext
        have ks := congrArg Prod.snd he
        have kl := congrArg Prod.fst he
        refine Prod.ext ?_ ks
        rw [← hg,← hg]
        exact Prod.ext kl
          ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have h4 : I.card ≤ 4 := hin.trans (by norm_num [X])
    exact_mod_cast h4
  · intro J hJ
    obtain ⟨p,σ,hp⟩ := hY J hJ
    have hz : (tag p,σ) ∈ S := ⟨p,rfl,J,hJ,hp⟩
    obtain ⟨i,hi⟩ := φ.surjective ⟨(tag p,σ),hz⟩
    have hs : s i = σ := congrArg (fun z : S => z.val.2) hi
    have ht : (φ i).val.1 = tag p := congrArg (fun z : S => z.val.1) hi
    have he := ht.symm.trans (hg i).symm
    exact Set.mem_iUnion.mpr ⟨i,p,hs.symm ▸ hp,congrArg Prod.fst he,
      congrArg (fun z => z.2.1) he,congrArg (fun z => z.2.2) he⟩

#print axioms clock_pair
#print axioms finite_grouping
end PaperII.LAChart
end

/-! Exact parabolic and cubic prices and a summable majorant.
One power of the displacement product is retained in the denominator
in exchange for one power of H on each side. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

open PaperII.DChart (index geo geo_nonneg geo_power geo_sum)
open Finset

variable {H U W B : ℝ}

theorem prices (hh : 0 < H) (hu : 0 < U) (hw : 0 < W) :
    (U*W ≤ H → Weight H U W false = (H^1714)⁻¹ * U^6*W^3) ∧
    (H ≤ U*W → Weight H U W true = (H^740)⁻¹ * (U^1009)⁻¹ * (W^744)⁻¹) := by
  constructor
  · intro h
    simp only [Weight,Bool.false_eq_true,if_false,max_eq_left h]
    field_simp
    ring
  · intro h
    simp only [Weight,if_true,max_eq_right h]
    field_simp
    ring

theorem sum_majorant {large : Bool} (hH : 1 ≤ H) (hb : 1 ≤ B)
    (hU : 1 ≤ U) (hW : 1 ≤ W)
    (hr : if large then H ≤ U*W else U*W ≤ B*H) :
    Weight H U W large ≤ B^13 * (H^1139)⁻¹ * U⁻¹ * W⁻¹ := by
  have hh := zero_lt_one.trans_le hH
  have hu := zero_lt_one.trans_le hU
  have hw := zero_lt_one.trans_le hW
  cases large
  · have hs : U*W ≤ B*H := hr
    have hm : max H (U*W) ≤ B*H := max_le (le_mul_of_one_le_left hh.le hb) hs
    have hm0 := hh.trans_le (le_max_left H (U*W))
    calc
      _ = ((U*W)^7 * (max H (U*W))^6) * (H^1720)⁻¹ * U⁻¹ * W⁻¹ * (W^3)⁻¹ := by
        simp only [Weight,Bool.false_eq_true,if_false]
        field_simp
        ring
      _ ≤ ((B*H)^7 * (B*H)^6) * (H^1720)⁻¹ * U⁻¹ * W⁻¹ * 1 := by
        have hz := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=3) hW)
        exact mul_le_mul (by gcongr) hz (by positivity) (by positivity)
      _ = B^13 * (H^1707)⁻¹ * U⁻¹ * W⁻¹ := by field_simp; ring
      _ ≤ _ := by
        have hlow := one_div_le_one_div_of_le (pow_pos hh 1139) (pow_le_pow_right₀ hH (by decide : 1139 ≤ 1707))
        simp only [one_div] at hlow
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlow (by positivity)) (by positivity)) (by positivity)
  · have hs : H ≤ U*W := hr
    rw [(prices hh hu hw).2 hs]
    have h' := one_div_le_one_div_of_le (pow_pos hh 743)
      (pow_le_pow_left₀ hh.le hs 743)
    simp only [one_div] at h'
    have hu' := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=265) hU)
    have hb' := one_le_pow₀ (n:=13) hb
    calc
      _ = (H^740)⁻¹ * ((U*W)^743)⁻¹ * (U^265)⁻¹ * U⁻¹ * W⁻¹ := by field_simp; ring
      _ ≤ (H^740)⁻¹ * (H^743)⁻¹ * B^13 * U⁻¹ * W⁻¹ := by
        have hu'' := hu'.trans hb'
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left h' (by positivity)) hu'' (by positivity)
            (by positivity)) (by positivity)) (by positivity)
      _ = B^13 * (H^1483)⁻¹ * U⁻¹ * W⁻¹ := by field_simp; ring_nf; simp
      _ ≤ _ := by
        have hinv := inv_anti₀ (pow_pos hh 1139) (pow_le_pow_right₀ hH (by decide : 1139 ≤ 1483))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity)) (by positivity)

#print axioms prices
#print axioms sum_majorant
end PaperII.LAChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

open PaperII.DChart (index geo geo_nonneg geo_power geo_sum)
open Finset

private theorem pair_sum (I J : Finset ℕ) :
    ∑ z ∈ I ×ˢ J, geo z.1 * geo z.2 ≤ 4 := by
  rw [sum_product]
  change ∑ i ∈ I, ∑ j ∈ J, geo i * geo j ≤ _
  simp_rw [← mul_sum]
  rw [← sum_mul]
  exact (mul_le_mul (geo_sum I) (geo_sum J) (sum_nonneg fun _ _ => geo_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

theorem weight_sum {ι : Type} {H B D : ℝ} (S : Finset ι) (large : ι → Bool)
    (U W cost : ι → ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i ∈ S, 1 ≤ U i) (hw : ∀ i ∈ S, 1 ≤ W i)
    (hr : ∀ i ∈ S, if large i then H ≤ U i * W i else U i * W i ≤ B*H)
    (hc : ∀ i ∈ S, cost i ≤ D * Weight H (U i) (W i) (large i))
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) :
    ∑ i ∈ S, cost i ≤ 16 * D * B^13 * H^(-(1139:ℝ)) := by
  have hh := zero_lt_one.trans_le hH
  let T := fun i => (index (U i),index (W i))
  let I := S.image fun i => index (U i)
  let J := S.image fun i => index (W i)
  let g := fun z : ℕ × ℕ => geo z.1 * geo z.2
  let R := D*(B^13*(H^1139)⁻¹)
  have hr0 : 0 ≤ R := by unfold R; positivity
  have hmap (i) (hi : i ∈ S) : T i ∈ I ×ˢ J :=
    mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
  have hd : (H^1139)⁻¹ ≤ H^(-(1139:ℝ)) := by
    rw [← Real.rpow_natCast H 1139,← Real.rpow_neg hh.le]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  rw [← sum_fiberwise_of_maps_to hmap cost]
  refine le_trans ?_ (show 4*R*4 ≤ 16*D*B^13*H^(-(1139:ℝ)) by
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 16*D*B^13 by positivity)
    unfold R
    linarith only [h])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_sum I J) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  let L := S.filter (fun i => T i = z)
  have hg : 0 ≤ g z := mul_nonneg (geo_nonneg _) (geo_nonneg _)
  change ∑ i ∈ L, cost i ≤ 4 * R * g z
  calc
    _ ≤ ∑ _i ∈ L, R * g z := by
      refine sum_le_sum ?_
      intro i hi
      have his : i ∈ S := (mem_filter.mp hi).1
      have hiz : T i = z := (mem_filter.mp hi).2
      rw [← hiz]
      have hp := (hc i his).trans (mul_le_mul_of_nonneg_left
        (sum_majorant hH hB (hu i his) (hw i his) (hr i his)) hD)
      have hu' : (U i)⁻¹ ≤ geo (index (U i)) := by
        simpa only [pow_one] using geo_power (by decide : 0 < 1) (hu i his)
      have hw' : (W i)⁻¹ ≤ geo (index (W i)) := by
        simpa only [pow_one] using geo_power (by decide : 0 < 1) (hw i his)
      have hw0 := zero_lt_one.trans_le (hw i his)
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul hu' hw' (by positivity) (geo_nonneg _)) hr0
      exact hp.trans ((show D * (B^13 * (H^1139)⁻¹ * (U i)⁻¹ * (W i)⁻¹) =
        R * ((U i)⁻¹*(W i)⁻¹) by unfold R; ring).le.trans hmul)
    _ = (L.card:ℝ) * (R * g z) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4 * (R * g z) := mul_le_mul_of_nonneg_right (hm z) (mul_nonneg hr0 hg)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms pair_sum
#print axioms weight_sum
end PaperII.LAChart
end
