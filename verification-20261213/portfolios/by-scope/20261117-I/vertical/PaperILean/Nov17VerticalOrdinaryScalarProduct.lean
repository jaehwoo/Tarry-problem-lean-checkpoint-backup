import PaperILean.Nov17VerticalOrdinaryGraphProduct
import PaperILean.ParentScalarRowCounts

/-! The scalar factors in I2574 and I2581 before the graph contribution.
The parent value has independent short and long amplitudes. -/

noncomputable section
namespace PaperI.VerticalRibbon

open WideRibbon
open scoped BigOperators

def ordinaryVerticalParentProduct (k m : ℕ) (L W : ℝ) : ℝ :=
  ∏ a ∈ parentRows k m, parentVerticalWidth L W a.1 a.2

open private PaperI.WideRibbon.parent_index_sums PaperI.WideRibbon.parent_vertical_correction
  PaperI.WideRibbon.parent_horizontal_correction from PaperILean.OriginalWideRibbonWidthProducts in
theorem ordinaryVerticalParentProduct_exact (k m : ℕ) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    let s := if m=2 then squareIndexSum k else (Nat.choose (k+2) 3:ℝ)
    ordinaryVerticalParentProduct k m L W =
      L^(-s+2*(k:ℝ))*W^(-s+parentPositiveHorizontalCount k m) := by
  intro s
  let Q := parentRows k m
  let f : ℕ × ℕ → ℝ := fun p => if p.2=0 then 1 else 0
  let g : ℕ × ℕ → ℝ := fun p => if p.1=0 then 1 else 0
  have hs (p : ℕ × ℕ) : p.swap ∈ Q ↔ p ∈ Q := by
    rcases p with ⟨i,j⟩
    by_cases hm : m=2 <;>
      simp [Q,parentRows,hm,mem_ordinaryRows,mem_triangularRows,add_comm,and_comm,or_comm]
  have hswap : (Q.map (Equiv.prodComm ℕ ℕ).toEmbedding) = Q := by
    ext p
    constructor
    · rintro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
      exact (hs q).2 hq
    · intro hp
      exact Finset.mem_map.mpr ⟨p.swap,(hs p).2 hp,Prod.swap_swap p⟩
  have hLong : (∑ p ∈ Q, f p)=k := by
    have he : (∑ p ∈ Q, f p) = ∑ p ∈ Q, g p := by
      conv_lhs => rw [← hswap,Finset.sum_map]
      rfl
    rw [he]
    exact PaperI.WideRibbon.parent_vertical_correction k m
  have hShort : (∑ p ∈ Q, (if p.2=0 then 0 else 1 : ℝ)) =
      parentPositiveHorizontalCount k m := by
    have hcom : (∑ p ∈ Q, (if p.2=0 then 0 else 1 : ℝ)) = ∑ p ∈ Q, (1-f p) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p.2=0 <;> simp [f,h]
    rw [hcom,Finset.sum_sub_distrib,hLong,Finset.sum_const,nsmul_eq_mul,mul_one]
    change ((parentRows k m).card:ℝ)-(k:ℝ)=_
    rw [PaperI.WideRibbon.parent_horizontal_correction]
    ring
  have hRow (p : ℕ×ℕ) :
      parentVerticalWidth L W p.1 p.2 =
        L^(-(p.1:ℝ)+2*f p)*W^(-(p.2:ℝ)+(if p.2=0 then 0 else 1 : ℝ)) := by
    by_cases h : p.2=0
    · simp only [parentVerticalWidth,h,if_true,Nat.cast_zero,neg_zero,zero_add,
        Real.rpow_zero,mul_one, f,mul_one]
      rw [sub_eq_neg_add]
    · simp [parentVerticalWidth,h,f,sub_eq_neg_add]
  obtain ⟨hLi,hWi⟩ := PaperI.WideRibbon.parent_index_sums k m
  have h' : (∑ p ∈ Q, (-(p.1:ℝ)+2*f p)) = -s+2*(k:ℝ) := by
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,hLong]
    change -(∑ p ∈ parentRows k m, (p.1:ℝ)) + 2 * (k:ℝ) = _
    rw [hLi]
  have h'' : (∑ p ∈ Q, (-(p.2:ℝ)+(if p.2=0 then 0 else 1 : ℝ))) =
      -s+parentPositiveHorizontalCount k m := by
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,hShort]
    change -(∑ p ∈ parentRows k m, (p.2:ℝ)) + parentPositiveHorizontalCount k m = _
    rw [hWi]
  unfold ordinaryVerticalParentProduct
  simp_rw [hRow]
  change (∏ p ∈ Q, L ^ (-(p.1:ℝ)+2*f p)*W^(-(p.2:ℝ)+(if p.2=0 then 0 else 1 : ℝ))) = _
  rw [Finset.prod_mul_distrib,← Real.rpow_sum_of_pos hL,← Real.rpow_sum_of_pos hW,h',h'']

def ordinaryVerticalScalarProduct (k m : ℕ) (L W : ℝ) : ℝ :=
  let D := derivativeDegree k m
  ordinaryVerticalParentProduct k m L W *
  (if m=2 then 1 else boundedWidthProduct (ordinaryRows D) L W) *
  boundedWidthProduct (ordinaryRows (D-3)) L W *
  (∏ r ∈ Finset.Icc 3 (D/2), boundedWidthProduct (ordinaryRows (D-2*r)) L W) *
  (∏ d ∈ Finset.Icc (D+1) (k-1), boundedWidthProduct (triangularRows d) L W)

theorem ordinaryVerticalScalarProduct_exact {k m : ℕ} (hm : 2≤m) (hmk : m≤k) {L W : ℝ}
    (hL : 0<L) (hW : 0<W) :
    ordinaryVerticalScalarProduct k m L W =
      L^(-scalarIndexSum k m+2*(k:ℝ))*W^(-scalarIndexSum k m+parentPositiveHorizontalCount k m) := by
  let c := parentPositiveHorizontalCount k m
  let s := if m=2 then squareIndexSum k else (Nat.choose (k+2) 3:ℝ)
  have hParent :
      ordinaryVerticalParentProduct k m L W =
        parentWidthProduct k m L W * (L^((k:ℝ)-c)*W^(c-(k:ℝ))) := by
    rw [ordinaryVerticalParentProduct_exact k m hL hW,parent_width_product_exact k m hL hW]
    change L ^ (-s + 2*(k:ℝ)) * W ^ (-s + c) =
      (L ^ (-s+c+k) * W^(-s+k))*(L^((k:ℝ)-c)*W^(c-(k:ℝ)))
    calc
      _ = (L ^ (-s+c+k) * L^((k:ℝ)-c)) * (W^(-s+k)*W^(c-(k:ℝ))) := by
        rw [← Real.rpow_add hL,← Real.rpow_add hW]
        congr 1 <;> congr 1 <;> ring
      _ = _ := by ring
  have hScalar :
      ordinaryVerticalScalarProduct k m L W = scalarWidthProduct k m L W *
          (L^((k:ℝ)-c)*W^(c-(k:ℝ))) := by
    unfold ordinaryVerticalScalarProduct scalarWidthProduct
    rw [hParent]
    ring
  rw [hScalar,scalar_width_product_exact hm hmk hL hW]
  change (L ^ (-scalarIndexSum k m+c+k) * W ^ (-scalarIndexSum k m+k)) *
    (L^((k:ℝ)-c)*W^(c-(k:ℝ))) = _
  calc
    _ = (L ^ (-scalarIndexSum k m+c+k) * L^((k:ℝ)-c)) *
        (W ^ (-scalarIndexSum k m+k)*W^(c-(k:ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hL,← Real.rpow_add hW]
      congr 1 <;> congr 1 <;> ring

end PaperI.VerticalRibbon
