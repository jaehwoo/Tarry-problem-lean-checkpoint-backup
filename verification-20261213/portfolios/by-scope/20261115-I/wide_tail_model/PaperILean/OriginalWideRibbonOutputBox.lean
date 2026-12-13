import PaperILean.OriginalWideRibbonWidthProducts
import PaperILean.NullSliceWideAssembly

/-! The fixed box in the actual free output axes. Its widths are read in
the original tagged atlas before the four normal rows are moved and deleted. -/

noncomputable section
namespace PaperI.WideRibbon
open Set MeasureTheory OrderMSlice OrderMIncidence NullSlice
open scoped BigOperators ENNReal

def symmetricOutputBox {ι : Type*} (b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Set.Icc (-b i) (b i))

theorem mem_symmetricOutputBox {ι : Type*} {b : ι → ℝ} {x : ι → ℝ} :
    x ∈ symmetricOutputBox b ↔ ∀ i, |x i|≤b i := by
  simp only [symmetricOutputBox,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc,abs_le]

theorem symmetricOutputBox_measurable {ι : Type} [Fintype ι] (b : ι → ℝ) :
    MeasurableSet (symmetricOutputBox b) := by
  unfold symmetricOutputBox
  exact (measurableSet_pi Set.countable_univ).2 (Or.inl (fun _ _ => measurableSet_Icc))

theorem symmetricOutputBox_volume {ι : Type} [Fintype ι] {b : ι → ℝ} (h : ∀ i, 0≤b i) :
    volume (symmetricOutputBox b) = ENNReal.ofReal (∏ i, (2:ℝ)*b i) := by
  unfold symmetricOutputBox
  rw [volume_pi_pi]
  simp_rw [Real.volume_Icc,sub_neg_eq_add,← two_mul]
  rw [ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => mul_nonneg (by norm_num) (h i)

def freePlacement {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k) : FreeIndex r ≃ FreeIndex s := by
  apply (rowPlacement r s).subtypeEquiv
  intro i
  constructor
  · intro hi he
    obtain ⟨a,ha⟩ := he
    apply hi
    exact ⟨a,(rowPlacement r s).injective ((rowPlacement_normal r s a).trans ha)⟩
  · intro hi he
    obtain ⟨a,ha⟩ := he
    apply hi
    exact ⟨a,(rowPlacement_normal r s a).symm.trans (congrArg (rowPlacement r s) ha)⟩

@[simp] theorem freePlacement_value {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k) (i : FreeIndex r) :
    (freePlacement r s i).val = rowPlacement r s i.val := rfl

theorem freePlacement_width_product {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k)
    (b : MonomialIndex k → ℝ) (hNorm : ∀ i, b (s i)=1) :
    (∏ i : FreeIndex r, b (freePlacement r s i).val) = ∏ i : MonomialIndex k, b i := by
  have he : (∏ i : FreeIndex r, b (freePlacement r s i).val) = ∏ i : FreeIndex s, b i.val :=
    (freePlacement r s).prod_comp (fun i : FreeIndex s => b i.val)
  have hside : (∏ i : FreeIndex s ⊕ Fin 4, b (coefficientIndices s i)) =
      ∏ i : MonomialIndex k, b i := (coefficientIndices s).prod_comp b
  rw [Fintype.prod_sum_type] at hside
  simp only [coefficientIndices_free,coefficientIndices_normal,hNorm,Finset.prod_const_one,mul_one] at hside
  exact he.trans hside

/-- Row restoration is followed by a single fixed placement. This relation
recovers each retained slot for the same coefficient-output product box. -/
theorem wide_slice_output_index {k D : ℕ} (hD : 6≤D) (r : Fin 4 ↪ MonomialIndex k)
    (j : GraphRows false D ↪ MonomialIndex k) (P : SeedPolynomial)
    (Y : CoefficientSpace k) (i : FreeIndex r) :
    ((splitCoefficients r (wideOutputChange hD r j P Y)).1) i =
      changeGraphOutput j (wideGraphRowMatrix P) Y
        (freePlacement r ((widePhysicalGraphRows D hD).trans j) i).val := by
  rfl

theorem actual_wide_output_box_volume {k : ℕ} (r s : Fin 4 ↪ MonomialIndex k)
    (A : ℝ) (hA : 0≤A) (b : MonomialIndex k → ℝ) (hb : ∀ i, 0≤b i)
    (hNorm : ∀ i, b (s i)=1) :
    let B := symmetricOutputBox (fun i : FreeIndex r => A*b (freePlacement r s i).val)
    MeasurableSet B ∧
      volume B = ENNReal.ofReal ((2*A)^(Fintype.card (FreeIndex r)) * (∏ i, b i)) := by
  refine ⟨symmetricOutputBox_measurable _,?_⟩
  rw [symmetricOutputBox_volume (fun i => mul_nonneg hA (hb _))]
  congr 1
  have hMul : (∏ i : FreeIndex r, (2:ℝ)*(A*b (freePlacement r s i).val)) =
      ∏ i : FreeIndex r, (2*A)*b (freePlacement r s i).val := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [mul_assoc]
  rw [hMul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    freePlacement_width_product r s b hNorm]

end PaperI.WideRibbon
