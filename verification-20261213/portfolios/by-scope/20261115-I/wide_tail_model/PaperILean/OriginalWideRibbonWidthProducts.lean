import PaperILean.OriginalWideRibbonIndexSums

/-! Translate all of the ordinary scalar and curvature widths into their
exact exponent products, keeping the parent scalar separate. -/

noncomputable section
namespace PaperI.WideRibbon
open scoped BigOperators

theorem ordinary_rows_match_atlas {d i j : ℕ} :
    (i,j) ∈ ordinaryRows d ↔ StrongAtlasFixedInjectivity.indexBound false d i j := by
  rw [mem_ordinaryRows]
  simp [StrongAtlasFixedInjectivity.indexBound]

theorem graph_rows_match_atlas {D i j : ℕ} :
    (i,j) ∈ ordinaryGraphRows D ↔ StrongAtlasFixedInjectivity.graphBound false D i j := by
  simp only [ordinaryGraphRows,Finset.mem_insert,Prod.mk.injEq,ordinary_rows_match_atlas,
    StrongAtlasFixedInjectivity.graphBound,Bool.false_eq_true,if_false]
  tauto

private theorem zero_ordinary (d : ℕ) : (0,0)∈ordinaryRows d := by simp [mem_ordinaryRows]
private theorem zero_triangle (d : ℕ) : (0,0)∈triangularRows d := by simp [mem_triangularRows]

def parentRows (k m : ℕ) : Finset (ℕ × ℕ) :=
  (if m=2 then ordinaryRows k else triangularRows k).erase (0,0)

def boundedWidthProduct (R : Finset (ℕ × ℕ)) (w H : ℝ) : ℝ :=
  ∏ p ∈ R, w^(-(p.1:ℝ)) * H^(-(p.2:ℝ))

def parentWidthProduct (k m : ℕ) (w H : ℝ) : ℝ :=
  ∏ p ∈ parentRows k m, w^(-(p.1:ℝ)+1) * H^(-(p.2:ℝ)+(if p.1=0 then 1 else 0))

def curvatureWidthProduct (D : ℕ) (w H : ℝ) : ℝ :=
  ∏ p ∈ curvatureGraphRows D, w^(2-(p.1:ℝ)) * H^(-(p.2:ℝ))

private theorem product_widths {ι : Type*} (S : Finset ι) {w H : ℝ} (hw : 0<w) (hH : 0<H)
    (x y : ι → ℝ) :
    (∏ p∈S, w^(x p)*H^(y p)) = w^(∑ p∈S, x p)*H^(∑ p∈S, y p) := by
  rw [Finset.prod_mul_distrib,Real.rpow_sum_of_pos hw,Real.rpow_sum_of_pos hH]

private theorem boundedWidthProduct_weight (S : Finset (ℕ × ℕ)) {w H : ℝ} (hw : 0<w) (hH : 0<H)
    (s : ℝ) (h₁ : (∑ p ∈ S, (p.1:ℝ)) = s) (h₂ : (∑ p ∈ S, (p.2:ℝ)) = s) :
    boundedWidthProduct S w H = w^(-s)*H^(-s) := by
  rw [boundedWidthProduct,product_widths S hw hH,Finset.sum_neg_distrib,Finset.sum_neg_distrib,h₁,h₂]

private theorem ordinaryBoundedWidthProduct (d : ℕ) {w H : ℝ} (hw : 0<w) (hH : 0<H) :
    boundedWidthProduct (ordinaryRows d) w H = w^(-squareIndexSum d)*H^(-squareIndexSum d) :=
  boundedWidthProduct_weight _ hw hH _ (ordinary_row_index_sums d).1 (ordinary_row_index_sums d).2

private theorem triangularBoundedWidthProduct (d : ℕ) {w H : ℝ} (hw : 0<w) (hH : 0<H) :
    boundedWidthProduct (triangularRows d) w H = w^(-(Nat.choose (d+2) 3:ℝ))*H^(-(Nat.choose (d+2) 3:ℝ)) :=
  boundedWidthProduct_weight _ hw hH _ (triangular_row_index_sums d).1 (triangular_row_index_sums d).2

theorem curvature_width_product_exact {D : ℕ} (hD : 6≤D) {w H : ℝ} (hw : 0<w) (hH : 0<H) :
    curvatureWidthProduct D w H = w^(-graphCurvatureHorizontalSum D)*H^(-graphCurvatureVerticalSum D) := by
  obtain ⟨h₁,h₂⟩ := graph_curvature_row_index_sums hD
  have hSigned : (∑ p ∈ curvatureGraphRows D, (2-(p.1:ℝ))) = -graphCurvatureHorizontalSum D := by
    calc
      _ = ∑ p ∈ curvatureGraphRows D, -((p.1:ℝ)-2) := Finset.sum_congr rfl (fun p _ => by ring)
      _ = _ := by rw [Finset.sum_neg_distrib,h₁]
  rw [curvatureWidthProduct,product_widths _ hw hH,hSigned,Finset.sum_neg_distrib,h₂]

private theorem triangle_card_real (d : ℕ) :
    ((triangularRows d).card:ℝ)=((d:ℝ)+1)*((d:ℝ)+2)/2 := by
  have hf :
      (∑ p ∈ triangularRows d, (1:ℝ)) = ∑ i ∈ Finset.range (d+1), ((d+1-i:ℕ):ℝ) := by
    unfold triangularRows ordinaryRows
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    have h : ((Finset.range (d+1)).filter fun j => i+j≤d)=Finset.range (d+1-i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [h]
    simp
  have hR :
      (∑ i ∈ Finset.range (d+1), ((d+1-i:ℕ):ℝ)) = ∑ i ∈ Finset.range (d+1), ((i+1:ℕ):ℝ) := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans
      (Finset.sum_range_reflect (fun i : ℕ => ((i+1:ℕ):ℝ)) (d+1))
    have hi' := Finset.mem_range.mp hi
    norm_cast
    omega
  have hs :
      ∑ i ∈ Finset.range (d+1), ((i+1:ℕ):ℝ) = ((d:ℝ)+1)*((d:ℝ)+2)/2 := by
    clear hf hR
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      push_cast
      ring
  rw [← hs,← hR,← hf]
  simp

private theorem parent_horizontal_correction (k m : ℕ) :
    ((parentRows k m).card:ℝ)=parentPositiveHorizontalCount k m+k := by
  by_cases hm : m=2
  · rw [parentRows,if_pos hm,Finset.card_erase_of_mem (zero_ordinary k),
      parentPositiveHorizontalCount,if_pos hm]
    have hcard : 1≤(ordinaryRows k).card := Finset.one_le_card.mpr ⟨(0,0),zero_ordinary k⟩
    rw [Nat.cast_sub hcard]
    simp only [ordinaryRows,Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · rw [parentRows,if_neg hm,Finset.card_erase_of_mem (zero_triangle k),
      parentPositiveHorizontalCount,if_neg hm]
    have hcard : 1≤(triangularRows k).card := Finset.one_le_card.mpr ⟨(0,0),zero_triangle k⟩
    rw [Nat.cast_sub hcard,triangle_card_real,Nat.cast_one]
    ring

private def verticalAxisIndex (j : ℕ) : ℕ × ℕ := (0,j+1)

private theorem parent_vertical_correction (k m : ℕ) :
    (∑ p ∈ parentRows k m, (if p.1=0 then 1 else 0 : ℝ)) = k := by
  have hSet :
      (parentRows k m).filter (fun p : ℕ × ℕ => p.1=0) =
        (Finset.range k).image verticalAxisIndex := by
    ext p
    simp only [parentRows,Finset.mem_filter,Finset.mem_erase,Finset.mem_image,Finset.mem_range]
    have hP : ∀ j : ℕ, (0,j) ∈ (if m=2 then ordinaryRows k else triangularRows k) ↔ j≤k := by
      intro j
      by_cases hm : m=2 <;> simp [hm,mem_ordinaryRows,mem_triangularRows]
    constructor
    · rintro ⟨⟨hp,hMem⟩,h0⟩
      obtain ⟨i,j⟩ := p
      change i=0 at h0
      subst i
      have hj : j≠0 := fun h => hp (by simp [h])
      have hjK := (hP j).mp hMem
      exact ⟨j-1,by omega,by unfold verticalAxisIndex; apply Prod.ext <;> omega⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨by simp [verticalAxisIndex],(hP _).mpr (by omega)⟩,rfl⟩
  rw [← Finset.sum_filter,hSet]
  have hinj : Function.Injective verticalAxisIndex := by
    intro a b hab
    have h := congrArg Prod.snd hab
    dsimp [verticalAxisIndex] at h
    omega
  rw [Finset.sum_const,Finset.card_image_of_injective _ hinj,Finset.card_range]
  simp [nsmul_eq_mul]

private theorem parent_index_sums (k m : ℕ) :
    let s := if m=2 then squareIndexSum k else (Nat.choose (k+2) 3:ℝ)
    (∑ p ∈ parentRows k m, (p.1:ℝ)) = s ∧ (∑ p ∈ parentRows k m, (p.2:ℝ)) = s := by
  dsimp only
  by_cases hm : m=2
  · rw [if_pos hm,parentRows,if_pos hm]
    obtain ⟨h₁,h₂⟩ := ordinary_row_index_sums k
    refine ⟨?_,?_⟩
    · simpa only [Prod.fst,Nat.cast_zero,add_zero,h₁] using
        Finset.sum_erase_add (ordinaryRows k) (fun p => (p.1:ℝ)) (zero_ordinary k)
    · simpa only [Prod.snd,Nat.cast_zero,add_zero,h₂] using
        Finset.sum_erase_add (ordinaryRows k) (fun p => (p.2:ℝ)) (zero_ordinary k)
  · rw [if_neg hm,parentRows,if_neg hm]
    obtain ⟨h₁,h₂⟩ := triangular_row_index_sums k
    refine ⟨?_,?_⟩
    · simpa only [Prod.fst,Nat.cast_zero,add_zero,h₁] using
        Finset.sum_erase_add (triangularRows k) (fun p => (p.1:ℝ)) (zero_triangle k)
    · simpa only [Prod.snd,Nat.cast_zero,add_zero,h₂] using
        Finset.sum_erase_add (triangularRows k) (fun p => (p.2:ℝ)) (zero_triangle k)

theorem parent_width_product_exact (k m : ℕ) {w H : ℝ} (hw : 0<w) (hH : 0<H) :
    let s := if m=2 then squareIndexSum k else (Nat.choose (k+2) 3:ℝ)
    parentWidthProduct k m w H = w^(-s+parentPositiveHorizontalCount k m+k)*H^(-s+k) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := parent_index_sums k m
  unfold parentWidthProduct
  rw [product_widths _ hw hH,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,Finset.sum_neg_distrib,h₁,h₂,parent_vertical_correction,Finset.sum_const,
    nsmul_eq_mul,mul_one,parent_horizontal_correction]
  congr 1
  ring_nf

private theorem scalar_layers_product (S : Finset ℕ) (K : ℕ → ℝ) {w H : ℝ}
    (hw : 0<w) (hH : 0<H) :
    (∏ d ∈ S, w^(-K d)*H^(-K d)) = w^(-(∑ d∈S, K d))*H^(-(∑ d∈S, K d)) := by
  rw [product_widths S hw hH]
  simp only [Finset.sum_neg_distrib]

private theorem lower_parent_range_sum (k : ℕ) :
    (∑ d ∈ Finset.range (k+1), (Nat.choose (d+2) 3:ℝ)) = (chi k:ℝ) := by
  induction k with
  | zero => norm_num [chi]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    unfold chi
    have hc : Nat.choose (k+1+3) 4 = Nat.choose (k+3) 3 + Nat.choose (k+3) 4 := by
      exact Nat.choose_succ_succ (k+3) 3
    rw [hc,Nat.cast_add]
    ring

theorem lower_parent_triangle_sum {D k : ℕ} (hk : D≤k) :
    (∑ d ∈ Finset.Icc (D+1) k, (Nat.choose (d+2) 3:ℝ)) = (chi k:ℝ)-chi D := by
  have hI : Finset.Icc (D+1) k=Finset.Ico (D+1) (k+1) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [hI,Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hk),lower_parent_range_sum,lower_parent_range_sum]

/-- The strong derivative scalar blocks carry all of the indicated rows.
For a higher parent order, its own triangular block replaces the original
constant row and the positive lower-order blocks remain separately indexed. -/
def scalarWidthProduct (k m : ℕ) (w H : ℝ) : ℝ :=
  let D := derivativeDegree k m
  parentWidthProduct k m w H *
  (if m=2 then 1 else boundedWidthProduct (ordinaryRows D) w H) *
  boundedWidthProduct (ordinaryRows (D-3)) w H *
  (∏ r ∈ Finset.Icc 3 (D/2), boundedWidthProduct (ordinaryRows (D-2*r)) w H) *
  (∏ d ∈ Finset.Icc (D+1) (k-1), boundedWidthProduct (triangularRows d) w H)

theorem scalar_width_product_exact {k m : ℕ} (hm : 2≤m) (hmK : m≤k) {w H : ℝ}
    (hw : 0<w) (hH : 0<H) :
    scalarWidthProduct k m w H =
      w^(-scalarIndexSum k m+parentPositiveHorizontalCount k m+k)*H^(-scalarIndexSum k m+k) := by
  let D := derivativeDegree k m
  let c := parentPositiveHorizontalCount k m
  let u := squareIndexSum (D-3)
  let v := ∑ r ∈ Finset.Icc 3 (D/2), squareIndexSum (D-2*r)
  let a := ∑ d ∈ Finset.Icc (D+1) (k-1), (Nat.choose (d+2) 3:ℝ)
  have hOrd0 : boundedWidthProduct (ordinaryRows (D-3)) w H = w^(-u)*H^(-u) :=
    ordinaryBoundedWidthProduct _ hw hH
  have hOrd : (∏ r ∈ Finset.Icc 3 (D/2), boundedWidthProduct (ordinaryRows (D-2*r)) w H) =
      w^(-v)*H^(-v) := by
    simp_rw [ordinaryBoundedWidthProduct _ hw hH]
    exact scalar_layers_product _ _ hw hH
  have hTri : (∏ d ∈ Finset.Icc (D+1) (k-1), boundedWidthProduct (triangularRows d) w H) =
      w^(-a)*H^(-a) := by
    simp_rw [triangularBoundedWidthProduct _ hw hH]
    exact scalar_layers_product _ _ hw hH
  change parentWidthProduct k m w H * (if m=2 then 1 else boundedWidthProduct (ordinaryRows D) w H) *
      boundedWidthProduct (ordinaryRows (D-3)) w H * _ * _ = _
  rw [parent_width_product_exact k m hw hH,hOrd0,hOrd,hTri]
  by_cases he : m=2
  · subst m
    have hD : D=k := by dsimp [D,derivativeDegree]; omega
    have hVa : a=0 := by
      dsimp [a]
      rw [hD,Finset.Icc_eq_empty (by omega),Finset.sum_empty]
    have hs : scalarIndexSum k 2=squareIndexSum k+u+v := by
      unfold scalarIndexSum
      change squareIndexSum D+u+v+↑(chi k)-↑(chi D)=_
      rw [hD]
      ring
    rw [if_pos rfl,if_pos rfl,hVa,neg_zero,Real.rpow_zero,Real.rpow_zero,mul_one,mul_one,mul_one,hs]
    calc
      _ = (w^(-squareIndexSum k+parentPositiveHorizontalCount k 2+k)*w^(-u)*w^(-v))*
          (H^(-squareIndexSum k+k)*H^(-u)*H^(-v)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hw,← Real.rpow_add hw,← Real.rpow_add hH,← Real.rpow_add hH]
        congr 1 <;> congr 1 <;> ring
  · have hDk : D+1≤k := by dsimp [D,derivativeDegree]; omega
    let s : ℝ := (Nat.choose (k+2) 3:ℝ)
    have hLower : a+s=(chi k:ℝ)-chi D := by
      rw [← lower_parent_triangle_sum (k:=k) (D:=D) (by omega)]
      have h := Finset.sum_Icc_succ_top (a:=D+1) (b:=k-1)
        (by omega : D+1≤k-1+1) (fun d => (Nat.choose (d+2) 3:ℝ))
      rw [Nat.sub_add_cancel (by omega : 1≤k)] at h
      exact h.symm
    have hs : scalarIndexSum k m=squareIndexSum D+u+v+a+s := by
      unfold scalarIndexSum
      change squareIndexSum D+u+v+↑(chi k)-↑(chi D)=_
      linarith only [hLower]
    rw [if_neg he,if_neg he,ordinaryBoundedWidthProduct _ hw hH,hs]
    change w^(-s+c+k)*H^(-s+k)*(w^(-squareIndexSum D)*H^(-squareIndexSum D))*
      (w^(-u)*H^(-u))*(w^(-v)*H^(-v))*(w^(-a)*H^(-a)) =
      w^(-(squareIndexSum D+u+v+a+s)+c+k)*H^(-(squareIndexSum D+u+v+a+s)+k)
    calc
      _ = (w^(-s+c+k)*w^(-squareIndexSum D)*w^(-u)*w^(-v)*w^(-a))*
          (H^(-s+k)*H^(-squareIndexSum D)*H^(-u)*H^(-v)*H^(-a)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hw,← Real.rpow_add hw,← Real.rpow_add hw,← Real.rpow_add hw,
          ← Real.rpow_add hH,← Real.rpow_add hH,← Real.rpow_add hH,← Real.rpow_add hH]
        congr 1 <;> congr 1 <;> ring

end PaperI.WideRibbon
