import PaperILean.OriginalWideRibbonPowers

/-! Paper I I2493–2510 and I2534–2539 for the ordinary chart. The
index sets here are the literal square, triangle and retained graph rows. -/

noncomputable section
namespace PaperI.WideRibbon
open scoped BigOperators

def ordinaryRows (d : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (d+1) ×ˢ Finset.range (d+1)

def triangularRows (d : ℕ) : Finset (ℕ × ℕ) :=
  (ordinaryRows d).filter (fun ij => ij.1+ij.2≤d)

def ordinaryGraphRows (D : ℕ) : Finset (ℕ × ℕ) :=
  insert (D-2,0) (insert (0,D-2) (ordinaryRows (D-3)))

def curvatureGraphRows (D : ℕ) : Finset (ℕ × ℕ) :=
  (ordinaryGraphRows D).filter (fun ij : ℕ × ℕ => 2 ≤ ij.1)

theorem mem_ordinaryRows {d : ℕ} {ij : ℕ × ℕ} :
    ij∈ordinaryRows d ↔ ij.1≤d ∧ ij.2≤d := by
  simp [ordinaryRows,Nat.lt_succ_iff]

theorem mem_triangularRows {d : ℕ} {ij : ℕ × ℕ} :
    ij∈triangularRows d ↔ ij.1+ij.2≤d := by
  rw [triangularRows,Finset.mem_filter,mem_ordinaryRows]
  omega

private theorem sum_range_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (i:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

private theorem sum_rectangular_fst (n m : ℕ) :
    (∑ p ∈ Finset.range n ×ˢ Finset.range m, (p.1:ℝ)) =
      (m:ℝ)*((n:ℝ)*((n:ℝ)-1)/2) := by
  simp only [Finset.sum_product,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← Finset.mul_sum,sum_range_real]

private theorem sum_rectangular_snd (n m : ℕ) :
    (∑ p ∈ Finset.range n ×ˢ Finset.range m, (p.2:ℝ)) =
      (n:ℝ)*((m:ℝ)*((m:ℝ)-1)/2) := by
  simp only [Finset.sum_product,Finset.sum_const,Finset.card_range,nsmul_eq_mul,sum_range_real]

theorem ordinary_row_index_sums (d : ℕ) :
    (∑ p ∈ ordinaryRows d, (p.1:ℝ)) = squareIndexSum d ∧
      (∑ p ∈ ordinaryRows d, (p.2:ℝ)) = squareIndexSum d := by
  unfold ordinaryRows squareIndexSum
  rw [sum_rectangular_fst,sum_rectangular_snd,Nat.cast_add,Nat.cast_one]
  constructor <;> ring

theorem choose_hockey_sum (n k : ℕ) :
    (∑ j ∈ Finset.range n, Nat.choose j k) = Nat.choose n (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

private theorem triangle_snd_sum (d : ℕ) :
    (∑ p ∈ triangularRows d, (p.2:ℝ)) = (Nat.choose (d+2) 3:ℝ) := by
  unfold triangularRows ordinaryRows
  rw [Finset.sum_filter,Finset.sum_product]
  have hInner (i : ℕ) (hi : i ∈ Finset.range (d+1)) :
      (∑ j ∈ Finset.range (d+1), if i+j≤d then (j:ℝ) else 0) =
        (Nat.choose (d+1-i) 2:ℝ) := by
    rw [← Finset.sum_filter]
    have h : ((Finset.range (d+1)).filter (fun j => i+j≤d)) = Finset.range (d+1-i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [h, ← Nat.cast_sum,Finset.sum_range_id,Nat.choose_two_right]
  rw [Finset.sum_congr rfl hInner]
  have hrefl := Finset.sum_range_reflect (fun i => (Nat.choose (i+1) 2:ℝ)) (d+1)
  have hShift :
      (∑ i ∈ Finset.range (d+1), (Nat.choose (d+1-i) 2:ℝ)) =
        ∑ i ∈ Finset.range (d+1), (Nat.choose (i+1) 2:ℝ) := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans hrefl
    have hi' := Finset.mem_range.mp hi
    have hEq : d+1-i = d+1-1-i+1 := by omega
    rw [hEq]
  rw [hShift, ← Nat.cast_sum, ← choose_hockey_sum (d+2) 2]
  conv_rhs => rw [Finset.sum_range_succ']
  simp

theorem triangular_row_index_sums (d : ℕ) :
    (∑ p ∈ triangularRows d, (p.1:ℝ)) = (Nat.choose (d+2) 3:ℝ) ∧
      (∑ p ∈ triangularRows d, (p.2:ℝ)) = (Nat.choose (d+2) 3:ℝ) := by
  let e := (Equiv.prodComm ℕ ℕ).toEmbedding
  have he : (triangularRows d).map e = triangularRows d := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      simpa [mem_triangularRows,e,Nat.add_comm] using hq
    · intro hp
      exact Finset.mem_map.mpr ⟨p.swap,by simpa [mem_triangularRows,Nat.add_comm] using hp,rfl⟩
  refine ⟨?_,triangle_snd_sum d⟩
  calc
    _ = ∑ p ∈ (triangularRows d).map e, (p.2:ℝ) := by rw [Finset.sum_map]; rfl
    _ = _ := by rw [he,triangle_snd_sum]

theorem graph_low_horizontal_subset_lower_triangle {D : ℕ} (hD : 3≤D)
    {ij : ℕ × ℕ} (hij : ij∈ordinaryGraphRows D) (hHorizontal : ij.1≤1) :
    ij∈triangularRows (D-2) := by
  simp only [ordinaryGraphRows,Finset.mem_insert,mem_ordinaryRows] at hij
  rw [mem_triangularRows]
  rcases hij with rfl | rfl | ⟨hi,hj⟩
  · simp
  · simp
  · omega

private def curvatureShift : ℕ × ℕ → ℕ × ℕ := fun ij => (ij.1+2,ij.2)

private theorem curvatureShift_injective : Function.Injective curvatureShift := by
  intro a b h
  have h' := congrArg Prod.fst h
  have h'' := congrArg Prod.snd h
  refine Prod.ext ?_ h''
  dsimp [curvatureShift] at h'
  omega

private theorem curvature_rows_exact {D : ℕ} (hD : 6≤D) :
    curvatureGraphRows D = insert (D-2,0)
      ((Finset.range (D-4) ×ˢ Finset.range (D-2)).image curvatureShift) := by
  ext p
  simp only [curvatureGraphRows,ordinaryGraphRows,Finset.mem_filter,Finset.mem_insert,mem_ordinaryRows,
    Finset.mem_image,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨rfl | rfl | h,hp⟩
    · exact Or.inl rfl
    · exact False.elim (by simp at hp)
    · exact Or.inr ⟨(p.1-2,p.2),by dsimp; omega,by unfold curvatureShift; apply Prod.ext <;> omega⟩
  · rintro (rfl | ⟨q,hq,rfl⟩)
    · exact ⟨Or.inl rfl,by simp; omega⟩
    · unfold curvatureShift
      exact ⟨Or.inr (Or.inr (by dsimp; omega)),by dsimp; omega⟩

theorem graph_curvature_row_index_sums {D : ℕ} (hD : 6≤D) :
    (∑ p ∈ curvatureGraphRows D, ((p.1:ℝ)-2)) = graphCurvatureHorizontalSum D ∧
      (∑ p ∈ curvatureGraphRows D, (p.2:ℝ)) = graphCurvatureVerticalSum D := by
  have hNot : (D-2,0) ∉ ((Finset.range (D-4) ×ˢ Finset.range (D-2)).image curvatureShift) := by
    simp only [Finset.mem_image,Finset.mem_product,Finset.mem_range,not_exists,not_and]
    intro q hq he
    have he' := congrArg Prod.fst he
    dsimp [curvatureShift] at he'
    omega
  rw [curvature_rows_exact hD,Finset.sum_insert hNot,Finset.sum_insert hNot]
  have hF : (∑ p ∈ ((Finset.range (D-4) ×ˢ Finset.range (D-2)).image curvatureShift), ((p.1:ℝ)-2)) =
      ∑ p ∈ Finset.range (D-4) ×ˢ Finset.range (D-2), (p.1:ℝ) := by
    rw [Finset.sum_image (fun p _ q _ h => curvatureShift_injective h)]
    apply Finset.sum_congr rfl
    intro p _
    simp [curvatureShift]
  have hS : (∑ p ∈ ((Finset.range (D-4) ×ˢ Finset.range (D-2)).image curvatureShift), (p.2:ℝ)) =
      ∑ p ∈ Finset.range (D-4) ×ˢ Finset.range (D-2), (p.2:ℝ) := by
    rw [Finset.sum_image (fun p _ q _ h => curvatureShift_injective h)]
    rfl
  rw [hF,hS,sum_rectangular_fst,sum_rectangular_snd]
  unfold graphCurvatureHorizontalSum graphCurvatureVerticalSum
  constructor <;> dsimp <;> rw [Nat.cast_sub (by omega : 2≤D), Nat.cast_sub (by omega : 4≤D)] <;> ring

end PaperI.WideRibbon
