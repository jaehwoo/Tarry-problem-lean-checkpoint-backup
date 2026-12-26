import CubicSumWindow

/-! II688 for actual frames in the coefficient-independent catalogue. -/
noncomputable section
open PaperI PaperII.Adaptive Matrix
namespace PaperII.CubicSum

theorem orthogonal_entry (O : rotationGroup3) (i j : Fin 3) :
    |star (rotationMatrix O) i j| ≤ 1 := by
  have h : star (rotationMatrix O) * rotationMatrix O = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp O.val.property
  have hs : ∑ k, (rotationMatrix O k i)^2 = 1 := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) h
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial,
      Matrix.one_apply_eq, sq] using he
  have hx : (rotationMatrix O j i)^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => (rotationMatrix O k i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hs
  rw [Matrix.star_apply, star_trivial]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem rotated_inverse (e : Fin 3 → ℝ) (he : ∀ i, 0 < e i)
    (O : rotationGroup3) :
    (rotationMatrix O * diagonal e)⁻¹ =
      diagonal (fun i => (e i)⁻¹) * star (rotationMatrix O) := by
  have h : star (rotationMatrix O) * rotationMatrix O = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp O.val.property
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star (rotationMatrix O)), h, one_mul,
    Matrix.diagonal_mul_diagonal]
  have hx : (fun i => (e i)⁻¹ * e i) = (fun _ : Fin 3 => (1:ℝ)) :=
    funext fun i => inv_mul_cancel₀ (he i).ne'
  rw [hx, Matrix.diagonal_one]

variable {θ l u : ℝ} {X : Set PhysicalSpace}

/-- No aspect-ratio loss. The first coarse side controls every inverse entry. -/
theorem grid_inverse (g : Grid θ l u X) (hθ : θ ≤ 1) (φ : PhysicalSpace → ℝ)
    (i : g.Key) (j k : Fin 3) :
    |(g.label φ i).B.val⁻¹ j k| ≤ 4 * (i.2.1.val 0)⁻¹ := by
  let d := i.2.1.val
  let e := i.2.2.1.val
  let O := i.2.2.2.1
  obtain ⟨h01,h12,hside⟩ := coarseDyadicShapes_admissible g.L g.hL d i.2.1.property
  have he := fineShapeMesh_pos g.L 1 θ d e g.hL i.2.2.1.property
  have hcmp := fineShapeMesh_coordinate_comparable g.L 1 θ d e g.hθ hθ
    (fun j => (hside j).1) i.2.2.1.property j
  have hmin : d 0 ≤ d j := by
    fin_cases j
    · exact le_rfl
    · exact h01
    · exact h01.trans h12
  have hmin' : d 0 / 4 ≤ e j :=
    (div_le_div_of_nonneg_right hmin (by norm_num : (0:ℝ) ≤ 4)).trans hcmp.1.le
  have hde := (inv_le_inv₀ (he j) (div_pos (hside 0).1 (by norm_num : (0:ℝ) < 4))).mpr hmin'
  rw [inv_div, div_eq_mul_inv] at hde
  change |(coarseIndexFrame g.L θ g.hL i.2).val⁻¹ j k| ≤ 4*(d 0)⁻¹
  rw [coarseIndexFrame,affineIndexFrame_val,fineShapeFrame_val]
  change |(rotationMatrix O * diagonal e)⁻¹ j k| ≤ 4*(d 0)⁻¹
  rw [rotated_inverse e he, diagonal_mul, abs_mul, abs_of_pos (inv_pos.mpr (he j))]
  exact (mul_le_of_le_one_right (inv_pos.mpr (he j)).le (orthogonal_entry O j k)).trans hde

theorem active_of_grid (g : Grid θ l u X) (hθ : θ ≤ 1) (φ : PhysicalSpace → ℝ)
    (i : g.Key) (hi : i ∈ g.family) (M K : ℝ) (P : CoefficientSpace 3)
    (h1 : linearJetEuclideanNorm P (g.label φ i).c (g.label φ i).B.val ≤ K)
    (h2 : jetTensorHSNorm P (g.label φ i).c (g.label φ i).B.val 2 ≤ M)
    (h3 : jetTensorHSNorm P (g.label φ i).c (g.label φ i).B.val 3 ≤ M) :
    Active X M K (i.2.1.val 0) P (g.label φ i).c (g.label φ i).B :=
  ⟨(g.label_mem φ i hi).1,grid_inverse g hθ φ i,h1,h2,h3⟩

#print axioms grid_inverse
#print axioms active_of_grid
end PaperII.CubicSum
