import MeshCapArea
import OrbitCapJacobian

/-! S643 and S506–525. The two linear coordinates are counted at most once
each. The continuous estimate only uses preimages over the specified lift. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MeasureTheory Finset
open scoped ENNReal
variable {d : ℕ}

abbrev Rows (d : ℕ) := Fin d ↪ Fin 14

def linearRows (rows : Rows d) : Finset (Fin d) :=
  univ.filter fun i => (binaryOutputEquiv.symm (rows i)).isLeft = true

theorem linearRows_le_two (rows : Rows d) : (linearRows rows).card ≤ 2 := by
  let e := rows.trans binaryOutputEquiv.symm.toEmbedding
  let inc : Fin 2 → BinaryOutputIndex := Sum.inl
  have h : (linearRows rows).map e ⊆ (univ : Finset (Fin 2)).image inc := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    have hl := (mem_filter.mp hi).2
    change (binaryOutputEquiv.symm (rows i)).isLeft = true at hl
    change binaryOutputEquiv.symm (rows i) ∈ _
    cases he : binaryOutputEquiv.symm (rows i) with
    | inl k => exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
    | inr k => simp [he] at hl
  rw [← card_map (f := e)]
  exact (card_le_card h).trans (card_image_le.trans (by simp))

def rowScale (H : ℝ) (j : Fin 14) : ℝ :=
  if (binaryOutputEquiv.symm j).isLeft then H else 1

theorem prod_rowScale (rows : Rows d) {H : ℝ} (hH : 1 ≤ H) :
    (∏ i : Fin d, rowScale H (rows i)) ≤ H^2 := by
  have h : (∏ i : Fin d, rowScale H (rows i)) = H^(linearRows rows).card := by
    rw [← prod_const, linearRows, prod_filter]
    rfl
  exact h.trans_le (pow_le_pow_right₀ hH (linearRows_le_two rows))

def rowBox (B H : ℝ) (rows : Rows d) : Set (Fin d → ℝ) :=
  Set.Icc (fun i => -(B * rowScale H (rows i))) (fun i => B * rowScale H (rows i))

theorem rowBox_volume {B H : ℝ} (hB : 0 ≤ B) (hH : 1 ≤ H) (rows : Rows d) :
    volume (rowBox B H rows) ≤ ENNReal.ofReal ((2*B)^d * H^2) := by
  have hp (i : Fin d) : 0 ≤ rowScale H (rows i) := by
    unfold rowScale
    split <;> linarith
  have he (i : Fin d) : B * rowScale H (rows i) - -(B * rowScale H (rows i)) =
      (2*B) * rowScale H (rows i) := by ring
  rw [rowBox, Real.volume_Icc_pi]
  simp_rw [he]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (by positivity : 0 ≤ 2*B) (hp i)),
    Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (prod_rowScale rows hH)
    (by positivity))

theorem coord {B K : ℝ} {J : Raw} (hj : Window B K J) (r : Fin 14) :
    |binaryFlatten J r| ≤ B * rowScale K r := by
  have hq : 0 ≤ binaryMatrixHSNorm J.2.1 := Real.sqrt_nonneg _
  have hc : 0 ≤ binaryCubicHSNorm J.2.2 := Real.sqrt_nonneg _
  rcases h : binaryOutputEquiv.symm r with i|ij|ijk <;>
    simp [binaryFlatten,rowScale,h]
  · exact (abs_le_sqrt_sum_sq J.1 i).trans hj.1
  · exact (abs_le_sqrt_sum_sq (fun p : Fin 2 × Fin 2 => J.2.1 p.1 p.2) ij).trans
      ((le_add_of_nonneg_right hc).trans hj.2)
  · exact (abs_le_sqrt_sum_sq (fun p : Fin 2 × Fin 2 × Fin 2 =>
      J.2.2 p.1 p.2.1 p.2.2) ijk).trans ((le_add_of_nonneg_left hq).trans hj.2)

def project (rows : Rows d) : Raw →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun J i => binaryFlatten J (rows i)
    map_add' := by
      intro u v
      funext r
      rcases h : binaryOutputEquiv.symm (rows r) with i|ij|ijk <;> simp [binaryFlatten,h]
    map_smul' := by
      intro c u
      funext r
      rcases h : binaryOutputEquiv.symm (rows r) with i|ij|ijk <;> simp [binaryFlatten,h] }

def price (d N : ℕ) (B K κ : ℝ) : ℝ :=
  (Nat.card (Rows d) : ℝ) * ((N : ℝ) * ((2*B)^d * K^2) / κ)

theorem window_bound {N : ℕ} (J : (Fin d → ℝ) → Raw) (hJ : ContDiff ℝ 1 J)
    {U : Set (Fin d → ℝ)} (hu : MeasurableSet U)
    (hb : ∀ r : Rows d, FiberBound ((project r) ∘ J) U N)
    {B K κ : ℝ} (hB : 0 < B) (hK : 1 ≤ K) (hk : 0 < κ)
    {t : Set (Fin d → ℝ)} (ht : t ⊆ U) (hW : ∀ x ∈ t, Window B K (J x))
    (h : ∀ x ∈ t, ∃ r : Rows d, κ ≤ |detAt ((project r) ∘ J) x|) :
    volume t ≤ ENNReal.ofReal (price d N B K κ) := by
  classical
  let R := Rows d
  letI : Fintype R := Fintype.ofFinite R
  let f := fun r : R => (project r) ∘ J
  let V := (2*B)^d * K^2
  let s := fun r : R => (U ∩ {x | κ ≤ |detAt (f r) x|}) ∩ f r ⁻¹' rowBox B K r
  have hf (r : R) : ContDiff ℝ 1 (f r) := (project r).contDiff.comp hJ
  have cov : t ⊆ ⋃ r, s r := by
    intro a ha
    obtain ⟨r,hr⟩ := h a ha
    exact Set.mem_iUnion.mpr ⟨r,⟨ht ha,hr⟩,fun i => (abs_le.mp (coord (hW a ha) (r i))).1,
      fun i => (abs_le.mp (coord (hW a ha) (r i))).2⟩
  have meas (r : R) : MeasurableSet (s r) := by
    have hd : Continuous (detAt (f r)) :=
      ContinuousLinearMap.continuous_det.comp ((hf r).continuous_fderiv le_rfl)
    exact (hu.inter (isClosed_le continuous_const hd.abs).measurableSet).inter
      ((hf r).continuous.measurable measurableSet_Icc)
  have single (r : R) : volume (s r) ≤ ENNReal.ofReal ((N : ℝ) * V / κ) := by
    rw [ENNReal.ofReal_div_of_pos hk,ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hk).ne') (Or.inl ENNReal.ofReal_ne_top),mul_comm,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact (volume_bound (hf r) (meas r) hk (fun _ hx => hx.1.2)
      (hb r) (fun _ hx => hx.1.1) (W := rowBox B K r) (fun _ hx => hx.2)).trans
      (mul_le_mul_of_nonneg_left (rowBox_volume hB.le hK r) (zero_le _))
  calc
    volume t ≤ ∑' r, volume (s r) := (measure_mono cov).trans (measure_iUnion_le _)
    _ ≤ ∑' _r : R, ENNReal.ofReal ((N : ℝ) * V / κ) := ENNReal.tsum_le_tsum single
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, price,
        Nat.card_eq_fintype_card, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
end PaperI.PlanarPacket.Projected
#print axioms PaperI.PlanarPacket.Projected.rowBox_volume
#print axioms PaperI.PlanarPacket.Projected.window_bound
