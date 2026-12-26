import OrbitDisplacement

/-! S612–617. Remove the long direction in the bounded-eccentricity
cap case before applying the short-direction stopping threshold. -/
noncomputable section
open Matrix
namespace PaperI.PlanarPacket

private theorem small_l2 {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 4)
    (v : ι → ℝ) {a B : ℝ} (hb : 0 ≤ B) (hv : ∀ i, |v i * a| ≤ B) :
    coordinateL2Norm v * |a| ≤ 2*B := by
  rw [mul_comm,← coordinateL2Norm_smul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : ι, B^2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      simpa [mul_comm] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = (Fintype.card ι : ℝ)*B^2 := by simp
    _ ≤ 4 * B^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg B)
    _ = _ := by ring

private theorem short_row {J J' : Raw} {B C : ℝ} (h : ‖J‖ ≤ C) (h' : ‖J'‖ ≤ C)
    {v : BinaryVec} (hb : |v 1| ≤ B)
    (e : pairMap J J' *ᵥ v =
      Sum.elim (J'.1-J.1) (fun ij : Fin 2 × Fin 2 => J'.2.1 ij.1 ij.2 - J.2.1 ij.1 ij.2))
    (r : Fin 2 ⊕ (Fin 2 × Fin 2)) :
    |pairMap J J' r 0 * v 0| ≤ (2+B)*C := by
  have hC := (norm_nonneg _).trans h
  have hd : ‖J'-J‖ ≤ C+C := (norm_sub_le _ _).trans (add_le_add h' h)
  have hr : |(pairMap J J' *ᵥ v) r| ≤ C+C := by
    rw [e,← Real.norm_eq_abs]
    rcases r with j|⟨j,k⟩
    · exact (norm_le_pi_norm (J'-J).1 j).trans ((norm_fst_le _).trans hd)
    · exact (norm_le_pi_norm ((J'-J).2.1 j) k).trans
        ((norm_le_pi_norm _ j).trans ((norm_fst_le _).trans ((norm_snd_le _).trans hd)))
  have hq (x : Raw) (hx : ‖x‖ ≤ C) (i : Fin 2) : |x.2.1 i 1| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans hx)))
  have hm : |pairMap J J' r 1| ≤ C := by
    rcases r with j|⟨j,k⟩
    · change |(J.2.1 j 1 + J'.2.1 j 1)/2| ≤ C
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_add_le (J.2.1 j 1) (J'.2.1 j 1),hq J h j,hq J' h' j]
    · change |J.2.2 1 j k| ≤ C
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
        ((norm_le_pi_norm _ _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans h))))
  have he : pairMap J J' r 0 * v 0 =
      (pairMap J J' *ᵥ v) r - pairMap J J' r 1 * v 1 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hp := mul_le_mul hm hb (abs_nonneg _) hC
  linarith

theorem short_displacement {C c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ s : ℝ) (hτ : 0 < τ) (m m' : BinaryVec) :
    let J := jet ξ τ D (state τ s m) s
    let J' := jet ξ τ D (state τ s m') s
    ‖J‖ ≤ C → ‖J'‖ ≤ C → |m' 1 - m 1| ≤ B →
    c ≤ binaryShortContractionNorm (midQ J J') J.2.2 →
    |m' 0 - m 0| ≤ 4*((2+B)*C)/c := by
  intro J J' h h' hb hs
  let v := m'-m
  have hh : |v 1| ≤ B := hb
  have hC := (norm_nonneg _).trans h
  have hU : 0 ≤ (2+B)*C := by positivity
  have hr := short_row h h' hh (same_angle_pair ξ D τ s hτ m m').2
  have hq : coordinateL2Norm (midQ J J' *ᵥ ![1,0]) * |v 0| ≤ 2*((2+B)*C) := by
    refine small_l2 (by norm_num) _ hU ?_
    intro i
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (show |midQ J J' i 0 * v 0| ≤ _ from hr (.inl i))
  have ht : binaryMatrixHSNorm (binaryContract J.2.2 ![1,0]) * |v 0| ≤ 2*((2+B)*C) := by
    unfold binaryMatrixHSNorm
    refine small_l2 (by norm_num) _ hU ?_
    intro i
    simpa [binaryContract,Fin.sum_univ_two] using
      (show |J.2.2 0 i.1 i.2 * v 0| ≤ _ from hr (.inr i))
  change |v 0| ≤ _
  rw [le_div_iff₀ hc,mul_comm]
  apply (mul_le_mul_of_nonneg_right hs (abs_nonneg (v 0))).trans
  rw [binaryShortContractionNorm,add_mul]
  linarith

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.short_displacement
