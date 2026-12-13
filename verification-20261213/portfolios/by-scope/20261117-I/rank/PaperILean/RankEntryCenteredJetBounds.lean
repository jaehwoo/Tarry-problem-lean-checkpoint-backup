import PaperILean.RankEntryNormalizeGraph

/-! The real derivatives remain quantitatively bounded after subtracting the
actual linear tangent graph. No derivative of a different branch is used. -/

namespace PaperI.RankEntryCenteredJetBounds

open Set Metric RankEntryNormalizeGraph

theorem toPair_norm_eq (p : Fin 2 → ℝ) : ‖toPair p‖ = ‖p‖ := by
  rw [toPair_apply, Prod.norm_def]
  apply le_antisymm
  · exact max_le (norm_le_pi_norm p 0) (norm_le_pi_norm p 1)
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _

private theorem toPair_opNorm_le : ‖toPair‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [toPair_norm_eq,one_mul]

private theorem linear_jet_bound (L : (Fin 2 → ℝ) →L[ℝ] ℝ) (n : ℕ)
    (p : Fin 2 → ℝ) (hp : ‖p‖ ≤ 1) : ‖iteratedFDeriv ℝ n L p‖ ≤ ‖L‖ := by
  have hL : fderiv ℝ (fun q => L q) = fun _ => L := by
    funext q
    exact L.hasFDerivAt.fderiv
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm p).trans (by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg L))
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv,hL]
    cases n with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_const_of_ne (by omega : j+1≠0)]

theorem centered_graph_jet_bound {u a b s : ℝ} {c : (ℝ × ℝ) → ℝ}
    (hs : s ≤ 1) (hc : ContDiffOn ℝ ⊤ c (ball 0 s))
    (p : Fin 2 → ℝ) (hp : toPair p ∈ ball (0 : ℝ × ℝ) s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (centered u a b c) p‖ ≤
      ‖iteratedFDeriv ℝ n c (toPair p)‖ + |a| + |b| := by
  let U := toPair ⁻¹' ball (0 : ℝ × ℝ) s
  have hU : IsOpen U := isOpen_ball.preimage toPair.continuous
  have hP : p ∈ U := hp
  let L₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  let L := a • L₀+b • L₁
  have hL₀ : ‖L₀‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa [L₀] using norm_le_pi_norm x 0
  have hL₁ : ‖L₁‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa [L₁] using norm_le_pi_norm x 1
  have hL : ‖L‖ ≤ |a|+|b| := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (norm_smul_le a L₀).trans (by simpa using mul_le_mul_of_nonneg_left hL₀ (norm_nonneg a))
    · exact (norm_smul_le b L₁).trans (by simpa using mul_le_mul_of_nonneg_left hL₁ (norm_nonneg b))
  have hEq : centered u a b c = (fun p => (c ∘ toPair) p + -(L p)) := by
    funext q
    simp only [centered,uncentered,Function.comp_apply,show L q = a*q 0+b*q 1 by
      simp [L,L₀,L₁,smul_eq_mul]]
    ring
  have hcs : ContDiffAt ℝ n (c ∘ toPair) p := ((hc.comp_continuousLinearMap toPair).contDiffAt
    (hU.mem_nhds hP)).of_le (by simp)
  have hcomp := toPair.iteratedFDerivWithin_comp_right hc isOpen_ball.uniqueDiffOn hU.uniqueDiffOn hp
    (show (n : WithTop ℕ∞) ≤ ⊤ from le_top)
  rw [iteratedFDerivWithin_of_isOpen n hU hP, iteratedFDerivWithin_of_isOpen n isOpen_ball hp] at hcomp
  have hnorm : ‖iteratedFDeriv ℝ n (c ∘ toPair) p‖ ≤ ‖iteratedFDeriv ℝ n c (toPair p)‖ := by
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) toPair_opNorm_le)
  have hp1 : ‖p‖ ≤ 1 := by
    rw [← toPair_norm_eq]
    exact (le_of_lt (by simpa [mem_ball,dist_zero_right] using hp : ‖toPair p‖ < s)).trans hs
  have hh : iteratedFDeriv ℝ n (centered u a b c) p =
      iteratedFDeriv ℝ n (c ∘ toPair) p - iteratedFDeriv ℝ n L p := by
    ext m
    rw [hEq]
    change iteratedFDeriv ℝ n ((c ∘ toPair)+(fun z => -(L z))) p m = _
    rw [iteratedFDeriv_add_apply hcs L.contDiff.contDiffAt.neg]
    change (iteratedFDeriv ℝ n (c ∘ toPair) p + iteratedFDeriv ℝ n (- (⇑L)) p) m = _
    rw [iteratedFDeriv_neg_apply]
    rfl
  rw [hh]
  have hsum := add_le_add hnorm ((linear_jet_bound L n p hp1).trans hL)
  exact (norm_sub_le _ _).trans (hsum.trans_eq (by ring))

end PaperI.RankEntryCenteredJetBounds
