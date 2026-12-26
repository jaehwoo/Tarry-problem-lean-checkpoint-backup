import PaperILean.PlanarShrinkingLemma

/-! S145 and S469. Reuse the affine product estimate and carrier sum
with an explicit common seminorm parameter. All constants precede the
amplitude, including when all of its derivatives vanish. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators Matrix Matrix.L2OpNorm Classical
namespace PaperI.PlanarShrinking

theorem normalized_with_bound (a : Space → ℂ) (ha : SmoothCompact a) (m : ℕ)
    (A0 : ℝ) (hA0 : 0 ≤ A0) (hbase : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ A0) :
    ∀ (c : Space) (B : Matrix (Fin 2) (Fin 2) ℝ) (ρ P : ℝ)
      (ψ : Space → ℝ), 0 < ρ → ρ ≤ 1 → ‖B‖ ≤ 1 → 0 ≤ P →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      (∀ x : Space, ∀ n ≤ m,
        ‖iteratedFDeriv ℝ n (fun y => ψ (c+ρ • (B *ᵥ y))) x‖ ≤ P) →
      ∀ x : Space, ∀ n ≤ m,
        ‖iteratedFDeriv ℝ n (normalizedAmplitude a ψ c B ρ) x‖ ≤ (2 : ℝ)^m*(A0*(2 : ℝ)^m)*P := by
  intro c B ρ P ψ hρ hρ1 hB hP hψ hψD x n hn
  let L := ρ • planarFrameLinearMap B
  have hL : ‖L‖ ≤ 2 := by
    change ‖ρ • planarFrameLinearMap B‖ ≤ 2
    have hf : ‖planarFrameLinearMap B‖ ≤ 2 := (frameMap_norm_le B).trans (by linarith)
    calc
      _ = |ρ| *‖planarFrameLinearMap B‖ := by
        simpa only [Real.norm_eq_abs] using (_root_.norm_smul ρ (planarFrameLinearMap B))
      _ ≤ |ρ| *2 := mul_le_mul_of_nonneg_left hf (abs_nonneg _)
      _ ≤ 2 := by rw [abs_of_pos hρ]; linarith
  let f : Space → ℂ := fun y => a (c+L y)
  let g : Space → ℝ := fun y => ψ (c+L y)
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    ha.1.comp (contDiff_const.add L.contDiff)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    hψ.comp (contDiff_const.add L.contDiff)
  have hfD : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A0*(2 : ℝ)^m := by
    intro j hj
    apply (affine_derivative_le a ha c L j x).trans
    apply (mul_le_mul (hbase j hj _) (pow_le_pow_left₀ (norm_nonneg _) hL j)
      (by positivity) hA0).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) hA0
  have hgD : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => (g y : ℂ)) x‖ ≤ P := by
    intro j hj
    have he := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (x := x) (i := j) hg.contDiffAt
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ g) x‖ ≤ P
    rw [he]
    exact hψD x j hj
  have htop : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  have hsum : (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)) = (2 : ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  change ‖iteratedFDeriv ℝ n (fun y => f y*(g y : ℂ)) x‖ ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*
        ‖iteratedFDeriv ℝ j f x‖*‖iteratedFDeriv ℝ (n-j) (fun y => (g y : ℂ)) x‖ :=
      norm_iteratedFDeriv_mul_le hf (Complex.ofRealCLM.contDiff.comp hg) x htop
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(A0*(2 : ℝ)^m)*P := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hfD j (hjn.trans hn)) (by positivity))
        (hgD (n-j) ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^n*(A0*(2 : ℝ)^m)*P := by rw [← Finset.sum_mul,← Finset.sum_mul,hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) (by positivity)) hP

theorem parent_with_bound (N : ℕ) (C0 : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : Space → ℂ), SmoothCompact a → ∀ U : ℝ, 0 ≤ U →
      (∀ j ≤ N+2, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ U) → ∀ (xi : Fin 9 → ℝ) (ψ : Space → ℝ) (c : Space)
      (B : Matrix (Fin 2) (Fin 2) ℝ) (ρ P : ℝ),
      0 < B.det → ‖B‖ ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 ≤ P →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      tsupport ψ ⊆ AllDim.affinePoint c (ρ • B) '' {x | coordinateL2Norm x ≤ 1} →
      (∀ x : Space, ∀ n ≤ N+2,
        ‖iteratedFDeriv ℝ n (fun y => ψ (c+ρ • (B *ᵥ y))) x‖ ≤ P) →
      planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary xi) c B 2)+
        planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary xi) c B 3) ≤ C0 →
      ‖planarRawParentIntegral a ψ xi‖ ≤
        A*U*P*(ρ^2*B.det)/(1+ρ*coordinateL2Norm (jetLinear (lowerRawToOrdinary xi) c B))^N := by
  obtain ⟨A0,hA0,hfourier⟩ := planar_cubic_shrinking_estimate N C0
  refine ⟨A0*(2:ℝ)^(N+2)*2^(N+2),by positivity,?_⟩
  intro a ha U hU hd
  let A1 := (2 : ℝ)^(N+2)*(U*(2 : ℝ)^(N+2))
  have hA1 : 0 ≤ A1 := by unfold A1; positivity
  have hamp := normalized_with_bound a ha (N+2) U hU hd
  intro xi ψ c B ρ P hdet hB hρ hρ1 hP hψ hcarrier hψD hQC
  let F := lowerRawToOrdinary xi
  have hQ : coordinateL2Norm (jetQuadratic F c B)+coordinateL2Norm (jetCubic F c B) ≤ C0 := hQC
  obtain ⟨hb,hs⟩ := normalized_amplitude_support a ha ψ hψ c B hdet ρ hρ hcarrier
  have hp := hfourier (ρ • jetLinear F c B) (ρ^2 • jetQuadratic F c B)
    (ρ^3 • jetCubic F c B) (normalizedAmplitude a ψ c B ρ) (A1*P)
    (scaled_higher_jet_bound _ _ C0 ρ hQ hρ hρ1) hb hs (mul_nonneg hA1 hP)
    (fun x hx n hn => hamp c B ρ P ψ hρ hρ1 hB hP hψ hψD x n hn)
  rw [coordinateL2Norm_smul,abs_of_pos hρ] at hp
  have hi : planarRawParentIntegral a ψ xi = planarParentIntegral a ψ F := by
    unfold planarRawParentIntegral planarParentIntegral
    exact planarRawAmplitudeIntegral_eq_ordinary _ xi
  rw [hi,parent_norm_rescale F a ψ c B hdet ρ hρ]
  apply (mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg hρ.le 2) hdet.le)).trans
  exact le_of_eq (by unfold A1; ring)

theorem tail_with_bound (N : ℕ) (C0 : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : Space → ℂ), SmoothCompact a → ∀ U : ℝ, 0 ≤ U →
      (∀ j ≤ N+2, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ U) → ∀ {ι : Type*} (s : Finset ι) (xi : Fin 9 → ℝ)
      (ψ : ι → Space → ℝ) (c : ι → Space)
      (B : ι → Matrix (Fin 2) (Fin 2) ℝ) (ρ P M K Ctail : ℝ),
      0 < ρ → ρ ≤ 1 → 0 ≤ P → 0 < K → 1 ≤ Ctail →
      (∀ j ∈ s, 0 < (B j).det ∧ ‖B j‖ ≤ 1) →
      (∀ j ∈ s, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j)) →
      (∀ j ∈ s, tsupport (ψ j) ⊆
        AllDim.affinePoint (c j) (ρ • B j) '' {x | coordinateL2Norm x ≤ 1}) →
      (∀ j ∈ s, ∀ x : Space, ∀ n ≤ N+2,
        ‖iteratedFDeriv ℝ n (fun y => ψ j (c j+ρ • (B j *ᵥ y))) x‖ ≤ P) →
      (∀ j ∈ s, ψ j ≠ 0 →
        planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary xi) (c j) (B j) 2)+
        planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary xi) (c j) (B j) 3) ≤ C0) →
      (∑ j ∈ s.filter (fun j => ψ j ≠ 0), ρ^2*(B j).det) ≤ M →
      ∑ j ∈ s.filter (fun j => Ctail*K <
        coordinateL2Norm (jetLinear (lowerRawToOrdinary xi) (c j) (B j))),
        ‖planarRawParentIntegral a (ψ j) xi‖ ≤ A*U*P*M/(ρ*K)^N := by
  classical
  obtain ⟨A,hA,hparent⟩ := parent_with_bound N C0
  refine ⟨A,hA,?_⟩
  intro a ha U hU hd ι s xi ψ c B ρ P M K Ctail hρ hρ1 hP hK hC hB hψ hcarrier hψD hQC hmass
  let active := s.filter (fun j => ψ j ≠ 0)
  let ell := fun j => coordinateL2Norm (jetLinear (lowerRawToOrdinary xi) (c j) (B j))
  let I := fun j => planarRawParentIntegral a (ψ j) xi
  have hzero (j : ι) (hj : ψ j = 0) : I j = 0 := by
    simp [I,planarRawParentIntegral,planarRawAmplitudeIntegral,hj]
  have hsumeq : (∑ j ∈ s.filter (fun j => Ctail*K < ell j), ‖I j‖) =
      ∑ j ∈ active.filter (fun j => Ctail*K < ell j), ‖I j‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    intro j hj hn
    have hjs := (Finset.mem_filter.mp hj).1
    have htail := (Finset.mem_filter.mp hj).2
    have hψ0 : ψ j = 0 := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjs,hne⟩,htail⟩)
    rw [hzero j hψ0,norm_zero]
  rw [hsumeq]
  apply finite_absolute_carrier_tail active I ell (fun j => ρ^2*(B j).det) ρ K Ctail
    (A*U*P) M N hρ hK hC (by positivity)
    (fun j hj => coordinateL2Norm_nonneg _)
    (fun j hj => mul_nonneg (pow_nonneg hρ.le 2) (hB j (Finset.mem_filter.mp hj).1).1.le)
    _ hmass
  intro j hj
  obtain ⟨hjs,hne⟩ := Finset.mem_filter.mp hj
  exact hparent a ha U hU hd xi (ψ j) (c j) (B j) ρ P (hB j hjs).1 (hB j hjs).2 hρ hρ1 hP
    (hψ j hjs) (hcarrier j hjs) (hψD j hjs) (hQC j hjs hne)

#print axioms normalized_with_bound
#print axioms parent_with_bound
#print axioms tail_with_bound
end PaperI.PlanarShrinking
