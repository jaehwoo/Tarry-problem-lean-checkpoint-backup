import PaperILean.OriginalWideRibbonAtlasTags
import PaperILean.OriginalWideRibbonSampledWidths
import PaperILean.OrderMIncidenceDensity

/-! Degree-fixed cutoffs for the ordinary atlas. The normal pivot bounds,
the two quadratic graph bounds and the prepared list concern the same
unrounded physical endpoint. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set NullSlice OrderMSlice OrderMIncidence StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology BigOperators Matrix

structure WideEndpointData {k : ℕ} (m : ℕ) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (old : ℝ → ℝ) (P w H : ℝ) (seedPow widthPow pivotPow slopePow : ℕ) : Prop where
  cSmooth : ContDiffAt ℝ (2*k:ℕ) c 0
  cCenter : c 0=0
  cFlat : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0
  cZZ : wideGraphZZ c=0
  root : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0
  κlower : (P^pivotPow)⁻¹≤|originalNormalPhase F m 0|
  κupper : |originalNormalPhase F m 0|≤P^pivotPow
  Bnorm : coefficientEuclideanNorm F≤P^pivotPow
  slopeUpper : |wideGraphR c|+|wideGraphB c|≤P^slopePow
  slopeLower : (P^slopePow)⁻¹≤|wideGraphB c|
  prepared : PreparedWideWidths F c old w H (P^seedPow) (P^widthPow*w) (P^widthPow)

theorem WideEndpointData.κ_ne {k m : ℕ} {F : CoefficientSpace k} {c : Tangent → ℝ}
    {old : ℝ → ℝ} {P w H : ℝ} {seedPow widthPow pivotPow slopePow : ℕ}
    (h : WideEndpointData m F c old P w H seedPow widthPow pivotPow slopePow) (hP : 0<P) :
    originalNormalPhase F m 0≠0 :=
  abs_pos.mp ((inv_pos.mpr (pow_pos hP _)).trans_le h.κlower)

theorem WideEndpointData.mixed_ne {k m : ℕ} (hm : 2≤m) {F : CoefficientSpace k} {c : Tangent → ℝ}
    {old : ℝ → ℝ} {P w H : ℝ} {seedPow widthPow pivotPow slopePow : ℕ}
    (h : WideEndpointData m F c old P w H seedPow widthPow pivotPow slopePow) (hP : 0<P) :
    rawCurvatureAt .null m F≠0 := by
  have hκ := h.κ_ne hP
  have hB : wideGraphB c ≠ 0 := abs_pos.mp ((inv_pos.mpr (pow_pos hP _)).trans_le h.slopeLower)
  have he : curvatureAt .null m F = wideGraphB c := by
    rw [curvatureAt_eq_graph .null hm F c h.cSmooth.continuousAt h.cCenter h.cFlat.fderiv h.root hκ]
    rfl
  intro hraw
  simp only [curvatureAt,hraw,neg_zero,zero_div] at he
  exact hB he.symm

private abbrev JetIndex (D : ℕ) := {i : Fin (2*D+1) × Fin (2*D+1) // i.1.val+i.2.val≤2*D}

theorem uniform_graph_width_cutoff {k m D : ℕ} (p : ℕ)
    (hC : ∀ i j, i+j≤2*D → ∃ C : ℝ, 1≤C ∧ ∀ M : ℝ, 1≤M → ∀ F : CoefficientSpace k,
      coefficientEuclideanNorm F≤M → originalNormalPhase F m 0≠0 →
      |(originalNormalPhase F m 0)⁻¹|≤M → ∀ c : Tangent → ℝ,
      c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0) →
      |spatialTaylorCoeff i j c|≤C*M^(2*(i+j))) :
    ∃ a : ℕ, ∀ (P : ℝ), 2≤P → ∀ (F : CoefficientSpace k) (c : Tangent → ℝ),
      coefficientEuclideanNorm F≤P^p → (P^p)⁻¹≤|originalNormalPhase F m 0| →
      c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0) →
      ∀ i j, i+j≤2*D → |spatialTaylorCoeff i j c|≤P^a := by
  classical
  have hData (q : JetIndex D) := hC q.val.1.val q.val.2.val q.property
  choose C hOne hWidth using hData
  let C₀ := ∑ q, C q
  obtain ⟨b,hb⟩ := uniform_constant_le_power C₀
  refine ⟨b+p*(4*D),?_⟩
  intro P hP F c hF hκlow hc0 hc1 hroot i j hij
  let q : JetIndex D := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),hij⟩
  have hP1 : 1≤P := by linarith
  have hP0 : 0<P := by linarith
  have hp : 0<P^p := pow_pos hP0 _
  have hk : 0 < |originalNormalPhase F m 0| := (inv_pos.mpr hp).trans_le hκlow
  have hi : |(originalNormalPhase F m 0)⁻¹|≤P^p := by
    rw [abs_inv]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hp) hκlow
  have hCp : C q≤P^b :=
    (Finset.single_le_sum (fun a _ => zero_le_one.trans (hOne a)) (Finset.mem_univ q)).trans (hb P hP)
  calc
    _ ≤ C q*(P^p)^(2*(i+j)) :=
      hWidth q (P^p) (one_le_pow₀ hP1) F hF (abs_pos.mp hk) hi c hc0 hc1 hroot
    _ ≤ P^b*P^(p*(4*D)) := by
      rw [← pow_mul]
      exact mul_le_mul hCp (pow_le_pow_right₀ hP1 (Nat.mul_le_mul_left p (by omega)))
        (by positivity) (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem wide_raw_cutoff {P H pivot Q J N : ℝ} {p q s n μ : ℕ}
    (hP : 1≤P) (hH : 1≤H) (hJ : 0≤J)
    (hpivot : |pivot|≤P^p)
    (hQ : P^(-(q:ℝ))*H^(-(μ:ℝ))≤Q)
    (hNorm : (P^s)⁻¹≤N)
    (he : |pivot|^n*J=N*Q) :
    P^(-((q+s+p*n:ℕ):ℝ))*H^(-(μ:ℝ))≤J := by
  have hP0 : 0<P := by linarith
  have hH0 : 0<H := by linarith
  have hQ0 : 0≤Q := (by positivity : 0≤P^(-(q:ℝ))*H^(-(μ:ℝ))).trans hQ
  have hh : (P^s)⁻¹*(P^(-(q:ℝ))*H^(-(μ:ℝ)))≤(P^p)^n*J := calc
    _ ≤ N*Q := mul_le_mul hNorm hQ (by positivity) ((by positivity : 0≤(P^s)⁻¹).trans hNorm)
    _ = _ := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hpivot n) hJ
  have hDiv : P^(-((q+s+p*n:ℕ):ℝ))*H^(-(μ:ℝ))*(P^p)^n ≤
      (P^s)⁻¹*(P^(-(q:ℝ))*H^(-(μ:ℝ))) := by
    rw [Real.rpow_neg hP0.le,Real.rpow_natCast,Real.rpow_neg hP0.le,Real.rpow_natCast,
      pow_add P (q+s) (p*n),pow_add P q s,pow_mul]
    apply le_of_eq
    field_simp [hP0.ne']
    ring
  exact (le_of_mul_le_mul_right (hDiv.trans (hh.trans_eq (mul_comm _ _))) (pow_pos (pow_pos hP0 _) _))

theorem wide_box_cutoff {k D : ℕ} (eWidth eGraph : ℕ) :
    ∃ eBox : ℕ, ∀ P : ℝ, 2≤P →
      let K := max (P^eGraph) ((2:ℝ)^(2*k)*P^eWidth +
        CollarNet.partitionBound (2*k)*((2:ℝ)^(2*k)*P^eWidth)*(4:ℝ)^(2*k))
      0≤K ∧ (2*K)^D≤P^eBox := by
  let A := (2:ℝ)^(2*k)
  let B := CollarNet.partitionBound (2*k)*(4:ℝ)^(2*k)
  obtain ⟨b,hb⟩ := uniform_constant_le_power (2+2*A*(1+B))
  let e := max eWidth eGraph
  refine ⟨(b+e)*D,?_⟩
  intro P hP
  dsimp only
  let K := max (P^eGraph) (A*P^eWidth+CollarNet.partitionBound (2*k)*(A*P^eWidth)*(4:ℝ)^(2*k))
  have hP1 : 1≤P := by linarith
  have hApart : 0≤CollarNet.partitionBound (2*k) := zero_le_one.trans (CollarNet.one_le_partitionBound _)
  have hB : 0≤B := by positivity
  have hA : 0≤A := by positivity
  have hK : 0≤K := (show 0≤P^eGraph by positivity).trans (le_max_left _ _)
  refine ⟨hK,?_⟩
  change (2*K)^D ≤ P^((b+e)*D)
  rw [pow_mul P (b+e) D]
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) hK)
  calc
    _ ≤ (2+2*A*(1+B))*P^e := by
      calc
        _ ≤ 2*(P^eGraph+(A*P^eWidth+CollarNet.partitionBound (2*k)*(A*P^eWidth)*(4:ℝ)^(2*k))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
        _ = 2*P^eGraph+(2*A*(1+B))*P^eWidth := by dsimp [B]; ring
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (le_max_right _ _)) (by norm_num))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (le_max_left _ _)) (by positivity))
    _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right (hb P hP) (by positivity)

end PaperI.WideRibbon
