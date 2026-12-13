import PaperILean.ParentLiftWhole
import PaperILean.StrongAtlasWhole

/-! Uniform multiplicity for the lifted parent atlas. A full derivative
polynomial, its critical-value constant, and all lower scalar rows are
kept until the four physical graph entries are deleted. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Set Matrix
open scoped Topology
open ParentLift
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DerivativeAtlasGraphParameter (Coordinates GSpace gPart parentCoefficients lowerScalar lowerScalar_joint_contDiffAt)
open DerivativeAtlasTriangular DerivativeAtlasClosure
open DifferentiationCoefficientChange (coefficientChangeEquiv rowEquiv)
open BinaryExternalJetTransport (jetCoeff jetCoeff_add jetCoeff_smul)

private theorem degree_phase_decompose (D : ℕ) (F : FullCoefficients D) :
    zeroInsert (zeroIndex D) (dropConstant D F) +
      F (zeroIndex D) • (Pi.single (zeroIndex D) (1 : ℝ) : FullCoefficients D) = F := by
  classical
  ext e
  by_cases h : e = zeroIndex D
  · subst e
    simp [StrongAtlasFixedQuotientAlgebra.zeroInsert_at]
  · have hv := StrongAtlasFixedQuotientAlgebra.zeroInsert_complement (zeroIndex D)
      (dropConstant D F) ⟨e,h⟩
    change zeroInsert (zeroIndex D) (dropConstant D F) e = F e at hv
    simp [hv,Pi.single_eq_of_ne h]

/-- The deleted global constant at derivative level has no effect on the
retained rows. Its value is nevertheless present in the full parent
readout, exactly in the critical-value constant. -/
theorem actualDegreeOutput_reduced (D : ℕ) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D)
    (r : RetainedRows w D) :
    actualOutput D w ψ Γ F r.val = retainedActualOutput D w ψ Γ (dropConstant D F) r := by
  classical
  have hr := congrFun (actualOutput_add_axis D w ψ Γ
    (zeroInsert (zeroIndex D) (dropConstant D F)) (F (zeroIndex D))) r.val
  rw [degree_phase_decompose] at hr
  simpa [Pi.single_apply,r.property,retainedActualOutput] using hr

theorem actualDegreeOutput_fiber_injective (D : ℕ) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (F H : FullCoefficients D)
    (hConstFree : dropConstant D F = dropConstant D H)
    (hOutput : actualOutput D w ψ Γ F = actualOutput D w ψ Γ H) : F = H := by
  classical
  have hc (J : FullCoefficients D) := congrFun (actualOutput_add_axis D w ψ Γ
    (zeroInsert (zeroIndex D) (dropConstant D J)) (J (zeroIndex D))) (constantRow w D)
  simp only [degree_phase_decompose,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at hc
  have hF := hc F
  have hH := hc H
  rw [hOutput,hConstFree] at hF
  have h := add_left_cancel (hF.symm.trans hH)
  calc
    F = zeroInsert (zeroIndex D) (dropConstant D F) +
      F (zeroIndex D) • (Pi.single (zeroIndex D) (1 : ℝ) : FullCoefficients D) :=
      (degree_phase_decompose D F).symm
    _ = H := by rw [hConstFree,h,degree_phase_decompose]

private def coefficientLine {k r : ℕ} (Y Z : Coordinates k r) (t : ℝ) : Coordinates k r :=
  (1-t) • Y + t • Z

private theorem gPart_coefficientLine {k r : ℕ} (Y Z : Coordinates k r)
    (hG : gPart Y = gPart Z) (t : ℝ) :
    gPart (coefficientLine Y Z t) = gPart Y := by
  funext q
  have hq : Z (Sum.inl q) = Y (Sum.inl q) := (congrFun hG q).symm
  change (1-t)*Y (Sum.inl q) + t*Z (Sum.inl q) = Y (Sum.inl q)
  rw [hq]
  ring

private theorem lowerScalar_coefficientLine {k r : ℕ} (hr : 1≤r)
    (Γ : GSpace k r × Tangent → ℝ) (ψ : Tangent → Tangent) (j : ℕ)
    (Y Z : Coordinates k r) (hG : gPart Y = gPart Z) (t : ℝ) :
    lowerScalar k r hr Γ ψ j (coefficientLine Y Z t) =
      fun v => (1-t) * lowerScalar k r hr Γ ψ j Y v + t * lowerScalar k r hr Γ ψ j Z v := by
  funext v
  unfold lowerScalar
  rw [gPart_coefficientLine Y Z hG t, ← hG]
  -- The phase is linear at the identical physical point throughout the line.
  let x : PhysicalSpace := ![Γ (gPart Y,ψ v),(ψ v) 0,(ψ v) 1]
  change originalNormalPhase (parentCoefficients k r hr (coefficientLine Y Z t)) j x =
    (1-t) * originalNormalPhase (parentCoefficients k r hr Y) j x +
      t * originalNormalPhase (parentCoefficients k r hr Z) j x
  simp only [parentCoefficients,coefficientLine,map_add,map_smul,← normalEvaluationLinear_eq,
    smul_eq_mul]

theorem lowerReadout_coefficientLine {k r : ℕ} (hr : 1≤r)
    (Γ : GSpace k r × Tangent → ℝ) (ψ : Tangent → Tangent)
    (Y Z : Coordinates k r) (hG : gPart Y = gPart Z)
    (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ (k+2 : ℕ) ψ 0)
    (hΓ : ContDiffAt ℝ (k+2 : ℕ) Γ (gPart Y,0)) (t : ℝ) :
    lowerReadout k r hr Γ ψ (coefficientLine Y Z t) =
      (1-t) • lowerReadout k r hr Γ ψ Y + t • lowerReadout k r hr Γ ψ Z := by
  funext j
  let e := tangentExponent j
  let n := (BinaryExternalJetTransport.coordinateDerivativeOrder e).length
  have hn : n ≤ k+2 := by
    dsimp only [n,e]
    rw [BinaryExternalJetTransport.coordinateDerivativeOrder_length]
    exact (tangentExponent_degree_le j).trans (by omega)
  have hD (W : Coordinates k r) (hW : gPart W = gPart Y) :
      ContDiffAt ℝ n (lowerScalar k r hr Γ ψ (j.val 0) W) 0 :=
    ((lowerScalar_joint_contDiffAt k r hr Γ ψ (j.val 0) (k+2) W hψ0 hψ
      (hW.symm ▸ hΓ)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast hn)
  have hY := hD Y rfl
  have hZ := hD Z hG.symm
  have hY' : ContDiffAt ℝ n (fun v => (1-t)*lowerScalar k r hr Γ ψ (j.val 0) Y v) 0 := by
    simpa only [smul_eq_mul,Pi.smul_apply] using hY.const_smul (1-t)
  have hZ' : ContDiffAt ℝ n (fun v => t*lowerScalar k r hr Γ ψ (j.val 0) Z v) 0 := by
    simpa only [smul_eq_mul,Pi.smul_apply] using hZ.const_smul t
  unfold lowerReadout
  rw [lowerScalar_coefficientLine hr Γ ψ _ Y Z hG t]
  change jetCoeff e (fun v => (1-t)*lowerScalar k r hr Γ ψ (j.val 0) Y v +
      t * lowerScalar k r hr Γ ψ (j.val 0) Z v) = _
  rw [jetCoeff_add e _ _ hY' hZ',jetCoeff_smul e _ (1-t) hY,jetCoeff_smul e _ t hZ]
  rfl

private theorem affine_line_eq_of_local_isolation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Type*}
    (T : E → O) (F H : E)
    (hIso : ∀ᶠ P in 𝓝 F, T P = T F → P = F)
    (hLine : ∀ t : ℝ, T ((1-t) • F + t • H) = T F) :
    F = H := by
  let p := fun t : ℝ => (1-t) • F + t • H
  have hp0 : p 0 = F := by simp [p]
  have hp : Tendsto p (𝓝 (0 : ℝ)) (𝓝 F) := by
    rw [← hp0]
    unfold p
    exact ((continuousAt_const.sub continuousAt_id).smul continuousAt_const).add
      (continuousAt_id.smul continuousAt_const)
  have h := (hp.eventually hIso).mono fun t ht => ht (hLine t)
  obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff_ball.mp h
  have ha : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
    linarith
  have hw : p (ε/2) = F := hεb _ ha
  have hd : (ε/2) • (H-F) = 0 := by
    calc
      (ε/2) • (H-F) = p (ε/2)-F := by simp [p,smul_sub,sub_smul]; abel
      _ = 0 := by rw [hw,sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (by linarith))).symm

/-- Equality of the whole parent outputs is injective once the full
derivative polynomial has been recovered. This holds globally on that
fiber despite using a local inverse to detect the affine lower block. -/
theorem parentAtlas_fiber_given_degree_eq {k r : ℕ} (hr : 1≤r)
    (A : GSpace k r → GSpace k r) (Γ : GSpace k r × Tangent → ℝ)
    (ψ : Tangent → Tangent) (F H : CoefficientSpace k)
    (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ (k+2 : ℕ) ψ 0)
    (hΓ : ContDiffAt ℝ (k+2 : ℕ) Γ (gPart (coefficientChangeEquiv k r hr F),0))
    (hIso : ∀ᶠ P in 𝓝 F, parentAtlas k r hr A Γ ψ P = parentAtlas k r hr A Γ ψ F → P = F)
    (hG : gPart (coefficientChangeEquiv k r hr F) = gPart (coefficientChangeEquiv k r hr H))
    (hRead : parentAtlas k r hr A Γ ψ F = parentAtlas k r hr A Γ ψ H) : F = H := by
  apply affine_line_eq_of_local_isolation _ _ _ hIso
  intro t
  let Y := coefficientChangeEquiv k r hr F
  let Z := coefficientChangeEquiv k r hr H
  have lEq : lowerReadout k r hr Γ ψ Y = lowerReadout k r hr Γ ψ Z := by
    funext j
    have h := congrFun hRead ((rowEquiv k r hr).symm (Sum.inr j))
    simpa only [parentAtlas,Equiv.apply_symm_apply,appendedMap,Sum.elim_inr] using h
  have hC : coefficientChangeEquiv k r hr ((1-t) • F + t • H) = coefficientLine Y Z t := by
    simp only [coefficientLine,map_add,map_smul,Y,Z]
  funext i
  simp only [parentAtlas,hC]
  change Sum.elim (A (gPart (coefficientLine Y Z t))) (lowerReadout k r hr Γ ψ (coefficientLine Y Z t))
    (rowEquiv k r hr i) = Sum.elim (A (gPart Y)) (lowerReadout k r hr Γ ψ Y) (rowEquiv k r hr i)
  rw [gPart_coefficientLine Y Z hG t,lowerReadout_coefficientLine hr Γ ψ Y Z hG hψ0 hψ hΓ,lEq,
    ← add_smul,sub_add_cancel,one_smul]

private theorem parentAtlas_local_isolation {k : ℕ}
    (T : CoefficientSpace k → CoefficientSpace k) (F : CoefficientSpace k)
    (hT : ContDiffAt ℝ 1 T F) (hDet : (coordinateJacobian T F).det ≠ 0) :
    ∀ᶠ P in 𝓝 F, T P = T F → P = F := by
  classical
  obtain ⟨e,hF,he⟩ := atlas_local_inverse T F hT hDet
  exact (e.open_source.eventually_mem hF).mono
    (fun P hP hp => e.injOn hP hF (by simpa only [he] using hp))

private theorem parentAtlas_degree_output_eq {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w : Bool) (ψ : Tangent → Tangent) (Γ : CoefficientParameters (k-r) → ℝ)
    (F H : CoefficientSpace k)
    (h : parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ F =
      parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ H) :
    actualOutput (k-r) w ψ Γ (derivativeCoeffEquiv k r hrk (gPart (coefficientChangeEquiv k r hr F))) =
      actualOutput (k-r) w ψ Γ (derivativeCoeffEquiv k r hrk (gPart (coefficientChangeEquiv k r hr H))) := by
  have hD' : derivativeAtlas k r hrk hD w ψ Γ (gPart (coefficientChangeEquiv k r hr F)) =
      derivativeAtlas k r hrk hD w ψ Γ (gPart (coefficientChangeEquiv k r hr H)) := by
    funext j
    have h' := congrFun h ((rowEquiv k r hr).symm (Sum.inl j))
    simpa only [parentAtlas,Equiv.apply_symm_apply,appendedMap,Sum.elim_inl,firstProjection_apply]
      using h'
  exact (fullRowReindex (k-r) hD w).injective ((derivativeCoeffEquiv k r hrk).symm.injective hD')

private theorem finite_encard_le_of_natCard {α : Type*} (S : Set α) (N : ℕ)
    (hF : Finite S) (hN : Nat.card S ≤ N) : S.encard ≤ N := by
  classical
  letI := Fintype.ofFinite S
  rw [Set.encard,ENat.card_eq_coe_fintype_card,← Nat.card_eq_fintype_card]
  exact_mod_cast hN

/-- The restored derivative critical-value constant and the full lower
triangles preserve the uniform degree-D fiber bound. The bound is chosen
before the external seed, graph family and regular coefficient domain. -/
theorem liftedParent_uniform_fibers {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w : Bool) (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (ψ : Tangent → Tangent) (Γ : CoefficientParameters (k-r) → ℝ)
      (V : Set (CoefficientSpace k)),
      let A := derivativeAtlas k r hrk hD w ψ Γ
      let ΓG := Γ ∘ graphParameters k r hrk
      let T := parentAtlas k r hr A ΓG ψ
      let g := fun F => gPart (coefficientChangeEquiv k r hr F)
      let a := fun F => dropConstant (k-r) (derivativeCoeffEquiv k r hrk (g F))
      ψ 0 = 0 → ContDiffAt ℝ (2*(k-r) : ℕ) ψ 0 → ContDiffAt ℝ (k+2 : ℕ) ψ 0 →
      StrongAtlasRegularOn (k-r) hD w ψ Γ (a '' V) →
      (∀ F ∈ V, ContDiffAt ℝ (k+2 : ℕ) ΓG (g F,0)) →
      (∀ F ∈ V, ContDiffAt ℝ 1 T F ∧ (coordinateJacobian T F).det ≠ 0) →
      ∀ y, (V ∩ T ⁻¹' {y}).encard ≤ N := by
  classical
  obtain ⟨N,hN⟩ := (strong_atlas_whole (k-r) hD hCells hHardt hQQE).2.2
  refine ⟨N,?_⟩
  intro ψ Γ V
  dsimp only
  let D := k-r
  let A := derivativeAtlas k r hrk hD w ψ Γ
  let ΓG := Γ ∘ graphParameters k r hrk
  let T := parentAtlas k r hr A ΓG ψ
  let g := fun F => gPart (coefficientChangeEquiv k r hr F)
  let G := fun F => derivativeCoeffEquiv k r hrk (g F)
  let a := fun F => dropConstant D (G F)
  intro hψ0 hψ hψ' hReg hΓ hSmooth y
  let S := V ∩ T ⁻¹' {y}
  change S.encard ≤ N
  rcases S.eq_empty_or_nonempty with hS | ⟨F₀,hF₀⟩
  · simp [hS]
  let y₀ := retainedActualOutput D w ψ Γ (a F₀)
  let R := {p : NonconstantCoefficients D | p ∈ a '' V ∧ retainedActualOutput D w ψ Γ p = y₀}
  have hR : R.encard ≤ N := by
    have h := hN w ψ Γ (a '' V) y₀ hψ hψ0 hReg
    exact finite_encard_le_of_natCard R N h.1 h.2
  refine (Function.Embedding.encard_le (t := R) ?_).trans hR
  refine ⟨fun F => ⟨a F.val,⟨F.val,F.property.1,rfl⟩,?_⟩,?_⟩
  · funext row
    have hread := parentAtlas_degree_output_eq hr hrk hD w ψ Γ F.val F₀
      (F.property.2.trans hF₀.2.symm)
    exact (actualDegreeOutput_reduced D w ψ Γ (G F.val) row).symm.trans
      ((congrFun hread row.val).trans (actualDegreeOutput_reduced D w ψ Γ (G F₀) row))
  · intro F H hFH
    have hEq : T F.val = T H.val := F.property.2.trans H.property.2.symm
    have hG := actualDegreeOutput_fiber_injective D w ψ Γ (G F.val) (G H.val)
      (congrArg Subtype.val hFH) (parentAtlas_degree_output_eq hr hrk hD w ψ Γ F.val H.val hEq)
    exact Subtype.ext (parentAtlas_fiber_given_degree_eq hr A ΓG ψ F.val H.val
      hψ0 hψ' (hΓ F.val F.property.1)
      (parentAtlas_local_isolation T F.val (hSmooth F.val F.property.1).1 (hSmooth F.val F.property.1).2)
      ((derivativeCoeffEquiv k r hrk).injective hG) hEq)

/-- At m=2 the parent has no derivative-level constant, and the
degree-D fiber theorem applies directly to the native output reindexing. -/
theorem baseParent_uniform_fibers {D : ℕ} (hD : 6≤D)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (w : Bool) (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
      (V : Set (CoefficientSpace D)),
      ψ 0 = 0 → ContDiffAt ℝ (2*D : ℕ) ψ 0 →
      StrongAtlasRegularOn D hD w ψ Γ ((coefficientsInDegree D) '' V) →
      ∀ y, (V ∩ baseAtlas D hD w ψ Γ ⁻¹' {y}).encard ≤ N := by
  classical
  obtain ⟨N,hN⟩ := (strong_atlas_whole D hD hCells hHardt hQQE).2.2
  refine ⟨N,?_⟩
  intro w ψ Γ V hψ0 hψ hReg y
  let E := coefficientsInDegree D
  let e := outputComplementEquiv w D hD
  let y₀ := fun r => E y (e.symm r)
  let R := {a : NonconstantCoefficients D | a ∈ E '' V ∧ retainedActualOutput D w ψ Γ a = y₀}
  have hR := hN w ψ Γ (E '' V) y₀ hψ hψ0 hReg
  have hBound := finite_encard_le_of_natCard R N hR.1 hR.2
  refine (Function.Embedding.encard_le (t := R) ?_).trans hBound
  refine ⟨fun F => ⟨E F.val,⟨F.val,F.property.1,rfl⟩,?_⟩,?_⟩
  · funext j
    have h := congrArg (fun P : CoefficientSpace D => E P (e.symm j)) F.property.2
    change E (E.symm (retainedSquare D hD w ψ Γ (E F.val))) (e.symm j) = y₀ j at h
    rw [E.apply_symm_apply,retainedSquare,e.apply_symm_apply] at h
    exact h
  · intro F H h
    exact Subtype.ext (E.injective (congrArg Subtype.val h))

end PaperI.NullSlice
