import PaperILean.ParentLiftConclusion

noncomputable section

namespace PaperI.ParentLift

open Set Filter
open scoped Topology
open StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DerivativeAtlasGraphParameter (gPart)

theorem lowerReadout_eq_original {k r : ℕ} (hr : 1≤r)
    (F : CoefficientSpace k) (ψ : Tangent → Tangent) (c : Tangent → ℝ)
    (Γ : DerivativeAtlasGraphParameter.GSpace k r × Tangent → ℝ)
    (hψ0 : ψ 0=0) (hψ : ContinuousAt ψ 0)
    (hc : (fun v => Γ (gPart (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F), v))
      =ᶠ[𝓝 (0:Tangent)] c)
    (h : DifferentiationCoefficientChange.HIndex k r) :
    DerivativeAtlasClosure.lowerReadout k r hr Γ ψ
      (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F) h =
      BinaryExternalJetTransport.jetCoeff (DerivativeAtlasTriangular.tangentExponent h)
        (fun v => originalNormalPhase F (h.val 0) ![c (ψ v), (ψ v) 0, (ψ v) 1]) := by
  let Y := DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F
  have hF : DerivativeAtlasGraphParameter.parentCoefficients k r hr Y = F :=
    (DifferentiationCoefficientChange.coefficientChangeEquiv k r hr).symm_apply_apply F
  unfold DerivativeAtlasClosure.lowerReadout BinaryExternalJetTransport.jetCoeff
  congr 1
  have hh : Tendsto ψ (𝓝 (0:Tangent)) (𝓝 (0:Tangent)) := by
    simpa only [ContinuousAt,hψ0] using hψ
  have he : DerivativeAtlasGraphParameter.lowerScalar k r hr Γ ψ (h.val 0) Y =ᶠ[𝓝 (0:Tangent)]
      (fun v => originalNormalPhase F (h.val 0) ![c (ψ v),(ψ v) 0,(ψ v) 1]) := by
    filter_upwards [hc.comp_tendsto hh] with v hv
    change Γ (gPart Y,ψ v) = c (ψ v) at hv
    change originalNormalPhase (DerivativeAtlasGraphParameter.parentCoefficients k r hr Y) (h.val 0)
      ![Γ (gPart Y,ψ v),(ψ v) 0,(ψ v) 1] = _
    rw [hF,hv]
  have he' : DerivativeAtlasGraphParameter.lowerScalar k r hr Γ ψ (h.val 0) Y =ᶠ[𝓝[univ] (0:Tangent)]
      (fun v => originalNormalPhase F (h.val 0) ![c (ψ v),(ψ v) 0,(ψ v) 1]) := by
    simpa only [nhdsWithin_univ] using he
  have hi := he'.iteratedFDerivWithin_eq (𝕜 := ℝ) he.self_of_nhds
    (BinaryExternalJetTransport.coordinateDerivativeOrder (DerivativeAtlasTriangular.tangentExponent h)).length
  simp only [iteratedFDerivWithin_univ] at hi
  rw [hi]

/-- Paper I I2294–2310. Both maps use the literal varying selected graph.
The higher-order case restores the derivative critical-value constant and
appends every lower triangular jet except the original global constant. -/
theorem parent_lift_whole (k m : ℕ) (hm : 2≤m) (hmk : m≤k/2) (hD : 6≤k-(m-2)) :
    let r := m-2
    let D := k-r
    let hrk : r≤k := by omega
    let hk : 6≤k := le_trans hD (Nat.sub_le ..)
    ∃ (g : Polynomial ℝ) (c₀ c₁ : ℝ),
      g.eval 0≠0 ∧ c₀≠0 ∧ c₁≠0 ∧
      (∀ A b C, b≠0 → ordinaryFactor D g A b C = b^tD D*g.eval (A*C/b^2)) ∧
      (∀ w, Fintype.card (RetainedRows w D)=dimension D) ∧
      (∀ F : CoefficientSpace k, ∀ (c : Tangent → ℝ) (ψ : Tangent → Tangent)
          (M : Tangent ≃L[ℝ] Tangent) (P C₀ : ℝ),
        2≤P →
        P ^ (-C₀) ≤ |originalNormalPhase F m 0| → |originalNormalPhase F m 0| ≤ P ^ C₀ →
        c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
        (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0) →
        ψ 0=0 → HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0 →
        ContDiffAt ℝ (2*D : ℕ) ψ 0 →
        (m=2 ∧ ∃ (Γ : CoefficientParameters k → ℝ) (Ω : Set (CoefficientParameters k)),
          IsOpen Ω ∧ (coefficientsInDegree k F,0)∈Ω ∧
          (∀ p∈Ω, normalAtParameter k p 1 (Γ p)=0 ∧ normalAtParameter k p 2 (Γ p)≠0) ∧
          ((fun v => Γ (coefficientsInDegree k F,v)) =ᶠ[𝓝 (0:Tangent)] c) ∧
          (∀ w, retainedActualOutput k w ψ Γ (coefficientsInDegree k F) =
            fun row => actualOutputWithGraph k w ψ c
              (zeroInsert (zeroIndex k) (coefficientsInDegree k F)) row.val) ∧
          ParentAtlasConclusion k D g c₀ c₁ F c ψ M (originalNormalPhase F m 0)
            (fun w => baseAtlas k hk w ψ Γ)) ∨
          (∃ (hr : 1≤r) (Γ : CoefficientParameters D → ℝ) (Ω : Set (CoefficientParameters D)),
            let Y := DifferentiationCoefficientChange.coefficientChangeEquiv k r hr F
            let G := gPart Y
            let ΓG := Γ ∘ graphParameters k r hrk
            let Gfull := derivativeCoeffEquiv k r hrk G
            let f := fun w => DerivativeAtlasClosure.parentAtlas k r hr
                (derivativeAtlas k r hrk hD w ψ Γ) ΓG ψ
            Fintype.card (DifferentiationCoefficientChange.OutputIndex k r)=dimension k ∧
            IsOpen Ω ∧ baseParameter D Gfull∈Ω ∧
            (∀ p∈Ω, normalAtParameter D p 1 (Γ p)=0 ∧ normalAtParameter D p 2 (Γ p)≠0) ∧
            ((fun v => ΓG (G,v)) =ᶠ[𝓝 (0:Tangent)] c) ∧
            (∀ w, actualOutput D w ψ Γ Gfull = actualOutputWithGraph D w ψ c Gfull) ∧
            (∀ h : DifferentiationCoefficientChange.HIndex k r,
              DerivativeAtlasClosure.lowerReadout k r hr ΓG ψ Y h =
                BinaryExternalJetTransport.jetCoeff (DerivativeAtlasTriangular.tangentExponent h)
                  (fun v => originalNormalPhase F (h.val 0) ![c (ψ v),(ψ v) 0,(ψ v) 1])) ∧
            ParentAtlasConclusion k D g c₀ c₁ F c ψ M (originalNormalPhase F m 0) f)) := by
  classical
  obtain ⟨g,K,hg,hK,hO,hb,hW⟩ := parentFactors (k-(m-2)) hD
  let r := m-2
  let D := k-r
  let e := (D-2)^2+2
  have hrk : r≤k := by dsimp [r]; omega
  let η := if h : 1≤r then DerivativeAtlasClosure.normalizationConstant k r h else 1
  have hη : η≠0 := by
    dsimp [η]
    split_ifs with h
    · exact DerivativeAtlasClosure.normalizationConstant_ne_zero k r h
    · norm_num
  refine ⟨g,η*(-1)^e,η*(-1)^e*K,hg,?_,?_,hb,fun w => literal_strongAtlas_retained_count w D hD,?_⟩
  · exact mul_ne_zero hη (pow_ne_zero _ (by norm_num))
  · exact mul_ne_zero (mul_ne_zero hη (pow_ne_zero _ (by norm_num))) hK
  intro F c ψ M P C₀ hP hLow hUp hc0 hc1 hc hψ0 hψ1 hψ
  have hp : originalNormalPhase F m 0 ≠ 0 := fun hz => by
    have hpos := Real.rpow_pos_of_pos (by linarith : 0<P) (-C₀)
    rw [hz,abs_zero] at hLow
    exact (not_lt_of_ge hLow) hpos
  by_cases hm2 : m=2
  · subst m
    obtain ⟨Γ,Ω,hΩ,hB,hReg,hcΓ,hrd,hs⟩ := baseAtlas_signed (D:=k) (by simpa using hD) F c ψ M
      hc0 hc1 hc hp hψ0 hψ1 hψ
    left
    refine ⟨rfl,Γ,Ω,hΩ,hB,hReg,hcΓ,hrd,?_⟩
    apply conclusion_of_signed hD g K η hη hK hO hW F c ψ M _ hp
    simpa [η,r,D] using hs
  · have hr : 1≤m-2 := by omega
    have ho : k+2≤2*(k-(m-2)) := by omega
    have hn1 : m-2+1=m-1 := by omega
    have hn2 : m-2+2=m := by omega
    obtain ⟨Γ,Ω,hΩ,hB,hReg,hcΓ,hread,hs⟩ := append_degree_atlas hr hrk hD ho F c ψ M
      hc0 hc1 (by rw [hn1]; exact hc) (by rw [hn2]; exact hp) hψ0 hψ1 hψ
    right
    refine ⟨hr,Γ,Ω,selectedParentCard k r hr,hΩ,hB,hReg,hcΓ,hread,fun h => lowerReadout_eq_original hr F ψ c _
      hψ0 hψ.continuousAt hcΓ h,?_⟩
    have heη : η = DerivativeAtlasClosure.normalizationConstant k r hr := dif_pos hr
    apply conclusion_of_signed hD g K η hη hK hO hW F c ψ M _ hp
    rw [heη]
    simpa only [hn2] using hs

end PaperI.ParentLift
