import Realized

/-! I906–927. Actual entries and the complete class of acceptable
anchor–model pairs use the same exponents, physical parameters and inner
defect. The universal model conclusion remains available even for pairs
that no active key happens to use. -/
noncomputable section
namespace PaperI.Incidence
open Set Metric FullParentCore BoundedCharacteristic GaussNull OriginalNets CommonNullAssignment
open scoped Classical

theorem null_all_lifted {k B e b D : ℕ} (hB : 2 ≤ B)
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality) :
    ∃ L : ℕ, ∀ m : ℕ, 2 ≤ m → m ≤ k/2 →
    ∃ Ca Cp : ℝ, 1 ≤ Ca ∧ 1 ≤ Cp ∧ ∃ K G : ℕ, ∀ defect : ℕ, ∃ M : ℕ,
    ∀ {N C : ℕ}, M ≤ N →
    ∀ {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
      (X : BinDomain d ℓ labels P Λ fixed),
      let H := P^L
      let a := H⁻¹
      let lo := fun i => a*d i
      let hi := fun i => H*d i
      let n := m-1
      let δ := (P^(K+(defect+11)))⁻¹
      let T := coreRQCoordinateCeiling P (d 0/4) (L+6)
      let Ws := coreSafeThresholds k X.frame H T (1+P^5) 1 a Cp lo hi
      let Wo := coreOuterEnlargement Ws (P^G)⁻¹ lo
      let Q := quantifiedSplitCoreRelation n 0 X.frame Ws H T (P^5) δ (rqCoreSource k X.frame H a lo hi)
      δ ≤ (P^defect)⁻¹ ∧ 0 < Wo.pivot ∧
      OriginalNullLocalScaleInput P P 1 (P^5) δ (1/4) 2 (1/4) 0 3 1 1 0 (K+4) 2 1 ∧
      HasCoreBorelRoots Q n 0 X.frame Ws H (P^5) ∧
      ∀ F : CoefficientSpace k,
        let E := {g | CoreOuterFrame F n 0 X.frame Wo H g}
        let A := projectionFiber (projectionDomain Q) F
        (∀ (j : ↥labels) (w : ChartWitness e b D C B N P (normalizedState ℓ F (fixed j.val))),
          w.root.m = m → NullChartAt w.actual.graph 0 (P^b) ((P^e)⁻¹) →
          let g := originalUpperAffineComp (fixed j.val) w.nullLift
          ‖w.nullLift‖ ≤ H ∧ CoreInitialPhysical F 0 X.frame g H a lo hi ∧
            ∃ V : CoreModelDatum k, CoreOriginalInnerAt V F n H δ g) ∧
        ∀ g, CoreInitialPhysical F 0 X.frame g H a lo hi →
          ∀ V : CoreModelDatum k, CoreOriginalInnerAt V F n H δ g → g ∈ A ∧
          ∃ f : Fin 3 → ℝ, ∃ (β d' : OriginalComplexNullParameters → ℂ),
            OriginalModelBoxResult (originalUpperCoefficientPullback F g) V.phase n 2 V.r V.B V.gamma
              H (1+P^5) δ Ca Cp (1/2) (originalModelBoxPhysicalCenter 0 X.frame g)
              (originalModelBoxPhysicalFrame X.frame g) f a β d' ∧
            ∀ p : Plane, originalFrameModelParameters V.gamma g p ∈ ball 0 (20*(1+P^5)) →
              originalFrameModelChart g V.r V.B V.gamma β d' p ∈ E ∧
              |originalFrameModelChart g V.r V.B V.gamma β d' p 3-g 3| ≤ P^(2*(L+6)+5) ∧
              originalFrameRateControl g V.gamma d' p (P^(K+4)*δ) (P^((L+6)+2)) := by
  obtain ⟨L,enter⟩ := null_start_uniform k B e b D hB
  refine ⟨L,?_⟩
  intro m hm hmK
  obtain ⟨Ca,Cp,_,ha,hp,_,_,_,run⟩ :=
    physical_null_admissible_core_at (k:=k) hIFT hCauchy hQE hHardt m hm hmK
  obtain ⟨K,G,hK⟩ := run (L+6) (L+1)
  refine ⟨Ca,Cp,ha,hp,K,G,?_⟩
  intro defect
  refine ⟨L+(K+(defect+11)),?_⟩
  intro N C hN d ℓ labels P Λ fixed X H a lo hi n δ T Ws Wo Q
  have hP := X.base
  have h1 := one_le_two.trans hP
  have h0 := zero_lt_one.trans_le h1
  have hd := X.pos 0
  have h5 : P ≤ P^5 := le_self_pow₀ h1 (by norm_num)
  have h6 : 1+P^5 ≤ P^(L+6) := by
    apply le_trans _ (pow_le_pow_right₀ h1 (by omega : 6 ≤ L+6))
    rw [show (6:ℕ) = 5+1 by rfl,pow_succ P 5]
    linarith only [h5,hP,mul_le_mul_of_nonneg_left hP (pow_nonneg h0.le 5)]
  have ht : (P^(L+1))⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hP.trans (le_self_pow₀ h1 (by omega)))
  obtain ⟨_,hdp,_,hwp,_,_,_,_,_,hr,hf⟩ :=
    hK L (by omega) (by omega) ℓ X.diagonal_pos P (d 0/4) P (P^5) 1 d hP
      (by positivity) (by linarith [X.upper 0]) X.inverse h1 h5 h6 zero_lt_one ht X.pos (defect+11)
  have hδ (i : ℕ) (hi : i ≤ K+(defect+11)) : δ ≤ (P^i)⁻¹ :=
    inv_anti₀ (pow_pos h0 i) (pow_le_pow_right₀ h1 hi)
  refine ⟨hδ _ (by omega),hwp,null_local_scale (K+4) hP hdp.le (hδ _ (by omega)),hr,?_⟩
  intro F E A
  refine ⟨?_,?_⟩
  · intro j w he hnull g
    obtain ⟨_,_,hn,hs,V,hV⟩ := enter hN X F j w hnull
    rw [he] at hV
    exact ⟨hn,hs,V,hV⟩
  · intro g h V hv
    obtain ⟨_,_,_,_,hbox,_⟩ := hf F
    obtain ⟨hg,_,_,_,hmodel⟩ := hbox g h V hv
    exact ⟨hg,hmodel⟩

#print axioms null_all_lifted
end PaperI.Incidence
end
