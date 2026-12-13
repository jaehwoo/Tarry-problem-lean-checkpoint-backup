import PaperILean.GaussAtlasPolynomialJets

/-! Actual endpoint bounds for complete parent coefficient directions on the
normalized physical/Gauss branch. Centering is by translation of the full
coefficient vector, keeping its transverse directions. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

def centerBranch {k : ℕ} (F : FullCoefficients k) (C : FullCoefficients k × Tangent → ℝ) :
    FullCoefficients k × Tangent → ℝ := fun q => C (F+q.1,q.2)

private theorem centerBranch_regular {k : ℕ} (F : FullCoefficients k)
    (C : FullCoefficients k × Tangent → ℝ) (N : WithTop ℕ∞)
    (h : ContDiffAt ℝ N C (F,0)) : ContDiffAt ℝ N (centerBranch F C) 0 := by
  let t : FullCoefficients k × Tangent → FullCoefficients k × Tangent := fun q => (F+q.1,q.2)
  have ht : ContDiff ℝ N t := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hCt : ContDiffAt ℝ N C (t 0) := by simpa [t] using h
  exact hCt.comp 0 ht.contDiffAt

private theorem scalarPartialU_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E × ℝ → ℝ) (hg : DifferentiableAt ℝ g 0) :
    partialU g 0 = deriv (fun t : ℝ => g (0,t)) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => ((0 : E),t)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0:E)).prodMk (hasDerivAt_id 0)
  have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine rfl
  exact h.deriv.symm

private theorem gaussEquation_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (C : E × Tangent → ℝ) (hC : ContDiffAt ℝ (N+1 : ℕ) C 0) :
    ContDiffAt ℝ (N : ℕ) (gaussEquation C) 0 := by
  let A := (E × Tangent) × ℝ
  let p : A → E × Tangent := fun q => (q.1.1,![q.2,q.1.2 1])
  have hp : ContDiff ℝ (N : ℕ) p := by
    apply contDiff_fst.fst.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_snd
    · change ContDiff ℝ (N : ℕ) (fun q : A => q.1.2 1)
      exact (contDiff_apply ℝ ℝ 1).comp contDiff_fst.snd
  have h0 : p 0 = 0 := by
    change ((0 : E),(![0,0]:Tangent)) = 0
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> rfl
  let g : E × Tangent → ℝ := fun q => graphDy C q.1 q.2
  have hg : ContDiffAt ℝ (N : ℕ) g (p 0) := by
    rw [h0]
    exact graphDy_contDiffAt_finite N C (0:E) (0:Tangent) hC
  have hread : ContDiff ℝ (N : ℕ) (fun q : A => q.1.2 0) :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_fst.snd
  exact (hg.comp 0 hp.contDiffAt).sub hread.contDiffAt

private theorem gaussEquation_partialU {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E × Tangent → ℝ) (hC : ContDiffAt ℝ 2 C 0) :
    partialU (gaussEquation C) 0 = fderiv ℝ (graphDy C 0) 0 yDirection := by
  have h2 : ContDiffAt ℝ (1+1 : ℕ) C 0 := hC
  rw [scalarPartialU_eq _ ((gaussEquation_regular 1 C h2).differentiableAt le_rfl)]
  have hgd : ContDiffAt ℝ 1 (graphDy C 0) 0 := by
    have h := graphDy_contDiffAt C 0 0 hC
    exact h.comp (0:Tangent) (contDiffAt_const.prodMk contDiffAt_id)
  have hline : HasDerivAt (fun t : ℝ => (![t,0] : Tangent)) yDirection 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id 0
    · simpa [yDirection] using hasDerivAt_const (0:ℝ) (0:ℝ)
  have hz : (![0,0] : Tangent) = 0 := by ext i; fin_cases i <;> rfl
  have h := (hgd.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hz.symm
  have he : (fun t : ℝ => gaussEquation C (0,t)) = fun t => graphDy C 0 ![t,0] := by
    funext t
    simp [gaussEquation]
  rw [he]
  exact h.deriv

/-- Both true endpoint branches have a common finite bound depending
polynomially on the complete ambient coefficient bound and the two original
pivot inverses. The displayed constants expose the two scalar recurrences. -/
theorem normalized_actual_branch_JetLE (k n N : ℕ) (hN : 1 ≤ N) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ s : ℕ,
    ∀ (F : FullCoefficients k) (C Y : FullCoefficients k × Tangent → ℝ) (H : ℝ),
      1 ≤ H → ‖F‖ ≤ H →
      C (F,0) = 0 → Y (F,0) = 0 →
      ContDiffAt ℝ (N+1 : ℕ) C (F,0) → ContDiffAt ℝ (N : ℕ) Y (F,0) →
      (∀ᶠ q in 𝓝 (F,(0 : Tangent)), physicalScalar n C q = 0) →
      (∀ᶠ q in 𝓝 (F,(0 : Tangent)), graphDy C q.1 (sectionGaussY Y q.1 q.2)=q.2 0) →
      let κ := normalEquation k (n+1) ((F,0),0)
      let r := fderiv ℝ (graphDy C F) 0 yDirection
      κ ≠ 0 → |κ⁻¹| ≤ H → r ≠ 0 → |r⁻¹| ≤ H →
      let M := C₀*H^s + H
      JetLE (N+1) C (F,0) (implicitBound M (N+1)) ∧
        JetLE N Y (F,0) (implicitBound (M+implicitBound M (N+1)+1) N) := by
  obtain ⟨C₀,hC₀,s,hpoly⟩ := normalEquation_JetLE k n (N+1)
  refine ⟨C₀,hC₀,s,?_⟩
  intro F C Y H hH hF hC0 hY0 hC hY hCroot hYroot κ r hκ hκH hr hrH M
  let p₀ : FullCoefficients k × Tangent := (F,0)
  let G₀ : (FullCoefficients k × Tangent) × ℝ := (p₀,0)
  let g : (FullCoefficients k × Tangent) × ℝ → ℝ := fun z => normalEquation k n (G₀+z)
  let c := centerBranch F C
  let y := centerBranch F Y
  have hpadd (q : FullCoefficients k × Tangent) : p₀+q = (F+q.1,q.2) := by
    apply Prod.ext
    · rfl
    · exact zero_add q.2
  have hc0 : c 0 = 0 := by simpa [c,centerBranch] using hC0
  have hy0 : y 0 = 0 := by simpa [y,centerBranch] using hY0
  have hc : ContDiffAt ℝ (N+1 : ℕ) c 0 := centerBranch_regular F C _ hC
  have hy : ContDiffAt ℝ (N : ℕ) y 0 := centerBranch_regular F Y _ hY
  have hT : Tendsto (fun q : FullCoefficients k × Tangent => p₀+q) (𝓝 0) (𝓝 p₀) := by
    have ht : ContinuousAt (fun q : FullCoefficients k × Tangent => p₀+q) 0 := continuousAt_const.add continuousAt_id
    simpa only [ContinuousAt,add_zero] using ht
  have hca : ∀ᶠ q in 𝓝 (0 : FullCoefficients k × Tangent), g (q,c q)=0 := by
    filter_upwards [hT.eventually hCroot] with q hq
    change physicalScalar n C (p₀+q)=0 at hq
    change normalEquation k n ((p₀+q),0+c q)=0
    rw [zero_add,hpadd]
    rw [hpadd] at hq
    exact hq
  have hya : ∀ᶠ q in 𝓝 (0 : FullCoefficients k × Tangent), gaussEquation c (q,y q)=0 := by
    filter_upwards [hT.eventually hYroot] with q hq
    change graphDy C (p₀+q).1 (sectionGaussY Y (p₀+q).1 (p₀+q).2) = (p₀+q).2 0 at hq
    rw [hpadd] at hq
    apply sub_eq_zero.mpr
    simpa only [p₀,Prod.mk_add_mk,zero_add,Prod.fst,Prod.snd,c,y,centerBranch,
      sectionGaussY,graphDy] using hq
  have hg : ContDiffAt ℝ (N+1 : ℕ) g 0 := (normalEquation_contDiff k n _).comp
    (contDiff_const.add contDiff_id) |>.contDiffAt
  have hG : ‖G₀‖ ≤ H := by simpa [G₀,p₀] using hF
  have hgj : JetLE (N+1) g 0 M := by
    intro j hj
    rw [show g = _ from rfl,iteratedFDeriv_comp_add_left (f := normalEquation k n),add_zero]
    exact (hpoly H hH G₀ hG j hj).trans (le_add_of_nonneg_right (zero_le_one.trans hH))
  have hgP : partialU g 0 = κ := by
    rw [scalarPartialU_eq g (hg.differentiableAt (by exact_mod_cast (show 1 ≤ N+1 by omega)))]
    have he : (fun t : ℝ => g (0,t)) = fun t => normalEquation k n (p₀,t) := by
      funext t
      unfold g
      congr 1
      exact Prod.ext (add_zero _) (zero_add _)
    rw [he]
    exact (normalValue_hasDerivAt_x k F n 0 0).deriv
  have hc2 : ContDiffAt ℝ 2 c 0 := hc.of_le (by exact_mod_cast (show 2 ≤ N+1 by omega))
  have hgR : partialU (gaussEquation c) 0 = r := by
    rw [gaussEquation_partialU c hc2]
    have he : graphDy c (0 : FullCoefficients k) = graphDy C (F+0) := rfl
    rw [he,add_zero]
  have hm : H ≤ M := le_add_of_nonneg_left (show 0 ≤ C₀*H^s by positivity)
  obtain ⟨hjC,hjY⟩ := both_implicit_jet_bounds N g c y M (hH.trans hm) hg hgj hc hc0 hy hy0 hca hya
    (by rwa [hgP]) (by rw [hgP]; exact hκH.trans hm) (by rwa [hgR]) (by rw [hgR]; exact hrH.trans hm)
  constructor
  · intro j hj
    have h := hjC j hj
    have he : c = fun q => C (p₀+q) := by funext q; rw [hpadd]; rfl
    rw [he] at h
    rw [iteratedFDeriv_comp_add_left (f := C),add_zero] at h
    exact h
  · intro j hj
    have h := hjY j hj
    have he : y = fun q => Y (p₀+q) := by funext q; rw [hpadd]; rfl
    rw [he] at h
    rw [iteratedFDeriv_comp_add_left (f := Y),add_zero] at h
    exact h

end PaperI.GaussAtlas
