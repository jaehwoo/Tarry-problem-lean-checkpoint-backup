import PaperILean.GaussAtlasOutputs
import PaperILean.StrongAtlasSeedJet

/-! Exactly the finite external Taylor data suffice for the complete Gauss
map, including differentiation with the internal Gauss inverse moving. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology ContDiff

theorem fullGaussAtlas_seed_germ {k m : ℕ} (w : Bool)
    (C Y : FullCoefficients k × Tangent → ℝ) (ψ v : Tangent → Tangent)
    (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k)
    (hψ : ContDiffAt ℝ (2*k : ℕ) ψ 0) (hv : ContDiffAt ℝ (2*k : ℕ) v 0)
    (hψ0 : ψ 0 = 0) (hv0 : v 0 = ψ 0) (hY0 : Y (F,0) = 0)
    (hY : ContDiffAt ℝ (2*k : ℕ) Y (F,0)) (hC : ContDiffAt ℝ (2*k : ℕ) C (F,0))
    (hjet : ∀ n ≤ 2*k, iteratedFDeriv ℝ n v 0 = iteratedFDeriv ℝ n ψ 0) :
    fullGaussAtlas k m w C Y v G =ᶠ[𝓝 F] fullGaussAtlas k m w C Y ψ G := by
  have hT : Tendsto (fun x : FullCoefficients k => (x,(0 : Tangent))) (𝓝 F) (𝓝 (F,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have hZY : sectionGaussY Y F (0 : Tangent) = 0 := by
    ext i
    fin_cases i <;> simp [sectionGaussY,hY0]
  let L : FullCoefficients k → FullCoefficients k × Tangent := fun P => (P,sectionGaussY Y P 0)
  have hLcont : ContinuousAt L F := by
    have h : ContinuousAt (fun q : FullCoefficients k × Tangent => sectionGaussY Y q.1 q.2) (F,0) :=
      (sectionGaussY_joint_contDiffAt Y id F contDiffAt_id hY).continuousAt
    have h' : ContinuousAt (fun P : FullCoefficients k => sectionGaussY Y P 0) F :=
      h.comp (f := fun P : FullCoefficients k => (P,(0:Tangent))) hT
    exact continuousAt_id.prodMk h'
  have hL : Tendsto L (𝓝 F) (𝓝 (F,0)) := by
    simpa only [ContinuousAt,L,hZY] using hLcont
  have hn : ((2*k : ℕ) : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞) := by
    intro he
    exact ENat.coe_ne_top _ (WithTop.coe_inj.mp he)
  filter_upwards [hT.eventually (hY.eventually hn),hL.eventually (hC.eventually hn)]
    with P hYP hCP
  ext a
  unfold fullGaussAtlas rowGerm
  split
  · rfl
  · let g : Tangent → ℝ := fun u => gaussScalarInSeed a.1.val C Y id (P,u)
    have hd := gaussScalarInSeed_contDiffAt a.1.val C Y id P contDiffAt_id hYP hCP
    have hg : ContDiffAt ℝ (2*k : ℕ) g (ψ 0) := by
      rw [hψ0]
      exact hd.comp (0 : Tangent) (contDiffAt_const.prodMk contDiffAt_id)
    change spatialTaylorCoeff (rowPair w a).1 (rowPair w a).2 (g ∘ v) =
      spatialTaylorCoeff (rowPair w a).1 (rowPair w a).2 (g ∘ ψ)
    unfold spatialTaylorCoeff
    rw [jet_comp_of_representatives (rowPair_totalOrder w a) hψ hv hg hv0 hjet]

theorem fullGaussAtlas_polynomial_seed {k m : ℕ}
    (C Y : FullCoefficients k × Tangent → ℝ) (ψ : Tangent → Tangent)
    (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k)
    (hψ : ContDiffAt ℝ (2*k : ℕ) ψ 0) (hψ0 : ψ 0 = 0) (hY0 : Y (F,0) = 0)
    (hY : ContDiffAt ℝ (2*k : ℕ) Y (F,0)) (hC : ContDiffAt ℝ (2*k : ℕ) C (F,0)) :
    ∃ v : Tangent → Tangent, v 0 = 0 ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) v ∧
      (∀ n ≤ 2*k, iteratedFDeriv ℝ n v 0 = iteratedFDeriv ℝ n ψ 0) ∧
      ∀ w, fullGaussAtlas k m w C Y v G =ᶠ[𝓝 F] fullGaussAtlas k m w C Y ψ G := by
  let v : Tangent → Tangent := fun x a => eval x (tangentTaylorPolynomial (2*k) (fun y => ψ y a))
  obtain ⟨h0,hv,htens⟩ := jet_representative_pi (2*k) ψ hψ
  exact ⟨v,h0.trans hψ0,hv,htens,fun w => fullGaussAtlas_seed_germ w C Y ψ v G F
    hψ (hv.of_le le_top).contDiffAt hψ0 h0 hY0 hY hC htens⟩

end PaperI.GaussAtlas
