import PaperILean.GaussAtlasSeed
import PaperILean.GaussAtlasComplete

/-! Literal Taylor coefficients of any external strip map induce the same
actual atlas coefficient germ and Jacobian. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter MvPolynomial StrongAtlas StrongAtlasActualConstantColumn CollarNet
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open scoped Topology BigOperators

def gaussDataOfSeed (N : ℕ) (ψ : Tangent → Tangent) (R : Tangent →L[ℝ] Tangent) : GaussData N :=
  (fun s => coeff s.2.val (tangentTaylorPolynomial N (fun u => ψ u s.1)),
    fun s => R (Pi.single s.2 1) s.1)

theorem fixedGaussSeed_gaussDataOfSeed (k N : ℕ) (ψ : Tangent → Tangent) (R : Tangent →L[ℝ] Tangent)
    (u : Tangent) (i : Fin 2) :
    fixedGaussSeed k N (gaussDataOfSeed N ψ R) u i = eval u (tangentTaylorPolynomial N (fun v => ψ v i)) := by
  rw [fixedGaussSeed,readGaussSeed_eq,tangentTaylorPolynomial_eq_tangentJetPolynomial]
  rw [tangentJetPolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [gaussDataOfSeed,eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  ring

theorem fixedGaussReference_gaussDataOfSeed (N : ℕ) (ψ : Tangent → Tangent) (R : Tangent →L[ℝ] Tangent) :
    fixedGaussReference N (gaussDataOfSeed N ψ R) = R := by
  ext u i
  rw [fixedGaussReference_applies 0 N (0:FullCoefficients 0),readGaussReference_eq]
  let e (j : Fin 2) : Tangent := Pi.single j (1:ℝ)
  have hu : u = u 0 • e 0 + u 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  conv_rhs => rw [hu]
  simp [e,gaussDataOfSeed,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem fixedGaussSeed_gaussDataOfSeed_center (k N : ℕ) (ψ : Tangent → Tangent) (R : Tangent →L[ℝ] Tangent)
    (hψ : ContDiffAt ℝ (N : ℕ) ψ 0) :
    fixedGaussSeed k N (gaussDataOfSeed N ψ R) 0=ψ 0 := by
  ext i
  rw [fixedGaussSeed_gaussDataOfSeed]
  exact tangentTaylorPolynomial_value N _ ((contDiff_apply ℝ ℝ i).contDiffAt.comp 0 hψ)

/-- Equality holds on a complete coefficient neighborhood, hence also
after differentiation in every coefficient direction. -/
theorem actualGaussOutput_of_seed_germ {k m : ℕ} (w : Bool) (a : NonconstantCoefficients k)
    (ψ : Tangent → Tangent) (R : Tangent →L[ℝ] Tangent)
    (hψ : ContDiffAt ℝ (2*k : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (H : ℝ) (W : Set (GaussParameters k (GaussData (2*k))))
    (hW : NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) H W)
    (hq : (zeroInsert (zeroIndex k) a,gaussDataOfSeed (2*k) ψ R) ∈ W) :
    actualGaussOutput k m w (gaussDataOfSeed (2*k) ψ R) =ᶠ[𝓝 a]
      gaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ R := by
  let F := zeroInsert (zeroIndex k) a
  let d := gaussDataOfSeed (2*k) ψ R
  let C := selectedPhysicalGraph k (m-1)
  let Y := selectedGaussInverse k (m-1)
  let v := fun u : Tangent => fun i => eval u (tangentTaylorPolynomial (2*k) (fun z => ψ z i))
  have hv : fixedGaussSeed k (2*k) d = v := funext
    (fun u => funext (fixedGaussSeed_gaussDataOfSeed k _ ψ R u))
  have hR : fixedGaussReference (2*k) d = R := fixedGaussReference_gaussDataOfSeed _ _ _
  obtain ⟨h0,hvCs,hjet⟩ := jet_representative_pi (2*k) ψ hψ
  have hY : ContDiffAt ℝ (2*k : ℕ) Y (F,0) := (hW.gaussSmooth (F,d) hq).of_le
    (coe_order_le (by omega))
  have hC : ContDiffAt ℝ (2*k : ℕ) C (F,0) := (hW.graphSmooth (F,d) hq).of_le
    (coe_order_le (by omega))
  have he := fullGaussAtlas_seed_germ (m := m) w C Y ψ v R F hψ (hvCs.of_le le_top).contDiffAt hψ0 h0
    (hW.gaussCenter (F,d) hq) hY hC hjet
  have hI : Tendsto (zeroInsert (zeroIndex k)) (𝓝 a) (𝓝 F) := by
    have hi := (zeroInsertContinuous k).continuous.continuousAt (x := a)
    have he : (fun b : NonconstantCoefficients k => zeroInsert (zeroIndex k) b) = zeroInsertContinuous k :=
      funext fun b => (zeroInsertContinuous_apply k b).symm
    change Tendsto (fun b : NonconstantCoefficients k => zeroInsert (zeroIndex k) b) (𝓝 a) (𝓝 F)
    rw [he]
    simpa only [F,zeroInsertContinuous_apply] using hi.tendsto
  filter_upwards [he.comp_tendsto hI] with b hb
  change gaussAtlas k m w C Y (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) b =
    gaussAtlas k m w C Y ψ R b
  rw [hv,hR]
  exact funext fun r => congrFun hb r.val

end PaperI.GaussAtlas
