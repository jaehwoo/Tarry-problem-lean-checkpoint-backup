import PaperILean.GaussAtlasFiniteJacobian
import PaperILean.GaussAtlasAffineEndpoint

/-! Express the exact model's affine scalar seed and fixed linear graph
reference in the very same finite external-data space used for comparison. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology BigOperators

private abbrev tangentAxis (i : Fin 2) : Tangent := Pi.single i 1

private theorem matrixMap_eval (L : Tangent →L[ℝ] Tangent) (u : Tangent) (i : Fin 2) :
    (∑ j : Fin 2, L (tangentAxis j) i * u j) = L u i := by
  have hu : u = u 0 • tangentAxis 0 + u 1 • tangentAxis 1 := by
    ext i
    fin_cases i <;> simp
  conv_rhs => rw [hu]
  simp [Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,mul_comm]

private def unitExponent (N : ℕ) (hN : 1 ≤ N) (i : Fin 2) : TangentExponent N :=
  ⟨Finsupp.single i 1,by simpa using hN⟩

def dataOfLinear (N : ℕ) (hN : 1 ≤ N) (ψ G : Tangent →L[ℝ] Tangent) : GaussData N :=
  (fun s => ∑ j : Fin 2, if s.2 = unitExponent N hN j then ψ (tangentAxis j) s.1 else 0,
   fun s => G (tangentAxis s.2) s.1)

theorem fixedGaussReference_dataOfLinear (N : ℕ) (hN : 1 ≤ N) (ψ G : Tangent →L[ℝ] Tangent) :
    fixedGaussReference N (dataOfLinear N hN ψ G) = G := by
  ext u i
  rw [fixedGaussReference_applies 0 N (0 : FullCoefficients 0),readGaussReference_eq]
  exact matrixMap_eval G u i

theorem fixedGaussSeed_dataOfLinear (k N : ℕ) (hN : 1 ≤ N) (ψ G : Tangent →L[ℝ] Tangent) :
    fixedGaussSeed k N (dataOfLinear N hN ψ G) = ψ := by
  classical
  funext u
  ext i
  rw [fixedGaussSeed,readGaussSeed_eq,← matrixMap_eval ψ u i]
  change (∑ e : TangentExponent N,
    (∑ j : Fin 2, if e = unitExponent N hN j then ψ (tangentAxis j) i else 0) *
      (u 0)^(e.val 0)*(u 1)^(e.val 1)) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (unitExponent N hN j)]
  · fin_cases j <;> simp [unitExponent]
  · intro e _ he
    simp [he]
  · intro he
    exact (he (Finset.mem_univ _)).elim

def affineGaussSeedLinear (r b : ℝ) (G : Tangent ≃L[ℝ] Tangent) : Tangent →L[ℝ] Tangent :=
  let P₀ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (G : Tangent →L[ℝ] Tangent)
  let P₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
    (G : Tangent →L[ℝ] Tangent)
  ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then r • P₀ + b • P₁ else P₁

theorem affineGaussSeedLinear_apply (r b : ℝ) (G : Tangent ≃L[ℝ] Tangent) (u : Tangent) :
    affineGaussSeedLinear r b G u = affineGaussSeed r b G u := by
  ext i
  fin_cases i <;> simp [affineGaussSeedLinear,affineGaussSeed]

def affineModelData (N : ℕ) (hN : 1 ≤ N) (r b : ℝ) (G : Tangent ≃L[ℝ] Tangent) : GaussData N :=
  dataOfLinear N hN (affineGaussSeedLinear r b G) G

theorem externalGaussJacobian_affine_model {k m n : ℕ} (hk : 1 ≤ k) (hn : n=m-1) (w : Bool)
    (C Y : FullCoefficients k × Tangent → ℝ) (F : FullCoefficients k)
    (r b : ℝ) (G : Tangent ≃L[ℝ] Tangent)
    (hS : ∀ a : Rows k, ContDiffAt ℝ (2*k+1 : ℕ) (parametricAtlasRow k n a.1.val C Y)
      ((F,affineModelData (2*k) (by omega) r b G),0)) :
    let V := fun c : FullIndex k => (referenceFullEquiv k G).symm (Pi.single c 1)
    externalGaussJacobian k n w C Y (F,affineModelData (2*k) (by omega) r b G) V =
      fullGaussJacobian k m w C Y (affineGaussSeed r b G) G F := by
  let d := affineModelData (2*k) (by omega) r b G
  intro V
  have hψ : fixedGaussSeed k (2*k) d = affineGaussSeed r b G := by
    rw [show d = dataOfLinear (2*k) (by omega) (affineGaussSeedLinear r b G) G from rfl,
      fixedGaussSeed_dataOfLinear]
    exact funext (affineGaussSeedLinear_apply r b G)
  have hG : fixedGaussReference (2*k) d = (G : Tangent →L[ℝ] Tangent) :=
    fixedGaussReference_dataOfLinear (2*k) (by omega) (affineGaussSeedLinear r b G) G
  ext a c
  rw [externalGaussJacobian_entry hn w C Y F d V a c (hS a),hψ,hG]
  rfl

end PaperI.GaussAtlas
