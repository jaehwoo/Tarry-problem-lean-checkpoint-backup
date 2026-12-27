import AStable

/-! Evaluation at a parameter commutes with polynomial coefficients over
continuous functions. This works also away from triangular matrices. -/
noncomputable section
open PaperI PaperII.AChart
open PaperII.DChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.YChart.Swap

theorem continuous_affine_entry {X : Type} [TopologicalSpace X]
    (L : X → Fin 3 → Fin 3 → ℝ) (b : X → Fin 3 → ℝ)
    (hL : ∀ i j, Continuous (fun x => L x i j))
    (hb : ∀ i, Continuous (fun x => b x i))
    {k : ℕ} (ν μ : MonomialIndex k) :
    Continuous (fun x => entry k (b x) (L x) ν μ) := by
  let u : Fin 3 → C(X,ℝ) := fun i => ⟨_,hb i⟩
  let v : Fin 3 → Fin 3 → C(X,ℝ) := fun i j => ⟨_,hL i j⟩
  let a : Fin 3 → MvPolynomial (Fin 3) C(X,ℝ) := fun i =>
    MvPolynomial.C (u i) + ∑ j, MvPolynomial.C (v i j) * MvPolynomial.X j
  let p := ∏ i : Fin 3, a i ^ (μ.val i).val
  let f := MvPolynomial.coeff (monomialExponent ν) p
  have hf (x : X) : f x = entry k (b x) (L x) ν μ := by
    let ev := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom
    change ev (MvPolynomial.coeff _ p) = _
    rw [← MvPolynomial.coeff_map]
    simp only [p,a,entry,affineCoordinate,map_prod,map_pow,map_add,map_sum,map_mul,
      MvPolynomial.map_C,MvPolynomial.map_X]
    rfl
  exact (show (fun x => f x) = (fun x => entry k (b x) (L x) ν μ) from funext hf) ▸
    (show Continuous (fun x => f x) from f.continuous)

#print axioms continuous_affine_entry
end PaperII.YChart.Swap
