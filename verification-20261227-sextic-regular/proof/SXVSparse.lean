import SXVSampleLink

/-! Drop zero terms before coefficient extraction. This reduces kernel
work on the linear, parabolic, mixed and remainder models. -/
namespace PaperII.SVChart

def trim (p : List RationalTerm) := p.filter (fun t => t.2 != 0)

theorem trim_eval (p : List RationalTerm) : termsEval (trim p) = termsEval p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,a⟩
    unfold trim at ih ⊢
    by_cases h : a = 0 <;> simp [h, termsEval, ih]

theorem trim_product (ps : List (List RationalTerm)) :
    factorProduct (ps.map trim) = factorProduct ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [factorProduct, trim_eval, ih]

def sparseMatrix (m : Model) : Matrix (Fin 83) (Fin 83) ℚ := fun i j =>
  treeCoeff ((factorLists (modelStatesQ m (literalRows m i).1) (inputIndex j)).map trim)
    (indexTriple (literalRows m i).2)

theorem sparse_eq (m : Model) : sparseMatrix m = treeMatrix m := by
  funext i j
  unfold sparseMatrix treeMatrix treeEntry
  rw [← coeff_factorProduct, trim_product, coeff_factorProduct]

#print axioms trim_eval
#print axioms trim_product
#print axioms sparse_eq
end PaperII.SVChart
