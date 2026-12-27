import SXScale
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SRChart
open PaperII.SVChart (inputIndex inputEquiv inputEquiv_apply diagonalState)
attribute [local irreducible] inputIndex inputEquiv literalRows modelStatesQ
def selected (c : Model) (a : MonomialIndex 6) := literalRows c (inputEquiv.symm a)

theorem selected_injective (c : Model) : Function.Injective (selected c) :=
  (literalRows_injective c).comp inputEquiv.symm.injective

theorem minor_map (c : Model) (h : Fin c.m → Gp) :
    LinearMap.det (FixedNetCoefficientStage.sampleMinor 6 c.m h (selected c)) =
      (minorMatrix c h).det := by
  classical
  rw [← LinearMap.det_toMatrix', ← Matrix.det_submatrix_equiv_self inputEquiv]
  apply congrArg Matrix.det
  funext i j
  rw [Matrix.submatrix_apply, LinearMap.toMatrix'_apply,minorMatrix_actual_entry]
  change originalUpperCoefficientPullback
    (fun j' => if j' = inputEquiv j then (1:ℝ) else 0)
    (h (selected c (inputEquiv i)).1) (selected c (inputEquiv i)).2 = _
  have hsel : selected c (inputEquiv i) = literalRows c i := by
    unfold selected
    rw [Equiv.symm_apply_apply]
  rw [hsel]
  have hsingle : (fun j' => if j' = inputEquiv j then (1:ℝ) else 0) =
      Pi.single (inputEquiv j) 1 := by
    funext k
    simp only [Pi.single_apply]
  rw [hsingle]

theorem arity (c : Model) : c.m - 1 + 1 = c.m := by
  cases c <;> decide

def asTuple (c : Model) (h : Fin c.m → Gp) : Tuple (c.m - 1) :=
  fun i => h (Fin.cast (arity c) i)

private theorem reindex_minor {d r : ℕ} (e : r + 1 = d)
    (h : Fin d → Gp) (rows : MonomialIndex 6 → Fin d × MonomialIndex 6)
    {Δ : ℝ} (hl : Δ ≤ |LinearMap.det (FixedNetCoefficientStage.sampleMinor 6 d h rows)|) :
    Minor 6 Δ (r:=r) (fun i => h (Fin.cast e i)) := by
  subst d
  exact ⟨rows,hl⟩

theorem minor_of_det (c : Model) (h : Fin c.m → Gp) {Δ : ℝ}
    (hl : Δ ≤ |(minorMatrix c h).det|) : Minor 6 Δ (asTuple c h) := by
  apply reindex_minor (arity c) h (selected c)
  rw [minor_map]
  exact hl

#print axioms selected_injective
#print axioms minor_map
#print axioms arity
#print axioms reindex_minor
#print axioms minor_of_det
end PaperII.SRChart
