import RWData
import RWVLeftSheet
import RWVStability

/-! II1425–1562. Characters of the ten selected minors in the original coefficient space. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.WRChart
open PaperII.WVChart (inputIndex inputEquiv inputEquiv_apply inputExponentSums diagonalState
  diagonalState_sourceShift diagonalState_sourceLinear finite_weight_product det_scale_of_entry_equality)

abbrev Model.m (c : Model) := sampleCount c

attribute [local irreducible] inputIndex inputEquiv literalRows modelStatesQ
theorem minorMatrix_diagonal_entries (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    minorMatrix m (fun t => diagonalState s (h t)) =
      fun i j => (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹ *
        (SamplingScaling.rowWeight s (inputEquiv j) * minorMatrix m h i j) := by
  funext i j
  change SamplingScaling.entry 8 _ _ _ _ = _
  rw [diagonalState_sourceShift, diagonalState_sourceLinear s hs,
    SamplingScaling.entry_conjugate s hs]
  change _ * _ * minorMatrix m h i j = _
  ring

theorem minorMatrix_weight_factor (m : Model) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    (∏ i : Fin (Finite78.size78 8), (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹) *
        (∏ j : Fin (Finite78.size78 8), SamplingScaling.rowWeight s (inputEquiv j)) =
      ∏ a : Fin 3, s a ^ ((330 : ℤ) - (exponents m a : ℤ)) := by
  classical
  rw [Finset.prod_inv_distrib, finite_weight_product, finite_weight_product]
  have hin (a : Fin 3) : (∑ j : Fin (Finite78.size78 8), ((inputEquiv j).val a).val) = 330 := by
    simpa only [inputEquiv_apply] using congrFun inputExponentSums a
  simp only [hin, fun a => congrFun (rowExponentSums m) a]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  simpa only [div_eq_mul_inv, mul_comm] using
    (zpow_natCast_sub_natCast₀ (hs a) 330 (exponents m a)).symm

theorem minorMatrix_diagonal_det (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ)
    (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    (minorMatrix m (fun t => diagonalState s (h t))).det =
      (∏ a : Fin 3, s a ^ ((330 : ℤ) - (exponents m a : ℤ))) * (minorMatrix m h).det := by
  exact det_scale_of_entry_equality (minorMatrix m h)
    (minorMatrix m (fun t => diagonalState s (h t)))
    (fun i => (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹)
    (fun j => SamplingScaling.rowWeight s (inputEquiv j))
    (∏ a : Fin 3, s a ^ ((330 : ℤ) - (exponents m a : ℤ)))
    (minorMatrix_diagonal_entries m h s hs) (minorMatrix_weight_factor m s hs)

def Model.factor (c : Model) (x y z : ℝ) :=
  x^330*y^330*z^330 / (x^(exponents c 0)*y^(exponents c 1)*z^(exponents c 2))

theorem character (c : Model) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : Fin c.m → Gp) :
    (minorMatrix c (fun t => diagonalState ![x,y,z] (h t))).det =
        c.factor x y z * (minorMatrix c h).det := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  rw [minorMatrix_diagonal_det c h _ hs]
  have hq (i : Fin 3) :
      (![x,y,z] : Fin 3 → ℝ) i ^ ((330:ℤ) - (exponents c i : ℤ)) =
        (![x,y,z] : Fin 3 → ℝ) i ^ (330:ℕ) / (![x,y,z] : Fin 3 → ℝ) i ^ exponents c i :=
    zpow_natCast_sub_natCast₀ (hs i) 330 (exponents c i)
  simp only [hq,Fin.prod_univ_three,div_mul_div_comm]
  rfl


#print axioms minorMatrix_diagonal_entries
#print axioms minorMatrix_weight_factor
#print axioms minorMatrix_diagonal_det
#print axioms character
end PaperII.WRChart
end

noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.WRChart
open PaperII.WVChart (inputIndex inputEquiv inputEquiv_apply diagonalState)
attribute [local irreducible] inputIndex inputEquiv literalRows modelStatesQ
def selected (c : Model) (a : MonomialIndex 8) := literalRows c (inputEquiv.symm a)

theorem selected_injective (c : Model) : Function.Injective (selected c) :=
  (literalRows_injective c).comp inputEquiv.symm.injective

theorem minor_map (c : Model) (h : Fin c.m → Gp) :
    LinearMap.det (FixedNetCoefficientStage.sampleMinor 8 c.m h (selected c)) =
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
    (h : Fin d → Gp) (rows : MonomialIndex 8 → Fin d × MonomialIndex 8)
    {Δ : ℝ} (hl : Δ ≤ |LinearMap.det (FixedNetCoefficientStage.sampleMinor 8 d h rows)|) :
    Minor 8 Δ (r:=r) (fun i => h (Fin.cast e i)) := by
  subst d
  exact ⟨rows,hl⟩

theorem minor_of_det (c : Model) (h : Fin c.m → Gp) {Δ : ℝ}
    (hl : Δ ≤ |(minorMatrix c h).det|) : Minor 8 Δ (asTuple c h) := by
  apply reindex_minor (arity c) h (selected c)
  rw [minor_map]
  exact hl

#print axioms selected_injective
#print axioms minor_map
#print axioms arity
#print axioms reindex_minor
#print axioms minor_of_det
end PaperII.WRChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.WVChart (diagonalState)
namespace PaperII.WRChart

def volume (c : Model) (h : Fin c.m → Gp) : ℝ := (minorMatrix c h).det

theorem volume_diag (c : Model) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : Fin c.m → Gp) :
    volume c (fun t => diagonalState ![x,y,z] (h t)) = c.factor x y z * volume c h :=
  by cases c <;> unfold volume <;> rw [character _ hx hy hz h]

theorem volume_minor (c : Model) (h : Fin c.m → Gp) {Δ : ℝ}
    (hl : Δ ≤ |volume c h|) : Minor 8 Δ (asTuple c h) := minor_of_det c h hl
#print axioms volume_diag
#print axioms volume_minor
end PaperII.WRChart
end

/-! Use a common determinant loss for the small three-state cubic
constant and the larger four-state constants. At Pa only the z-mixing
terms require the stronger bound. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.WVChart (diagonalState RightMove common_left_minor moved_gram)
namespace PaperII.WRChart

def Close : (c : Model) → ℝ → ℝ → (Fin c.m → Gp) → Prop
  | .Mf, δ, _, h =>
      (∀ t, |h t 0 - modelStates .Mf t 0| ≤ δ) ∧
      (∀ t, |h t 5 - modelStates .Mf t 5| ≤ δ)
  | .Pf, δ, B, h =>
      (∀ t, |h t 0| ≤ δ^2/B) ∧
      (∀ t, |h t 1 - modelStates .Pf t 1| ≤ δ) ∧
      (∀ t, |h t 2 - modelStates .Pf t 2| ≤ δ) ∧
      (∀ t, |h t 3| ≤ B) ∧ (∀ t, |h t 4| ≤ B) ∧
      (∀ t, |h t 5 - modelStates .Pf t 5| ≤ δ)
  | .Pa, ε, B, h => ∀ t, |h t 0 - 2*(t.val:ℝ)| ≤ ε ∧ |h t 1| ≤ ε^2/B ∧
      |h t 2 - (t.val:ℝ)^2| ≤ ε ∧ |h t 3| ≤ ε^2/B ∧ |h t 4 - (t.val:ℝ)| ≤ ε ∧ |h t 5| ≤ B
  | m, ε, _, h => ∀ t i, |h t i - modelStates m t i| ≤ ε

def Margin (c : Model) (k : ℕ) :=
  ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin c.m → Gp,
    Close c (P^k)⁻¹ B h → expected c / 2 ≤ |(minorMatrix c h).det|

variable {x y z : ℝ}

theorem factorPa (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    |Model.factor .Pa x y z| = |x|^200*|y|^188 := by
  have he : Model.factor .Pa x y z = x^200*y^188 := by
    change x^330*y^330*z^330 / (x^130*y^142*z^330) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorCe (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    |Model.factor .Ce x y z| = |x|^255*|y|^94/|z|^94 := by
  have he : Model.factor .Ce x y z = x^255*y^94/z^94 := by
    change x^330*y^330*z^330 / (x^75*y^236*z^424) = _
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_pow,abs_pow,abs_pow]

theorem half_model (c : Model) : 1 ≤ 2^2600 * (expected c / 2) := by
  exact Finite78.half_loss 8 c.idx (by decide) (model_ok c)

def signedNodes (c : Model) (x y z : ℝ) (h : Fin c.m → Gp) (l : Gp) : Tuple (c.m-1) :=
  fun i => originalUpperAffineComp l
    (asTuple c (fun t => diagonalState ![x,y,z] (h t)) i)

def Signed (c : Model) (k a : ℕ) (P Δ : ℝ) (p : Tuple (c.m-1)) :=
  ∃ (x y z B : ℝ) (h : Fin c.m → Gp) (l : Gp),
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ 0 < B ∧ Close c (P^k)⁻¹ B h ∧
    Δ*2^2600 ≤ |c.factor x y z| ∧ ∀ i, RightMove (P^a) (p i) (signedNodes c x y z h l i)

#print axioms factorPa
#print axioms factorCe
#print axioms half_model
end PaperII.WRChart
end
