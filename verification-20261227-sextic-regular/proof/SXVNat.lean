import SXVSparse

/-! S1186–1361. Evaluate the recurrence for affine coefficients in the
natural numbers. Each variable carries a scale of six, including constant
terms. This covers all rational sample states on the printed grids. -/
namespace PaperII.SVChart
open PaperI

abbrev NTerm := ExponentTriple × ℕ
def down (a : NTerm) : RationalTerm := (a.1,(a.2:ℚ)/6)
def stepN : List NTerm → (ExponentTriple → ℕ) → ExponentTriple → ℕ
  | [], _, _ => 0
  | (f,a) :: p, q, e =>
      (if a = 0 then 0 else if tripleLE f e then a * q (subtractTriple e f) else 0) + stepN p q e

def treeN : List (List NTerm) → ExponentTriple → ℕ
  | [], e => if e = (0,0,0) then 1 else 0
  | p :: ps, e => stepN p (treeN ps) e

theorem stepN_eq (p : List NTerm) (q : ExponentTriple → ℕ)
    (r : ExponentTriple → ℚ) (n : ℕ) (h : ∀ a, (q a : ℚ) = 6^n * r a)
    (e : ExponentTriple) :
    (stepN p q e : ℚ) = 6^(n+1) * stepCoeff (p.map down) r e := by
  induction p with
  | nil => simp [stepN,stepCoeff]
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    by_cases ha : a = 0
    · simp [stepN,stepCoeff,down,ha,ih]
    by_cases hf : tripleLE f e
    · simp only [stepN,if_neg ha,if_pos hf,Nat.cast_add,Nat.cast_mul,h,ih,
        List.map_cons,down,stepCoeff,pow_succ]
      ring
    · simp [stepN,stepCoeff,down,ha,hf,ih]

theorem treeN_eq (ps : List (List NTerm)) (e : ExponentTriple) :
    (treeN ps e : ℚ) = 6^ps.length * treeCoeff (ps.map (List.map down)) e := by
  induction ps generalizing e with
  | nil => by_cases he : e = (0,0,0) <;> simp [treeN,treeCoeff,he]
  | cons p ps ih =>
    simp only [treeN,List.length_cons,List.map_cons,treeCoeff]
    exact stepN_eq _ _ _ _ ih e

def nFactors (g : Fin 6 → ℕ) (μ : MonomialIndex 6) : List (List NTerm) :=
  List.replicate (μ.val 0).val [((1,0,0),6),((0,1,0),g 0),((0,0,1),g 1),((0,0,0),g 2)] ++
    List.replicate (μ.val 1).val [((0,1,0),6),((0,0,1),g 3),((0,0,0),g 4)] ++
    List.replicate (μ.val 2).val [((0,0,1),6),((0,0,0),g 5)]

def unscale (g : Fin 6 → ℕ) : Fin 6 → ℚ := fun i => (g i : ℚ)/6

theorem nFactors_eq (g : Fin 6 → ℕ) (μ : MonomialIndex 6) :
    (nFactors g μ).map (List.map down) = factorLists (unscale g) μ := by
  norm_num [nFactors,factorLists,down,coordinateTerms,unscale]
  exact Or.inr rfl

def nEntry (g : Fin 6 → ℕ) (ν μ : MonomialIndex 6) : ℕ :=
  let fs := nFactors g μ
  6^(6-fs.length) * treeN fs (indexTriple ν)

theorem nEntry_eq (g : Fin 6 → ℕ) (ν : MonomialIndex 6) (j : Fin 83) :
    atZeroInt (nEntry g ν (inputIndex j)) = treeEntry (unscale g) ν (inputIndex j) := by
  have hl : (nFactors g (inputIndex j)).length ≤ 6 := by
    simp only [nFactors,List.length_append,List.length_replicate]
    exact (show ∀ i : Fin 83, ((inputIndex i).val 0).val + ((inputIndex i).val 1).val +
        ((inputIndex i).val 2).val ≤ 6 from by decide +kernel) j
  rw [atZeroInt,Int.cast_natCast]
  simp only [nEntry,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    treeN_eq,nFactors_eq,treeEntry]
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hl]
  ring

#print axioms stepN_eq
#print axioms treeN_eq
#print axioms nFactors_eq
#print axioms nEntry_eq


def nState (m : Model) (i : Fin (sampleCount m)) : Fin 6 → ℕ :=
  let t := i.val
  match m with
  | .L4 => ![6*t,3*t^2,0,6*t,0,0]
  | .Q3 => ![6*t,3*t^2,t^3,6*t,3*t^2,6*t]
  | .P4 => ![0,0,0,6*t,3*t^2,6*t]
  | .M5 => ![0,0,6*t,6*t,0,0]
  | .L5 => ![6*t,3*t^2,0,6*t,0,0]
  | .R4 => ![0,0,6*t,6*t,3*t^2,6*t]
  | .Q4 => ![6*t,3*t^2,t^3,6*t,3*t^2,6*t]

theorem nState_eq (m : Model) :
    ∀ i : Fin (sampleCount m), unscale (nState m i) = modelStatesQ m i := by
  cases m <;> decide +kernel

def nMatrix (m : Model) (i j : Fin 83) : ℤ :=
  nEntry (nState m (literalRows m i).1) (literalRows m i).2 (inputIndex j)

theorem nMatrix_eq (m : Model) (i j : Fin 83) :
    atZeroInt (nMatrix m i j) = treeMatrix m i j := by
  unfold nMatrix treeMatrix
  rw [nEntry_eq,nState_eq]

#print axioms nState_eq
#print axioms nMatrix_eq
end PaperII.SVChart
