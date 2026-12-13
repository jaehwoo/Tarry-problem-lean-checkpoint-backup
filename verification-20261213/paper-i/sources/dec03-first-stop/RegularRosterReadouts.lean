import IntrinsicArcExpressions
import JointOrbitLevel
import PaperILean.CylindricalFiniteGraphCover
import PaperILean.ScalarSemialgebraicFrontier108
import PaperILean.SignGraphPolynomialRelation
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open Set FirstOrder
noncomputable section
namespace PaperI.RegularArcExpressions
open RegularJointOrbit RegularSectionDifferential
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Polynomial readouts in all state and group coordinates, intrinsic body rates,
rational arithmetic and differentiation by the signed clock. -/
inductive RosterExpr (k : ℕ) where
  | poly (P : JointPoly k)
  | rate (j : Fin 6)
  | add (w v : RosterExpr k)
  | sub (w v : RosterExpr k)
  | mul (w v : RosterExpr k)
  | quot (w v : RosterExpr k)
  | intrinsic (w : RosterExpr k)

abbrev SheetInput (k : ℕ) := Input (AugmentedCoordinateIndex k)

def RosterExpr.eval {k : ℕ} (g : SheetInput k → Fin 6 → ℝ) (j : Fin 6) :
    RosterExpr k → SheetInput k → ℝ
  | .poly P, x => MvPolynomial.eval (Sum.elim (x ∘ Sum.inl) (g x)) P
  | .rate i, x => bodyRate g i x / bodyRate g j x
  | .add w v, x => w.eval g j x + v.eval g j x
  | .sub w v, x => w.eval g j x - v.eval g j x
  | .mul w v, x => w.eval g j x * v.eval g j x
  | .quot w v, x => w.eval g j x / v.eval g j x
  | .intrinsic w, x => ordinaryD (w.eval g j) x / bodyRate g j x

/-- Each syntactic division and clock differentiation retains its nonzero
denominator guard. The underlying sheet is restricted separately. -/
def RosterExpr.legal {k : ℕ} (g : SheetInput k → Fin 6 → ℝ) (j : Fin 6) :
    RosterExpr k → SheetInput k → Prop
  | .poly _, _ => True
  | .rate _, x => bodyRate g j x ≠ 0
  | .add w v, x | .sub w v, x | .mul w v, x => w.legal g j x ∧ v.legal g j x
  | .quot w v, x => w.legal g j x ∧ v.legal g j x ∧ v.eval g j x ≠ 0
  | .intrinsic w, x => w.legal g j x ∧ bodyRate g j x ≠ 0

/-- The polynomial atom includes every actual augmented output of the
pullback, retaining the initial state as an input. -/
theorem eval_actual_output {k : ℕ} (g : SheetInput k → Fin 6 → ℝ) (j : Fin 6)
    (i : AugmentedCoordinateIndex k) (x : SheetInput k) :
    (RosterExpr.poly (jointOutputPoly i)).eval g j x =
      augmentedStateCoordinates k (augmentedPullback ((augmentedStateCoordinates k).symm (x ∘ Sum.inl)) (g x)) i :=
  eval_jointOutputPoly _ _ _

/-- Joint definability for a finite expression and for its exact legal
subdomain. All choices in the expression precede the coefficient parameter. -/
theorem RosterExpr.definable {k : ℕ} {U : Set (SheetInput k)} {g : SheetInput k → Fin 6 → ℝ}
    (hopen : ∀ p, IsOpen (scalarProjectionFiber U p))
    (hg : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph U g))
    (j : Fin 6) (e : RosterExpr k) :
    CADScalarDefinable U (e.eval g j) ∧
    (univ : Set ℝ).Definable Language.ring {x | x ∈ U ∧ e.legal g j x} := by
  have hU := selectedFunctionGraph_domain_definable _ _ hg
  have hb := bodyRate_definable hopen hg
  have hcomb {w v : RosterExpr k}
      (hw : (univ : Set ℝ).Definable Language.ring {x | x ∈ U ∧ w.legal g j x})
      (hv : (univ : Set ℝ).Definable Language.ring {x | x ∈ U ∧ v.legal g j x}) :
      (univ : Set ℝ).Definable Language.ring {x | x ∈ U ∧ w.legal g j x ∧ v.legal g j x} := by
    convert hw.inter hv using 1
    ext x
    simp only [mem_inter_iff, mem_setOf_eq]
    tauto
  induction e with
  | poly P =>
    have hstate := coordinateSectionGraph_definable hU (Sum.inl : AugmentedCoordinateIndex k → AugmentedCoordinateIndex k ⊕ Unit)
    have hpair := cad_selectedGraph_pair hstate hg
    have hp := cad_selectedGraph_polynomial Set.definable_univ (fun _ : Unit => P)
    refine ⟨cad_selectedGraph_comp hpair hp (fun _ _ => mem_univ _), ?_⟩
    simpa only [RosterExpr.legal, and_true, setOf_mem_eq] using hU
  | rate i => exact ⟨(hb i).div (hb j),nonzero_domain_definable (hb j)⟩
  | add w v hw hv => exact ⟨hw.1.add hv.1, hcomb hw.2 hv.2⟩
  | sub w v hw hv => exact ⟨hw.1.sub hv.1, hcomb hw.2 hv.2⟩
  | mul w v hw hv => exact ⟨hw.1.mul hv.1, hcomb hw.2 hv.2⟩
  | quot w v hw hv =>
    refine ⟨hw.1.div hv.1, ?_⟩
    convert (hcomb hw.2 hv.2).inter (nonzero_domain_definable hv.1) using 1
    ext x
    simp only [RosterExpr.legal, mem_inter_iff, mem_setOf_eq]
    tauto
  | intrinsic w hw =>
    refine ⟨(ordinaryD_definable hopen hw.1).div (hb j), ?_⟩
    convert hw.2.inter (nonzero_domain_definable (hb j)) using 1
    ext x
    simp only [RosterExpr.legal, mem_inter_iff, mem_setOf_eq]
    tauto

/-- The joint signed-value/domain predicate on which e is actually defined.
Choose T to be a positive, zero, negative, or threshold test. -/
theorem RosterExpr.valueLocus_definable {k : ℕ} {U : Set (SheetInput k)}
    {g : SheetInput k → Fin 6 → ℝ} (hopen : ∀ p, IsOpen (scalarProjectionFiber U p))
    (hg : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph U g))
    (j : Fin 6) (e : RosterExpr k) (T : Set ℝ)
    (hT : (univ : Set ℝ).Definable Language.ring {y : Unit → ℝ | y () ∈ T}) :
    (univ : Set ℝ).Definable Language.ring {x | (x ∈ U ∧ e.legal g j x) ∧ e.eval g j x ∈ T} := by
  obtain ⟨hval,hdom⟩ := e.definable hopen hg j
  have hgraph := cad_selectedGraph_restrict (fun _ hx => hx.1) _ hdom hval
  have h := realDefinable_exists (hgraph.inter (hT.preimage_comp Sum.inr))
  convert h using 1
  ext x
  change ((_ ∧ _) ∧ _ ∈ T) ↔ ∃ y : Unit → ℝ, ((_ ∧ _) ∧ (fun _ : Unit => e.eval g j x) = y) ∧ y () ∈ T
  constructor
  · rintro ⟨hu,ht⟩
    exact ⟨_,⟨hu,rfl⟩,ht⟩
  · rintro ⟨_,⟨hu,rfl⟩,ht⟩
    exact ⟨hu,ht⟩

private theorem analytic_bodyRate {ρ : Type} (g : Input ρ → Fin 6 → ℝ)
    (p : ρ → ℝ) (s : ℝ) (hg : AnalyticAt ℝ (fun t => g (pack p t)) s) (j : Fin 6) :
    AnalyticAt ℝ (fun t => bodyRate g j (pack p t)) s := by
  have h (i : Fin 6) := analyticAt_pi_iff.mp hg i
  have hd (i : Fin 6) := (h i).deriv
  fin_cases j
  · exact hd 0
  · exact (hd 1).sub ((h 0).mul (hd 3))
  · exact ((hd 2).sub ((h 0).mul (hd 4))).add ((((h 0).mul (h 3)).sub (h 1)).mul (hd 5))
  · exact hd 3
  · exact (hd 4).sub ((h 3).mul (hd 5))
  · exact hd 5

/-- On a genuine analytic sheet every legal expression is analytic, so
the formal derivatives at legal points are genuine derivatives there. -/
theorem RosterExpr.analyticAt {k : ℕ} (g : SheetInput k → Fin 6 → ℝ) (p : AugmentedCoordinateIndex k → ℝ)
    (s : ℝ) (hg : AnalyticAt ℝ (fun t => g (pack p t)) s) (j : Fin 6) (e : RosterExpr k)
    (he : e.legal g j (pack p s)) :
    AnalyticAt ℝ (fun t => e.eval g j (pack p t)) s := by
  have hb := analytic_bodyRate g p s hg
  induction e with
  | poly P =>
    clear he
    change AnalyticAt ℝ (fun t => MvPolynomial.eval (Sum.elim p (g (pack p t))) P) s
    induction P using MvPolynomial.induction_on with
    | C a => simpa using (analyticAt_const (v := a) (x := s) (𝕜 := ℝ))
    | add P Q hP hQ => simpa only [map_add] using hP.add hQ
    | mul_X P i hP =>
      have hi : AnalyticAt ℝ (fun t => Sum.elim p (g (pack p t)) i) s := by
        rcases i with i | i
        · exact analyticAt_const
        · exact analyticAt_pi_iff.mp hg i
      simpa only [map_mul, MvPolynomial.eval_X] using hP.mul hi
  | rate i => exact (hb i).div (hb j) he
  | add w v hw hv => exact (hw he.1).add (hv he.2)
  | sub w v hw hv => exact (hw he.1).sub (hv he.2)
  | mul w v hw hv => exact (hw he.1).mul (hv he.2)
  | quot w v hw hv => exact (hw he.1).div (hv he.2.1) he.2.2
  | intrinsic w hw => exact (hw he.1).deriv.div (hb j) he.2

/-- Exact fiber-interior of a sheet domain. Isolated points and boundaries are
owned separately by the point-piece rule. -/
def fiberInterior {ρ : Type} (U : Set (Input ρ)) := U \ scalarFrontierRelation U

theorem fiberInterior_fiber {ρ : Type} (U : Set (Input ρ)) (p : ρ → ℝ) :
    scalarProjectionFiber (fiberInterior U) p = interior (scalarProjectionFiber U p) := by
  rw [← self_diff_frontier]
  rfl

private theorem fiberInterior_graph {ρ : Type} [Finite ρ] {U : Set (Input ρ)} {g : Input ρ → Fin 6 → ℝ}
    (hg : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph U g)) :
    (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph (fiberInterior U) g) := by
  have hU := selectedFunctionGraph_domain_definable _ _ hg
  exact cad_selectedGraph_restrict (fun _ hx => hx.1) g (hU.sdiff (scalarFrontierRelation_definable hU)) hg

def sheetRosterDomain {k : ℕ} {P : Set (SheetInput k)} {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k) : Set (SheetInput k) :=
  {x | x ∈ fiberInterior (C.domain i) ∧ e.legal (C.sectionMap i) j x}

/-- The actual section of the finite cover supplies the whole expression graph
and its exact geometric domain, including nonzero guards. -/
theorem sheet_roster_graph {k : ℕ} {P : Set (SheetInput k)} {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k) :
    CADScalarDefinable (sheetRosterDomain C i j e) (e.eval (C.sectionMap i) j) := by
  have hg := fiberInterior_graph (hasPolynomialSignDescription_definable (C.graph_sign i))
  have hi (p : AugmentedCoordinateIndex k → ℝ) : IsOpen (scalarProjectionFiber (fiberInterior (C.domain i)) p) := by
    rw [fiberInterior_fiber]
    exact isOpen_interior
  obtain ⟨hval,hdom⟩ := e.definable hi hg j
  exact cad_selectedGraph_restrict (fun _ hx => hx.1) _ hdom hval

theorem sheet_roster_locus {k : ℕ} {P : Set (SheetInput k)} {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k)
    (T : Set ℝ) (hT : (univ : Set ℝ).Definable Language.ring {y : Unit → ℝ | y () ∈ T}) :
    (univ : Set ℝ).Definable Language.ring {x | x ∈ sheetRosterDomain C i j e ∧ e.eval (C.sectionMap i) j x ∈ T} := by
  apply e.valueLocus_definable _ (fiberInterior_graph (hasPolynomialSignDescription_definable (C.graph_sign i))) j T hT
  intro p
  rw [fiberInterior_fiber]
  exact isOpen_interior

private theorem cad_abs_graph : CADScalarDefinable (univ : Set (Unit → ℝ)) (fun x => |x ()|) := by
  let X := MvPolynomial.X (Sum.inl () : Unit ⊕ Unit) (R := ℝ)
  let Y := MvPolynomial.X (Sum.inr () : Unit ⊕ Unit) (R := ℝ)
  have h := (realPolynomial_zero_definable (Y^2-X^2)).inter (realPolynomial_le_definable 0 Y)
  convert h using 1
  ext v
  simp only [selectedFunctionGraph,mem_setOf_eq,mem_univ,true_and,funext_iff,mem_inter_iff,
    X,Y,map_pow,map_sub,map_zero,MvPolynomial.eval_X,sub_eq_zero]
  change (∀ _ : Unit, |v (Sum.inl ())| = v (Sum.inr ())) ↔ _
  rw [forall_const]
  constructor
  · rintro h
    simp [← h, sq_abs]
  · rintro ⟨he,hn⟩
    exact (sq_eq_sq₀ (abs_nonneg _) hn).mp ((sq_abs _).trans he.symm)

/-- Magnitude in the parameter/(time,value) order used to construct the
nonzero specialized polynomial relation for the I1430 root cuts. -/
def sheetMagnitudeGraph {k : ℕ} {P : Set (SheetInput k)} {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k) :
    Set ((AugmentedCoordinateIndex k ⊕ (Unit ⊕ Unit)) → ℝ) :=
  (fun v => v ∘ Equiv.sumAssoc (AugmentedCoordinateIndex k) Unit Unit) ⁻¹'
    selectedFunctionGraph (sheetRosterDomain C i j e) (fun x (_ : Unit) => |e.eval (C.sectionMap i) j x|)

theorem sheetMagnitudeGraph_definable {k : ℕ} {P : Set (SheetInput k)} {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k) :
    (univ : Set ℝ).Definable Language.ring (sheetMagnitudeGraph C i j e) :=
  (cad_selectedGraph_comp (sheet_roster_graph C i j e) cad_abs_graph (fun _ _ => mem_univ _)).preimage_comp _

theorem sheetMagnitudeGraph_mem {k : ℕ} {P : Set (SheetInput k)} {R : Set (((AugmentedCoordinateIndex k ⊕ Unit) ⊕ Fin 6) → ℝ)}
    (C : CylindricalFiniteGraphCover 6 P R) (i : Fin C.count) (j : Fin 6) (e : RosterExpr k)
    (p : AugmentedCoordinateIndex k → ℝ) (s y : ℝ) :
    Sum.elim p (polynomialGraphCoordinates (fun _ : Unit => s) y) ∈ sheetMagnitudeGraph C i j e ↔
      pack p s ∈ sheetRosterDomain C i j e ∧ |e.eval (C.sectionMap i) j (pack p s)| = y := by
  let v := Sum.elim p (polynomialGraphCoordinates (fun _ : Unit => s) y)
  have hx : (fun i => v (Equiv.sumAssoc _ _ _ (Sum.inl i))) = pack p s := by
    funext i
    rcases i with i | ⟨⟩ <;> rfl
  change ((fun i => v (Equiv.sumAssoc _ _ _ (Sum.inl i))) ∈ _ ∧
    (fun _ : Unit => |e.eval (C.sectionMap i) j (fun i => v (Equiv.sumAssoc _ _ _ (Sum.inl i)))|) =
    (fun _ : Unit => y)) ↔ _
  rw [hx]
  simp only [funext_iff,forall_const]

#print axioms sheetMagnitudeGraph_definable
#print axioms sheetMagnitudeGraph_mem
#print axioms fiberInterior_fiber
#print axioms sheet_roster_graph
#print axioms sheet_roster_locus
#print axioms eval_actual_output
#print axioms RosterExpr.definable
#print axioms RosterExpr.valueLocus_definable
#print axioms RosterExpr.analyticAt

end PaperI.RegularArcExpressions
