import PaperILean.StrongAtlasFiniteJetCoordinates
import PaperILean.StrongAtlasActualRootRecurrence
import PaperILean.StrongAtlasActualJetPolynomial
import PaperILean.PublishedRawFormulaConditioning

noncomputable section

namespace PaperI.StrongAtlas

open Set Filter MvPolynomial FirstOrder
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotient (constantRow)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev AtlasSeed (D : ℕ) := Fin 2 × TangentExponent (2*D)
abbrev AtlasFiberTargetRows (D : ℕ) (w : Bool) :=
  StrongAtlasFixedQuotientAlgebra.Complement (SelectedRow w D) (constantRow w D)
abbrev AtlasFiberBase (D : ℕ) (w : Bool) := AtlasSeed D ⊕ AtlasFiberTargetRows D w
abbrev AtlasFiberPoint (D : ℕ) := FullIndex D ⊕ TangentExponent (2*D)

def atlasFiber_phase (D : ℕ) (x : AtlasFiberPoint D → ℝ) : FullCoefficients D :=
  fun i => x (.inl i)

def atlasFiber_graph (D : ℕ) (x : AtlasFiberPoint D → ℝ) : BiPoly :=
  tangentJetPolynomial (2*D) (fun a => x (.inr a))

def atlasFiber_seed (D : ℕ) (s : AtlasSeed D → ℝ) (i : Fin 2) : BiPoly :=
  tangentJetPolynomial (2*D) (fun a => s (i,a))

def atlasFiber_coordinates (D : ℕ) (s : AtlasSeed D → ℝ) (x : AtlasFiberPoint D → ℝ) :
    Fin 3 → BiPoly := ![atlasFiber_graph D x,atlasFiber_seed D s 0,atlasFiber_seed D s 1]

attribute [local irreducible] substitutedRestriction

def atlasFiber_readout (D : ℕ) (w : Bool) (s : AtlasSeed D → ℝ) (x : AtlasFiberPoint D → ℝ)
    (row : SelectedRow w D) : ℝ :=
  if row.val.1 = 1 then coeff (exponentOf row) (atlasFiber_graph D x)
  else coeff (exponentOf row)
    (substitutedRestriction D (atlasFiber_coordinates D s x) row.val.1 (atlasFiber_phase D x))

def atlasFiberRelation (D : ℕ) (w : Bool) :
    Set ((AtlasFiberBase D w ⊕ AtlasFiberPoint D) → ℝ) :=
  {v |
    let s := fun a : AtlasSeed D => v (.inl (.inl a))
    let x := fun a : AtlasFiberPoint D => v (.inr a)
    atlasFiber_phase D x (zeroIndex D) = 0 ∧
      (∀ e : TangentExponent (2*D),
        coeff e.val (substitutedRestriction D (atlasFiber_coordinates D s x) 1 (atlasFiber_phase D x)) = 0) ∧
      ∀ row : AtlasFiberTargetRows D w, atlasFiber_readout D w s x row.val = v (.inl (.inr row))}

private abbrev FiberVar (D : ℕ) (w : Bool) := AtlasFiberBase D w ⊕ AtlasFiberPoint D

private def atlasFiber_symbolicPhase (D : ℕ) (w : Bool) :
    MvPolynomial (Fin 3) (MvPolynomial (FiberVar D w) ℝ) :=
  rootJetParametricPolynomial
    (fun i : FullIndex D => Finsupp.equivFunOnFinite.symm i.val)
    (fun i => .inr (.inl i))

private def atlasFiber_symbolicCoordinates (D : ℕ) (w : Bool) :
    Fin 3 → MvPolynomial (Fin 2) (MvPolynomial (FiberVar D w) ℝ) :=
  ![rootJetParametricPolynomial (fun e : TangentExponent (2*D) => e.val)
      (fun e => .inr (.inr e)),
    rootJetParametricPolynomial (fun e : TangentExponent (2*D) => e.val)
      (fun e => .inl (.inl (0,e))),
    rootJetParametricPolynomial (fun e : TangentExponent (2*D) => e.val)
      (fun e => .inl (.inl (1,e)))]

attribute [local irreducible] atlasFiber_symbolicPhase

private theorem atlasFiber_symbolicPhase_specializes (D : ℕ) (w : Bool)
    (v : FiberVar D w → ℝ) :
    map (eval v) (atlasFiber_symbolicPhase D w) =
      (IteratedNormalFiltrationBasis.fullPolynomial D
        (atlasFiber_phase D (fun a => v (.inr a)))).val := by
  unfold atlasFiber_symbolicPhase atlasFiber_phase
  apply specialize_fullPolynomial_parameters

private theorem atlasFiber_symbolicCoordinates_specialize (D : ℕ) (w : Bool)
    (v : FiberVar D w → ℝ) (i : Fin 3) :
    map (eval v) (atlasFiber_symbolicCoordinates D w i) =
      atlasFiber_coordinates D (fun a => v (.inl (.inl a))) (fun a => v (.inr a)) i := by
  unfold atlasFiber_symbolicCoordinates atlasFiber_coordinates
  fin_cases i
  · unfold atlasFiber_graph
    apply specialize_tangentJetPolynomial_parameters
  · unfold atlasFiber_seed
    apply specialize_tangentJetPolynomial_parameters
  · unfold atlasFiber_seed
    apply specialize_tangentJetPolynomial_parameters

private theorem atlasFiber_symbolic_restriction (D : ℕ) (w : Bool)
    (v : FiberVar D w → ℝ) (r : ℕ) (e : Fin 2 →₀ ℕ) :
    eval v (coeff e (aeval (atlasFiber_symbolicCoordinates D w)
      (((pderiv (0 : Fin 3))^[r]) (atlasFiber_symbolicPhase D w)))) =
    coeff e (substitutedRestriction D
      (atlasFiber_coordinates D (fun a => v (.inl (.inl a))) (fun a => v (.inr a)))
      r (atlasFiber_phase D (fun a => v (.inr a)))) := by
  rw [eval_graph_jet_normal_coefficient,atlasFiber_symbolicPhase_specializes]
  simp_rw [atlasFiber_symbolicCoordinates_specialize]
  unfold substitutedRestriction NormalFiltrationAction.normalDerivative
  rfl

private theorem atlasFiber_symbolic_graph_coeff (D : ℕ) (w : Bool)
    (v : FiberVar D w → ℝ) (e : Fin 2 →₀ ℕ) :
    eval v (coeff e (atlasFiber_symbolicCoordinates D w 0)) =
      coeff e (atlasFiber_graph D (fun a => v (.inr a))) := by
  rw [← MvPolynomial.coeff_map,atlasFiber_symbolicCoordinates_specialize]
  rfl

theorem atlasFiberRelation_definable (D : ℕ) (w : Bool) :
    (Set.univ : Set ℝ).Definable Language.ring (atlasFiberRelation D w) := by
  classical
  have hF := realPolynomial_zero_definable (X (Sum.inr (Sum.inl (zeroIndex D))) :
    MvPolynomial (FiberVar D w) ℝ)
  have hRoot : ∀ e : TangentExponent (2*D), (Set.univ : Set ℝ).Definable Language.ring
      {v : FiberVar D w → ℝ | coeff e.val (substitutedRestriction D
        (atlasFiber_coordinates D (fun a => v (.inl (.inl a))) (fun a => v (.inr a))) 1
        (atlasFiber_phase D (fun a => v (.inr a)))) = 0} := by
    intro e
    simpa only [show pderiv (0 : Fin 3) (atlasFiber_symbolicPhase D w) =
      (((pderiv (0 : Fin 3))^[1]) (atlasFiber_symbolicPhase D w)) by simp,
      atlasFiber_symbolic_restriction] using
      realPolynomial_zero_definable (coeff e.val (aeval (atlasFiber_symbolicCoordinates D w)
        (pderiv (0 : Fin 3) (atlasFiber_symbolicPhase D w))))
  have hRead : ∀ row : AtlasFiberTargetRows D w, (Set.univ : Set ℝ).Definable Language.ring
      {v : FiberVar D w → ℝ | atlasFiber_readout D w (fun a => v (.inl (.inl a)))
        (fun a => v (.inr a)) row.val = v (.inl (.inr row))} := by
    intro row
    by_cases hr : row.val.val.1=1
    · convert realPolynomial_zero_definable
        (coeff (exponentOf row.val) (atlasFiber_symbolicCoordinates D w 0) -
          X (.inl (.inr row))) using 1
      ext v
      change atlasFiber_readout D w (fun a => v (.inl (.inl a)))
        (fun a => v (.inr a)) row.val = v (.inl (.inr row)) ↔ eval v (_ - X _) = 0
      rw [map_sub,eval_X,sub_eq_zero,atlasFiber_symbolic_graph_coeff,atlasFiber_readout,if_pos hr]
    · convert realPolynomial_zero_definable
        (coeff (exponentOf row.val) (aeval (atlasFiber_symbolicCoordinates D w)
            (((pderiv (0 : Fin 3))^[row.val.val.1]) (atlasFiber_symbolicPhase D w))) -
          X (.inl (.inr row))) using 1
      ext v
      change atlasFiber_readout D w (fun a => v (.inl (.inl a)))
        (fun a => v (.inr a)) row.val = v (.inl (.inr row)) ↔ eval v (_ - X _) = 0
      rw [map_sub,eval_X,sub_eq_zero,atlasFiber_symbolic_restriction,atlasFiber_readout,if_neg hr]
  simpa only [atlasFiberRelation,atlasFiber_phase,eval_X] using
    hF.inter ((realDefinable_finite_all hRoot).inter (realDefinable_finite_all hRead))

theorem atlasFiber_projection_iff (D : ℕ) (w : Bool) (s : AtlasSeed D → ℝ)
    (y : AtlasFiberTargetRows D w → ℝ) (x : AtlasFiberPoint D → ℝ) :
    x ∈ projectionFiber (atlasFiberRelation D w) (Sum.elim s y) ↔
      atlasFiber_phase D x (zeroIndex D) = 0 ∧
      (∀ e : TangentExponent (2*D),
        coeff e.val (substitutedRestriction D (atlasFiber_coordinates D s x) 1 (atlasFiber_phase D x)) = 0) ∧
      ∀ row : AtlasFiberTargetRows D w, atlasFiber_readout D w s x row.val = y row := Iff.rfl

end PaperI.StrongAtlas
