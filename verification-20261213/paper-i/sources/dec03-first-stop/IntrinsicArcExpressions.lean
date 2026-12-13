import PaperILean.CylindricalRationalGraphs
import PaperILean.GraphDerivativeLoci
import PaperILean.SingleValuedGraphDomain
import RegularBodyClock

open Set Filter FirstOrder
open scoped Topology
noncomputable section
namespace PaperI.RegularArcExpressions
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev Input (ρ : Type) := (ρ ⊕ Unit) → ℝ
def pack {ρ : Type} (p : ρ → ℝ) (s : ℝ) : Input ρ := Sum.elim p (fun _ => s)

theorem repack {ρ : Type} (x : Input ρ) : pack (x ∘ Sum.inl) (x (Sum.inr ())) = x := by
  funext i
  rcases i with i | ⟨⟩ <;> rfl

def ordinaryD {ρ : Type} (w : Input ρ → ℝ) (x : Input ρ) : ℝ :=
  deriv (fun s => w (pack (x ∘ Sum.inl) s)) (x (Sum.inr ()))

/-- Put the exact graph of w on its active domain in the parameter/time/value
coordinate order of the saved epsilon-delta derivative relation. -/
def asScalarGraph {ρ : Type} (U : Set (Input ρ)) (w : Input ρ → ℝ) :
    Set ((ρ ⊕ Fin 2) → ℝ) :=
  {v | let x := pack (v ∘ Sum.inl) (v (Sum.inr 0)); x ∈ U ∧ v (Sum.inr 1) = w x}

theorem asScalarGraph_definable {ρ : Type} {U : Set (Input ρ)} {w : Input ρ → ℝ}
    (hw : CADScalarDefinable U w) : (univ : Set ℝ).Definable Language.ring (asScalarGraph U w) := by
  let e : (ρ ⊕ Unit) ⊕ Unit → ρ ⊕ Fin 2 := Sum.elim (Sum.elim Sum.inl (fun _ => Sum.inr 0)) (fun _ => Sum.inr 1)
  convert hw.preimage_comp e using 1
  ext v
  change (_ ∧ _ = _) ↔ _ ∧ (fun _ : Unit => _) = (fun _ => _)
  have he : (fun i => (v ∘ e) (Sum.inl i)) = pack (v ∘ Sum.inl) (v (Sum.inr 0)) := by
    funext i
    rcases i with i | ⟨⟩ <;> rfl
  rw [he]
  apply and_congr_right
  intro _
  exact ⟨fun h => funext (fun u => by cases u; exact h.symm), fun h => (congrFun h ()).symm⟩

/-- Joint definability of the actual ordinary derivative from the input graph
alone on an open-fiber domain. The completion at a nondifferentiability point is
Lean's total derivative value zero. -/
theorem ordinaryD_definable {ρ : Type} [Finite ρ] {U : Set (Input ρ)} {w : Input ρ → ℝ}
    (hopen : ∀ p, IsOpen (scalarProjectionFiber U p)) (hw : CADScalarDefinable U w) :
    CADScalarDefinable U (ordinaryD w) := by
  let G := asScalarGraph U w
  let R := scalarGraphAsUnit (graphDerivativeRelation G)
  have hR := scalarGraphAsUnit_definable (graphDerivativeRelation_definable (asScalarGraph_definable hw))
  change (univ : Set ℝ).Definable Language.ring R at hR
  have hdom := realDefinable_exists hR
  change (univ : Set ℝ).Definable Language.ring (projectionDomain R) at hdom
  have hU := selectedFunctionGraph_domain_definable _ _ hw
  have hzero := realPolynomial_zero_definable (MvPolynomial.X (Sum.inr () : (ρ ⊕ Unit) ⊕ Unit))
  have hsel := (hU.preimage_comp Sum.inl).inter (hR.union ((hdom.compl.preimage_comp Sum.inl).inter hzero))
  have hlocal (x : Input ρ) (hx : x ∈ U) :
      ∀ᶠ t in 𝓝 (x (Sum.inr ())), ∀ y : ℝ,
        Sum.elim (x ∘ Sum.inl) ![t,y] ∈ G ↔ y = w (pack (x ∘ Sum.inl) t) := by
    have ht : x (Sum.inr ()) ∈ scalarProjectionFiber U (x ∘ Sum.inl) := by
      change pack (x ∘ Sum.inl) (x (Sum.inr ())) ∈ U
      rwa [repack]
    filter_upwards [(hopen _).mem_nhds ht] with t hu
    intro y
    exact and_iff_right hu
  have hder (x : Input ρ) (hx : x ∈ U) (m : ℝ) :
      Sum.elim x (fun _ : Unit => m) ∈ R ↔
        HasDerivAt (fun s => w (pack (x ∘ Sum.inl) s)) m (x (Sum.inr ())) :=
    graphDerivativeRelation_realize_iff_of_local_graph G (x ∘ Sum.inl) _ _ m (hlocal x hx)
  convert hsel using 1
  ext v
  let x : Input ρ := v ∘ Sum.inl
  let m := v (Sum.inr ())
  have he : Sum.elim x (fun _ : Unit => m) = v := by
    funext j
    rcases j with j | ⟨⟩ <;> rfl
  change (x ∈ U ∧ (fun _ : Unit => ordinaryD w x) = v ∘ Sum.inr) ↔
    x ∈ U ∧ (v ∈ R ∨ (x ∉ projectionDomain R ∧ MvPolynomial.eval v _ = 0))
  rw [MvPolynomial.eval_X]
  apply and_congr_right
  intro hx
  rw [← he, hder x hx m]
  change ((fun _ : Unit => ordinaryD w x) = (fun _ => m)) ↔ _
  simp only [funext_iff, forall_const]
  let f := fun s => w (pack (x ∘ Sum.inl) s)
  let s := x (Sum.inr ())
  have hg : x ∈ projectionDomain R ↔ DifferentiableAt ℝ f s := by
    constructor
    · rintro ⟨y,hy⟩
      have hy' : (fun _ : Unit => y ()) = y := by ext u; cases u; rfl
      exact ((hder x hx (y ())).mp (hy' ▸ hy)).differentiableAt
    · intro hd
      exact ⟨fun _ => deriv f s, (hder x hx _).mpr hd.hasDerivAt⟩
  change deriv f s = m ↔ HasDerivAt f m s ∨ (x ∉ projectionDomain R ∧ m = 0)
  rw [hg]
  by_cases hd : DifferentiableAt ℝ f s
  · simp only [hd, not_true_eq_false, false_and, or_false]
    exact ⟨fun h => h ▸ hd.hasDerivAt, fun h => h.deriv⟩
  · rw [deriv_zero_of_not_differentiableAt hd]
    simp only [hd, not_false_eq_true, true_and]
    exact ⟨fun h => Or.inr h.symm, fun h => h.elim (fun d => (hd d.differentiableAt).elim) Eq.symm⟩

/-- Ordinary body components of the actual sheet (all six generator indices). -/
def bodyRate {ρ : Type} (g : Input ρ → Fin 6 → ℝ) (j : Fin 6) (x : Input ρ) : ℝ :=
  originalAffineBodyCoordinates (g x) (fun i => ordinaryD (fun z => g z i) x) j

theorem bodyRate_definable {ρ : Type} [Finite ρ] {U : Set (Input ρ)} {g : Input ρ → Fin 6 → ℝ}
    (hopen : ∀ p, IsOpen (scalarProjectionFiber U p))
    (hg : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph U g)) (j : Fin 6) :
    CADScalarDefinable U (bodyRate g j) := by
  have hc (i : Fin 6) : CADScalarDefinable U (fun x => g x i) :=
    cad_selectedGraph_coordinates hg (fun _ : Unit => i)
  have hd (i : Fin 6) := ordinaryD_definable hopen (hc i)
  fin_cases j
  · exact hd 0
  · exact (hd 1).sub ((hc 0).mul (hd 3))
  · exact ((hd 2).sub ((hc 0).mul (hd 4))).add ((((hc 0).mul (hc 3)).sub (hc 1)).mul (hd 5))
  · exact hd 3
  · exact (hd 4).sub ((hc 3).mul (hd 5))
  · exact hd 5

/-- The denominator defining the intrinsic derivative agrees with the project's
body coefficient of the actual tangent, for each of the six generator indices. -/
theorem bodyRate_eq {ρ : Type} (g : Input ρ → Fin 6 → ℝ) (p : ρ → ℝ) (s : ℝ)
    (v : Fin 6 → ℝ) (hv : HasDerivAt (fun t => g (pack p t)) v s) (j : Fin 6) :
    bodyRate g j (pack p s) = originalAffineBodyCoordinates (g (pack p s)) v j := by
  have he : (fun i => ordinaryD (fun z => g z i) (pack p s)) = v :=
    funext (fun i => (hasDerivAt_pi.mp hv i).deriv)
  exact congrArg (fun w => originalAffineBodyCoordinates (g (pack p s)) w j) he

/-- Finite intrinsic differentiation with the clock oriented by dt = λ ds. -/
def intrinsicIterate {ρ : Type} (vel w : Input ρ → ℝ) : ℕ → Input ρ → ℝ
  | 0 => w
  | n+1 => fun x => ordinaryD (intrinsicIterate vel w n) x / vel x

theorem intrinsicIterate_definable {ρ : Type} [Finite ρ] {U : Set (Input ρ)}
    (hopen : ∀ p, IsOpen (scalarProjectionFiber U p)) {vel w : Input ρ → ℝ}
    (hvel : CADScalarDefinable U vel) (hw : CADScalarDefinable U w) (n : ℕ) :
    CADScalarDefinable U (intrinsicIterate vel w n) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact (ordinaryD_definable hopen ih).div hvel

/-- On a regular sheet the omitted body component is the denominator. Any
fixed order and any jointly definable input yield a joint definable graph. -/
theorem omitted_clock_iterates_definable {ρ : Type} [Finite ρ] {U : Set (Input ρ)}
    {g : Input ρ → Fin 6 → ℝ} (hopen : ∀ p, IsOpen (scalarProjectionFiber U p))
    (hg : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph U g))
    (j : Fin 6) {w : Input ρ → ℝ} (hw : CADScalarDefinable U w) (n : ℕ) :
    CADScalarDefinable U (intrinsicIterate (bodyRate g j) w n) :=
  intrinsicIterate_definable hopen (bodyRate_definable hopen hg j) hw n

/-- The exact subdomain of a selected scalar graph on which division is
geometrically defined; no value at a pole is admitted as a quotient. -/
theorem nonzero_domain_definable {α : Type} [Finite α] {U : Set (α → ℝ)}
    {v : (α → ℝ) → ℝ} (hv : CADScalarDefinable U v) :
    (univ : Set ℝ).Definable Language.ring {x | x ∈ U ∧ v x ≠ 0} := by
  have hz := realPolynomial_zero_definable (MvPolynomial.X (Sum.inr () : α ⊕ Unit))
  have he := realDefinable_exists (hv.inter hz.compl)
  convert he using 1
  ext x
  change (x ∈ U ∧ v x ≠ 0) ↔ ∃ y : Unit → ℝ,
    (x ∈ U ∧ (fun _ : Unit => v x) = y) ∧ _ ≠ _
  simp only [MvPolynomial.eval_X, Sum.elim_inr]
  constructor
  · rintro ⟨hu,hn⟩
    exact ⟨fun _ => v x,⟨hu,rfl⟩,hn⟩
  · rintro ⟨y,⟨hu,rfl⟩,hn⟩
    exact ⟨hu,hn⟩

theorem quotient_definable_on_nonzero_domain {α : Type} [Finite α] {U : Set (α → ℝ)}
    {w v : (α → ℝ) → ℝ} (hw : CADScalarDefinable U w) (hv : CADScalarDefinable U v) :
    CADScalarDefinable {x | x ∈ U ∧ v x ≠ 0} (fun x => w x / v x) :=
  cad_selectedGraph_restrict (fun _ hx => hx.1) _ (nonzero_domain_definable hv) (hw.div hv)

#print axioms ordinaryD_definable
#print axioms bodyRate_definable
#print axioms bodyRate_eq
#print axioms intrinsicIterate_definable
#print axioms omitted_clock_iterates_definable
#print axioms nonzero_domain_definable
#print axioms quotient_definable_on_nonzero_domain

end PaperI.RegularArcExpressions
