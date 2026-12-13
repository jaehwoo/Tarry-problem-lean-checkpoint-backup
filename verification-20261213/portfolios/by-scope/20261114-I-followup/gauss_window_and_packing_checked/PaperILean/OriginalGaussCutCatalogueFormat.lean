import PaperILean.OriginalGaussCutCollars
import PaperILean.PublishedRealAlgebraicAssumptions
import PaperILean.PublishedHardtTriviality

/-! The planar neighborhoods of actual cut arcs have a common finite sign
format. The coefficients and cut radius are parameters before any label. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem gaussDefinable_open_pi_ball {α : Type} [Finite α]
    (rad : MvPolynomial α ℝ) (v w : Fin 2 → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring
      {x : α → ℝ | ∀ i : Fin 2,
        |MvPolynomial.eval x (v i) - MvPolynomial.eval x (w i)| < MvPolynomial.eval x rad} := by
  apply realDefinable_finite_all
  intro i
  have h1 := (realPolynomial_le_definable rad (v i-w i)).compl
  have h2 := (realPolynomial_le_definable rad (w i-v i)).compl
  convert h1.inter h2 using 1
  ext x
  change |MvPolynomial.eval x (v i) - MvPolynomial.eval x (w i)| < MvPolynomial.eval x rad ↔
    (¬ MvPolynomial.eval x rad ≤ MvPolynomial.eval x (v i-w i)) ∧
    (¬ MvPolynomial.eval x rad ≤ MvPolynomial.eval x (w i-v i))
  simp only [not_le,map_sub,abs_lt]
  constructor
  · intro h
    exact ⟨h.2,by linarith [h.1]⟩
  · intro h
    exact ⟨by linarith [h.2],h.1⟩

abbrev OriginalGaussCutParameters (ρ : Type) := ρ ⊕ Unit

def originalGaussCutCollarFamily {ρ : Type}
    (cut : Set ((ρ ⊕ Fin 2) → ℝ)) :
    Set ((OriginalGaussCutParameters ρ ⊕ Fin 2) → ℝ) :=
  {x | ∃ w : Fin 2 → ℝ,
      Sum.elim (fun i => x (Sum.inl (Sum.inl i))) w ∈ cut ∧
      dist (x ∘ Sum.inr) w < x (Sum.inl (Sum.inr ()))}

theorem originalGaussCutCollarFamily_definable {ρ : Type} [Finite ρ]
    {cut : Set ((ρ ⊕ Fin 2) → ℝ)}
    (hcut : (univ : Set ℝ).Definable Language.ring cut) :
    (univ : Set ℝ).Definable Language.ring (originalGaussCutCollarFamily cut) := by
  let Y := (OriginalGaussCutParameters ρ ⊕ Fin 2) ⊕ Fin 2
  let f : ρ ⊕ Fin 2 → Y :=
    Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) Sum.inr
  let A : Set (Y → ℝ) := {z | z ∘ f ∈ cut}
  have hA : (univ : Set ℝ).Definable Language.ring A := hcut.preimage_comp f
  let W (z : Y → ℝ) := fun i : Fin 2 => z (Sum.inr i)
  let V (z : Y → ℝ) := fun i : Fin 2 => z (Sum.inl (Sum.inr i))
  let R (z : Y → ℝ) := z (Sum.inl (Sum.inl (Sum.inr ())))
  have hB : (univ : Set ℝ).Definable Language.ring
      {z : Y → ℝ | dist (V z) (W z) < R z} := by
    have h := gaussDefinable_open_pi_ball
      (MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ()))) : MvPolynomial Y ℝ)
      (fun i => MvPolynomial.X (Sum.inl (Sum.inr i))) (fun i => MvPolynomial.X (Sum.inr i))
    convert h using 1
    ext z
    change dist (V z) (W z) < R z ↔ ∀ i : Fin 2,
      |MvPolynomial.eval z (MvPolynomial.X (Sum.inl (Sum.inr i))) -
        MvPolynomial.eval z (MvPolynomial.X (Sum.inr i))| <
        MvPolynomial.eval z (MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ()))))
    simp only [MvPolynomial.eval_X]
    by_cases hr : 0 < R z
    · rw [dist_pi_lt_iff hr]
      simp only [Real.dist_eq]
      rfl
    · constructor
      · intro hz
        exact False.elim (hr (dist_nonneg.trans_lt hz))
      · intro hz
        have h0 := hz 0
        change |_| < R z at h0
        exact False.elim (hr ((abs_nonneg _).trans_lt h0))
  convert realDefinable_exists (hA.inter hB) using 1
  ext x
  have h (w : Fin 2 → ℝ) : Sum.elim x w ∘ f =
      Sum.elim (fun i => x (Sum.inl (Sum.inl i))) w := by
    ext i
    cases i <;> rfl
  change (∃ w, Sum.elim (fun i => x (Sum.inl (Sum.inl i))) w ∈ cut ∧
      dist (x ∘ Sum.inr) w < x (Sum.inl (Sum.inr ()))) ↔
    ∃ w, (Sum.elim x w ∘ f) ∈ cut ∧ dist (V (Sum.elim x w)) (W (Sum.elim x w)) < R (Sum.elim x w)
  simp only [h,V,W,R,Sum.elim_inl,Sum.elim_inr,Function.comp_def]

theorem originalGaussCutCollarFamily_fiber {ρ : Type}
    (cut : Set ((ρ ⊕ Fin 2) → ℝ)) (p : ρ → ℝ) (r : ℝ)
    (S : Set ℝ) (center : ℝ → Fin 2 → ℝ)
    (ha : projectionFiber cut p = center '' S) :
    projectionFiber (originalGaussCutCollarFamily cut) (Sum.elim p (fun _ => r)) =
      originalGaussCutCollar S center r := by
  ext x
  change (∃ w : Fin 2 → ℝ, w ∈ projectionFiber cut p ∧ dist x w < r) ↔ _
  rw [ha]
  simp only [originalGaussCutCollar,mem_iUnion,mem_ball,exists_prop]
  constructor
  · rintro ⟨w,⟨t,ht,rfl⟩,hx⟩
    exact ⟨t,ht,hx⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨center t,⟨t,ht,rfl⟩,hx⟩

theorem published_originalGauss_cut_collar_format
    (hQE : PublishedRealSemialgebraicity) {ρ : Type} [Finite ρ]
    (cut : Set ((ρ ⊕ Fin 2) → ℝ))
    (hcut : (univ : Set ℝ).Definable Language.ring cut) :
    HasPolynomialSignDescription (originalGaussCutCollarFamily cut) :=
  hQE.finite_sign_description _ (originalGaussCutCollarFamily_definable hcut)

end PaperI
