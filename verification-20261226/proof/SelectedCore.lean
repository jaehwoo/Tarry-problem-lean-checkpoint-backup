import FiberInput
import LocalModels
import WindowAmplitude

/-! Assemble the physical core before extending it by empty fibers.
All appearances of the representatives and the marked predicate are
from the single given selection Y, indexed by the original labels. -/
noncomputable section
namespace PaperI.Incidence
open Set FullParentCore FullParentCore.Planar BoundedCharacteristic OriginalNets
open CommonNullAssignment PhysicalFiber ThinSource SurfaceAssembly
open PaperII.QuarticConnection (tangentFrame)
open scoped Classical

variable {k m e b D B t N : ℕ} (S : SheetPlan k m)
    (h : S.Full e b D B t N) (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}

abbrev SheetPlan.BoxesAt (p : Params k) (P : ℝ) (t : ℕ) :=
  let A := S.family c hQE
  ∀ q ∈ A.A p, ShortProjectionCaps.CertifiedBox P (P^(S.K+(t+11)))⁻¹ (P^5)
    (max (S.K+4) (S.L+8)) (capPower S.L) (A.E p) (A.slope p) (A.rate p)
    (tangentFrame (A.root p) (A.slope p)) q

include h in
theorem SheetPlan.selected_core (X : BinDomain d ℓ labels P Λ fixed)
    (Y : KeySelection S.colors fixed)
    (retain : ∀ p q, q ∈ (S.family c hQE).E p → (S.family c hQE).retains p q)
    (cert : ∀ F : CoefficientSpace k, S.BoxesAt c hQE (S.specialize t d ℓ P F) P t) :
    S.Prepared c hQE Y t d ℓ labels P Λ := by
  let R := S.regionAt t d ℓ P
  have reg (p) (hp : p ∈ R.region) :
      S.Regular c hQE (p ∘ Sum.inl) p P (P^(S.K+(t+11)))⁻¹ := by
    have g := S.capRegular h c hQE X (p ∘ Sum.inl)
    rw [S.region_eq hp] at g
    exact g
  let boxes (p) (hp : p ∈ R.region) : S.BoxesAt c hQE p P t :=
    (S.region_eq hp) ▸ cert (p ∘ Sum.inl)
  have norm (p) (hp : p ∈ R.region) :=
    S.active_normalize c hQE Y (labels:=labels) hp X.base
  have h0 : 0 ≤ P^S.bound := pow_nonneg (zero_le_two.trans X.base) _
  let H : S.CoreFor c hQE Y t d ℓ labels P Λ := {
    outer_open := fun p hp => (reg p hp).data.openE
    root_smooth := fun p hp => (reg p hp).data.smooth
    slope_smooth := fun p hp => (reg p hp).slope
    rate_smooth := fun p hp => (reg p hp).rate
    original_window := fun p hp => (sheet_amplitude (reg p hp).data).1
    curvature_window := fun p hp => (sheet_amplitude (reg p hp).data).2
    U_nonnegative := h0
    B_nonnegative := h0
    core_buffer := fun p hp q hq => ((reg p hp).buffer q hq).2
    boxes := boxes
    retains := fun p _ q hq => retain p q hq
    rep_measurable := Y.rep_measurable c
    branchSelected := fun p i => keyActive S.colors c p (fixed i)
    branch_borel := Y.active_borel c
    fixed_comparison := fun p hp i hi => (norm p hp i hi).1
    normalize := fun p i => originalAffineHomogeneousMatrix (Y.r c p i)
    normalization_inv := fun p hp i hi => (norm p hp i hi).2.1
    normalization_norm := fun p hp i hi => (norm p hp i hi).2.2.1
    normalization_eq := fun p hp i hi => (norm p hp i hi).2.2.2
    original_model := fun p hp => S.local_models c hQE Y labels p X.base (S.height hp) (boxes p hp)
    packing := X.local_packing }
  exact ⟨H,rfl⟩

#print axioms SheetPlan.selected_core
end PaperI.Incidence
