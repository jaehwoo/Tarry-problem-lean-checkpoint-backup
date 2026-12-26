import SheetFormat
import PhysicalSheets

/-! Put one and the same choice of representatives, marked labels,
and physical coefficient section into the actual downstream chart. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore FullParentCore.Planar BoundedCharacteristic OriginalNets
open CommonNullAssignment PhysicalFiber ThinSource SurfaceAssembly CollarH3
open scoped Classical

variable {k m e b D B t N : ℕ} (S : SheetPlan k m)
    (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}

abbrev SheetPlan.CoreFor (Y : KeySelection S.colors fixed) (t : ℕ)
    (d ℓ : Fin 3 → ℝ) (labels : Finset ℕ) (P Λ : ℝ) :=
  CoreOn (S.regionAt t d ℓ P) (S.family c hQE) P (P^(S.K+(t+11)))⁻¹ (P^5) Λ
    (P^S.bound) (P^S.bound) (max (S.K+4) (S.L+8)) S.L (capPower S.L) (7+S.L*3)
    0 ((capPower S.L+3)+(capPower S.L+3)) ((7+S.L*3)+capPower S.L+(7+S.L*3))
    24 labels (Y.rep c) fixed

def SheetPlan.Prepared (Y : KeySelection S.colors fixed) (t : ℕ)
    (d ℓ : Fin 3 → ℝ) (labels : Finset ℕ) (P Λ : ℝ) : Prop :=
  ∃ H : S.CoreFor c hQE Y t d ℓ labels P Λ,
    H.branchSelected = fun p i => keyActive S.colors c p (fixed i)

def SheetPlan.Charted (hm : 2 ≤ m ∧ m ≤ k/2) (a C t defect : ℕ)
    (d ℓ : Fin 3 → ℝ) (labels : Finset ℕ) (P Λ : ℝ) (fixed : ℕ → Gp) : Prop :=
  ∃ X : NullChartInput ((S.format c hQE hm a C).atFiber hQE (S.regionAt t d ℓ P)) ℕ P fixed,
    (d 0/4 ≤ X.d₁ ∧ X.Λ ≤ Λ ∧ X.δ ≤ (P^defect)⁻¹) ∧
    ∀ F : CoefficientSpace k, X.sheet (S.specialize t d ℓ P F) ∧
      ∀ i ∈ labels, keyActive S.colors c (S.specialize t d ℓ P F) (fixed i) →
        i ∈ (X.rq.model X.localScale.P_ge X.core).active (S.specialize t d ℓ P F)

theorem SheetPlan.charted (hm : 2 ≤ m ∧ m ≤ k/2) {a C defect : ℕ}
    (h : S.Full e b D B t N) (ht : S.L+8 ≤ t) (hd : defect ≤ t)
    (X : BinDomain d ℓ labels P Λ fixed)
    (rq : OriginalNullRQInput (chart hQE (S.family c hQE) (S.regionAt t d ℓ P)) P (d 0/4) ℓ a 0)
    (Y : KeySelection S.colors fixed) (hc : S.Prepared c hQE Y t d ℓ labels P Λ) :
    S.Charted c hQE hm a C t defect d ℓ labels P Λ fixed := by
  obtain ⟨H,hH⟩ := hc
  obtain ⟨hδ,hscale⟩ := S.capScale X.base ht hd
  let Z : NullChartInput ((S.format c hQE hm a C).atFiber hQE (S.regionAt t d ℓ P)) ℕ P fixed :=
    ⟨P,1,P^5,(P^(S.K+(t+11)))⁻¹,1/4,2,1/4,d 0/4,ℓ,Λ,P^S.bound,P^S.bound,
      hscale,rq,labels,Y.rep c,H.atSlice hQE,le_rfl,le_rfl⟩
  refine ⟨Z,⟨le_rfl,le_rfl,hδ⟩,?_⟩
  intro F
  let A := S.family c hQE
  let p := S.specialize t d ℓ P F
  have hp : p ∈ (S.regionAt t d ℓ P).region := S.in_region F
  constructor
  · change NullSheetData m F ((chart hQE A (S.regionAt t d ℓ P)).E p)
      (A.root p) (A.slope p) P S.bound S.bound
    rw [active_outer hQE A _ hp]
    exact (S.capRegular h c hQE X F).data
  · intro i hi ha
    change i ∈ originalActiveNullLabels (chart hQE A (S.regionAt t d ℓ P))
      labels (Y.rep c) H.branchSelected p
    rw [hH]
    exact S.mark_active c hQE Y hp hi ha

#print axioms SheetPlan.charted
end PaperI.Incidence
