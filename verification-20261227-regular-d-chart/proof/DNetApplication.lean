import DSheetTail
import DNetAnchor
import DNetMoment

/-! II790–799. Restrict the actual common chart event to the selected
regular d branch. At a long level the input is a sheet cover of precisely
its RQ image. The coefficient estimate and original-anchor transfer are
conclusions, including for a nonmeasurable choice of sheets. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

variable {κ ρ : Type} {r N : ℕ} {K M W D : ℝ} {F : ∀ z : Five 4, Family z K M r N W}

def phasePart (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 4) :=
  {Y | Y ∈ S ∧ sub Y j ∧ Y ∈ FollowLabel.phases A q ℓ g j (some n)}

def rqPart (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 4) :=
  FollowLabel.representative (ℓ (q j)) (g j) '' phasePart A q ℓ g S sub j n

theorem assigned_tails {c : κ → PhysicalSpace} {B H : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {Q : ℝ} {s t : ℕ}
    (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (hf : ∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j))
    (hQ : 2 ≤ Q) (ht : s + 3*chi 4 ≤ t)
    (hvol : ∀ j n, 0 < n → coefficientMeasure 4 (rqPart A q ℓ g S sub j n) ≤
      ENNReal.ofReal (Q^s * ((2:ℝ)^n)^(-(36:ℝ)))) :
    Tails c B sub S (assigned A q ℓ g) (fun i => level i.2) Q t := by
  intro j n hn
  refine (restricted_anchor (hf j) (phasePart A q ℓ g S sub j n)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hvol j n hn) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ (Q^s)]
  apply ENNReal.ofReal_le_ofReal
  have hQ1 : 1 ≤ Q := by linarith
  have h8 : (8:ℝ) ≤ Q^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hQ 3)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ hQ1 ht)) (by positivity)
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity)

theorem d_chart_moment
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v b₀ d₀ : ℕ) (τ β : ℝ) (hτ : 0 ≤ τ) (Z : Agenda 4)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : (chi 4 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent 4) :
    ∃ T : Parameters 4, ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ C : ℝ, ∃ u w : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 4)) (sel : CoefficientSpace 4 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T Z r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        ∀ i : RQBins.Bin ε,
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        ∀ sub : CoefficientSpace 4 → ↥J → Prop,
          (∀ Y ∈ S, ∀ j, sub Y j → q j = i ∧ sel Y ⟨d,j.val⟩ ∧ high Y j) →
          (∀ j n, 0 < n → P^d₀ < (2:ℝ)^n →
            LongSheet T.grid b₀ e τ β P (budget P (d.val 0)) ((2:ℝ)^n)
              (rqPart A q ℓ g S sub j n)) →
        Incidence.Estimate (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 4 ((1+η)*(p-1)))) := by
  obtain ⟨T,l,E,_,_,_,_,_,hcat⟩ :=
    catalogue_assignment hCAD hCell hQE 4 m r a b v τ β Z (by decide) hm hr ha
  obtain ⟨e₀,hvol⟩ := uniform_tail T.grid a b₀ d₀ τ β hτ
  obtain ⟨t₀,hmo⟩ := branch_moment p η hp hη hs
  refine ⟨T,e₀,?_⟩
  intro e he
  let t := t₀ + T.piecePower + l + E + ((6+e*32) + 3*chi 4)
  obtain ⟨C,u,w,hC,hu⟩ := hmo t (by unfold t; omega)
  refine ⟨C,u,w,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J ε ℓ c B
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hPQ := budget_ge hP (hd 0).1 (hd 0).2.2
  have hQ := hP.trans hPQ
  obtain ⟨F,A,q,g,H,hr',hcount,hf,hpack,hcut,hcov⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hθ hθ' hprep
  refine ⟨F,A,q,g,H,hr',hf,hpack,?_⟩
  intro i high sub hsub hnets
  have hb' (j) : (B j).det ≠ 0 := (coarseIndexFrame L θ hL ⟨d,j.val⟩).property.ne'
  refine hu P Λ _ _ hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 (hd 1).2.2
    c B H (fun j => ℓ (q j)) g sub S hb' hf ?_ ?_
  · intro Y hY j hj
    exact (hcov Y hY j (hsub Y hY j hj).2.1).1
  · refine regular_ordinary A q ℓ g hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1
      hcount hpack (by unfold t; omega) (by unfold t; omega)
      (b:=E) (by unfold t; omega) hcut ?_ ?_
    · intro Y hY j hj
      obtain ⟨_,hs',hh⟩ := hsub Y hY j hj
      exact ((hcov Y hY j hs').2 hh).exists
    · refine assigned_tails (s:=6+e*32) A q ℓ g S sub hf hQ (by unfold t; omega) ?_
      intro j n hn
      refine hvol e he P _ hP hPQ A (ℓ (q j)) (g j) n _ ?_ (hnets j n hn)
      rintro _ ⟨Y,hY,rfl⟩
      have hp' := hY.2.2
      rw [FollowLabel.phase_eq] at hp'
      exact hp'

#print axioms assigned_tails
#print axioms d_chart_moment
end PaperII.DChart
