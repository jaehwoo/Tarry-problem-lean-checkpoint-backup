import CurveTails

/-! II793, II875–878. Split the levels at a fixed power of P.
The long-level input consists of nets and sampling certificates in
the RQ coefficient frame. No measurable choice of samples is required. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel MeasureTheory
namespace PaperII.Quartic

structure FrameNet (m : ℕ) where
  Δ : ℝ
  pos : 0 < Δ
  N : ℕ
  net : Fin m → Finset Gp
  card : ∀ i, (net i).card ≤ N

variable {κ ρ : Type} {m r N a b s : ℕ} {P Q K M W D E t β : ℝ}
    {F : ∀ z : Five 4, Family z K M r N W}

def FrameNet.covers (C : FrameNet m) (P K t β : ℝ) (J : CoefficientSpace 4) : Prop :=
  ∃ h : Tuple m, Window K J h ∧ Rounded C.net (P^t) h ∧
    OriginalNets.Alternative 4 P C.Δ β h

def FrameNet.cost (C : FrameNet m) (P E : ℝ) : ENNReal :=
  ENNReal.ofReal (P^E * C.Δ⁻¹) * (C.N : ENNReal)^m

theorem net_union {A : Universal F D} (hv : Volume A P E t β m)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) {w : ℕ} (C : Fin w → FrameNet m)
    (hcov : ∀ J ∈ Fixed A ℓ g (some n), ∃ i, (C i).covers P K t β J) :
    coefficientMeasure 4 (Fixed A ℓ g (some n)) ≤ ∑ i, (C i).cost P E := by
  let V (i : Fin w) (x : Input 4) (_ : Piece F) := (C i).covers P K t β (originalJ x)
  let U (i : Fin w) := GlobalChart.Event A g (V i)
  have hsub : Fixed A ℓ g (some n) ⊆ ⋃ i, U i := by
    intro J hJ
    obtain ⟨i,hi⟩ := hcov J hJ
    obtain ⟨x,l,hg,hx,_,he⟩ := (fixed A ℓ g (some n)).2.1 hJ
    rw [he] at hi
    exact Set.mem_iUnion.mpr ⟨i,x,l,hg,hx,hi,he⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ U).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  exact hv g (V i) (C i).Δ (C i).N (C i).net (C i).pos (C i).card (fun _ _ _ _ h => h)

def LongNets (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (P Q E t β : ℝ) (m b s : ℕ) : Prop :=
  ∀ j n, 0 < n → P^b < (2:ℝ)^n →
    ∃ (w : ℕ) (C : Fin w → FrameNet m),
      (∀ J ∈ Fixed A (ℓ (q j)) (g j) (some n), ∃ i, (C i).covers P K t β J) ∧
      (∑ i, (C i).cost P E) ≤ ENNReal.ofReal (Q^s * ((2:ℝ)^n)^(-(36:ℝ)))

theorem net_tails {A : Universal F (P^a)} (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ)
    (g : κ → Gp) (hP : 2 ≤ P) (hQ : P ≤ Q) (hs : (a+1)*dimension 4 + b*36 ≤ s)
    (hv : Volume A P E t β m) (hnets : LongNets A q ℓ g P Q E t β m b s) :
    FixedTails A q ℓ g Q s := by
  intro j n hn
  rcases le_or_gt ((2:ℝ)^n) (P^b) with h|h
  · refine (fixed A (ℓ (q j)) (g j) (some n)).2.2.trans
      ((SharpUnion.bounded hP A (g j) _).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg (by positivity),show (36:ℝ) = ((36:ℕ):ℝ) by norm_num,
        Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hP1 : 1 ≤ P := by linarith
    refine le_trans ?_ ((pow_le_pow_right₀ hP1 hs).trans (pow_le_pow_left₀ (by linarith) hQ s))
    rw [pow_add,pow_mul P b]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
  · obtain ⟨w,C,hcov,hcost⟩ := hnets j n hn h
    exact (net_union hv (ℓ (q j)) (g j) n C hcov).trans hcost

#print axioms net_union
#print axioms net_tails
end PaperII.Quartic
