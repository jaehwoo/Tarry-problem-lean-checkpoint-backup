import DSectionCover
import DShearStop
import DSignificant
import DActual

/-! Long original-frame cover on the actual regular d allocation.
All size exponents depend only on the common preparation and the seven
finite determinants. The coefficient phase may vary inside a fixed bin. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

variable {κ ρ : Type} {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 4, Family b K M r N U}

/-- Membership of the allocated mode, independently of its length. -/
def dBranch (A : Universal G L) (ℓ : Fin 3 → ℝ) (z : Gp) (Y : CoefficientSpace 4) : Prop :=
  ∃ b : Five 4, b.1.index = 3 ∧ input (FollowLabel.diagonalState ℓ Y) z ∈ A.E (.inr b)

theorem selected_of_branch (A : Universal G L) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ)
    (g : κ → Gp) (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (j : κ) (e : ℕ)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) :
    DSelected A q ℓ g S sub j e := by
  rintro Y ⟨hy,hsub,⟨i,t,l⟩,⟨_,hx⟩,hl⟩
  obtain ⟨b,hb,hx'⟩ := hd Y hy hsub
  have he := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  exact ⟨b,l,hb,hx,hl⟩

def needed (k g : ℕ) := max (k+13) (significantExponent g)

theorem actual_long_points {k e g : ℕ} {P : ℝ} {C : Five 4 → ℝ}
    (hP : 2 ≤ P) (hK : 1 ≤ K) (hU : 0 ≤ U) (hr : 1 ≤ r)
    (hc : ComparisonBound 4 r K U C (P^g))
    (hH : (P^(needed k g))^24 ≤ (2:ℝ)^e) :
    LongPoints K U (P^(needed k g)) r e := by
  intro _ _ _ _ _ _ _ _ _ hb hj hest y hy
  exact hj.long_stopped hest (@stopped_lower) hc hb hK hP hr hU
    (le_max_right _ _) hH y hy

def boxPower (n : ℕ) := 9 + 3*(n*24) + n*24 + n*24

theorem actual_cover {k e E : ℕ} {P Q δ τ β : ℝ} {T : Parameters 4}
    {m a b v : ℕ} {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 4)} {sub : CoefficientSpace 4 → κ → Prop} {j : κ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hr : 1 ≤ r) (hU : 0 ≤ T.width)
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y)
    (hE : needed k T.chartPower * 24 ≤ E)
    (hH : P^(needed k T.chartPower * 24) ≤ (2:ℝ)^e) :
    let n := needed k T.chartPower
    LeftCover k T.grid (boxPower n) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  intro n
  rw [pow_mul] at hH
  have hn : k+13 ≤ n := le_max_left _ _
  have h8 : 8 ≤ P^n := calc
    _ ≤ P^3 := (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP _)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact section_cover m hr hP hQ rfl h8
    ((abs_of_nonneg hU).le.trans (significant_width hres.compare hP (le_max_right _ _)))
    hH hn hE (fun b => (hres.roster b).1)
    (actual_long_points hP (one_le_pow₀ (by linarith)) hU hr hres.compare hH)
    (selected_of_branch A q ℓ g S sub j e hd)

#print axioms selected_of_branch
#print axioms actual_long_points
#print axioms actual_cover
end PaperII.DChart
