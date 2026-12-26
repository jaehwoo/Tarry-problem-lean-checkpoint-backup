import LowPhysical
import IncPhysUniform
import IncFrameBudget
import IncMoment
import IncRegCard

/-! Paper II 5172. Only the individual RQ-bin estimate is requested on
the original selection. The cost uses the physical middle side. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.RegularSectionDifferential
open PaperI.MainAssemblyDecember PaperI.OriginalNets PaperI.GlobalChart MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LowDegrees

variable {k : ℕ} {p Ap Bp Cnet : ℝ}

def price (C₀ : ℝ) (m n : ℕ) (p P Λ d₁ d₂ γ : ℝ) :=
  C₀*P^m*Λ^(p-1)*(1+Real.log P+Real.log d₁⁻¹)^n*d₂^(-γ)

def PreparedEstimate (D : Family k p Ap Bp Cnet) (loss C₀ : ℝ) (m n : ℕ) : Prop :=
  ∀ (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R),
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      ∀ d : CoarseShapeIndex L hL,
        let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
        let sel := fun (T : ℝ) (F : CoefficientSpace k) (j : ↥J) =>
          CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T ⟨d,j.val⟩
        let vol := fun j : ↥J => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|
        ∀ (q : ↥J → RQBins.Bin (RQBins.scaled (d.val 0) 2)) (g : ↥J → Gp)
          (A : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
          (∀ j, IncFrame.Data (RQBins.bigScale (δ:=d.val 0) (l:=2) (q j))
            (coarseIndexCenter L θ hL γ ⟨d,j.val⟩) (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
            (g j) (A j)) →
          ∀ P Λ T : ℝ, 2 ≤ P → 0 ≤ Λ → 1 ≤ T → BinPacking q g Finset.univ Λ 24 →
          (∀ F ∈ coefficientAnnulus k R, ∀ j, sel T F j →
            AugmentedTranslationStopped P (augmentedPullback
              (FollowLabel.diagonalState (RQBins.bigScale (δ:=d.val 0) (l:=2) (q j)) F) (g j))) →
          ∀ i ∈ Finset.univ.image q, Estimate vol (fun F j => q j = i ∧ sel T F j)
            (coefficientAnnulus k R) p (price C₀ m n p P Λ (d.val 0) (d.val 1) loss)

def rqA (m : ℕ) (p : ℝ) := m + 15*⌈p⌉₊
def rqB (n : ℕ) (p : ℝ) := n + 3*⌈p⌉₊
def physicalA (m n : ℕ) (p : ℝ) : ℝ := ((rqA m p + rqB n p : ℕ):ℝ)
def physicalB (n : ℕ) (p : ℝ) : ℝ := 3*(p-1)+(rqB n p:ℝ)

theorem rq_cost {κ : Type} [Fintype κ] {P Λ d₁ d₂ loss C₀ : ℝ}
    (m n : ℕ) (hp : 1 < p) (h₀ : 0 ≤ C₀) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ)
    (hd : 0 < d₁) (hd' : d₁ ≤ 1) (hd₂ : 0 < d₂)
    (q : κ → RQBins.Bin (RQBins.scaled d₁ 2)) :
    ((Finset.univ.image q).card : ℝ)^p * price C₀ m n p P Λ d₁ d₂ loss ≤
      price C₀ (rqA m p) (rqB n p) p P Λ d₁ d₂ loss := by
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hp0 : 0 ≤ p := by linarith
  let L := 1+Real.log P+Real.log d₁⁻¹
  have hL : 1 ≤ L := by
    unfold L
    linarith [Real.log_nonneg hP1,Real.log_nonneg ((one_le_inv₀ hd).mpr hd')]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hc : ((Finset.univ.image q).card : ℝ) ≤ P^15 * L^3 :=
    IncReg.image_card hP hd hd' q
  have hcost : ((Finset.univ.image q).card : ℝ)^p ≤ (P^15 * L^3)^⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) hc hp0).trans
      (Real.rpow_le_rpow_of_exponent_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hL)) (Nat.le_ceil p))
  have hnn : 0 ≤ price C₀ m n p P Λ d₁ d₂ loss := by
    unfold price
    change 0 ≤ C₀*P^m*Λ^(p-1)*L^n*d₂^(-loss)
    positivity
  refine (mul_le_mul_of_nonneg_right hcost hnn).trans_eq ?_
  unfold price rqA rqB L
  rw [mul_pow,pow_add,pow_add,←pow_mul,←pow_mul]
  ring

#print axioms rq_cost
end PaperII.LowDegrees
