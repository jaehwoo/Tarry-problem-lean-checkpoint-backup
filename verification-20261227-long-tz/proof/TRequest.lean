import TRegime
import TPay
import TDimensions
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

inductive Request (H U v r : ℝ) : Branch → Model → ℝ → Prop where
  | bounded : Request H U v r .bounded .M5 (H^55)
  | shortC : Request H U v r .shortC .C5 (H^54*U^14)
  | longC : Request H U v r .longC .C4 (H^35*U^35)
  | first : Request H U v r .paired .M5 (H^55)
  | second : Request H U v r .paired .P4 (H^35*v^31)
  | shortP : Request H U v r .shortP .P4 (H^35*v^31)
  | longP : Request H U v r .longP .P4 (H^35*v^31)
  | terminal : Request H U v r .terminal .C4 (H^6*r^29*U^35)

def stretch (c : Model) (B : ℝ) := if c = .P4 then B^18 else B^5

variable {B H σ : ℝ}

theorem signed_spacing (c : Model) (hB : 8 ≤ B) (hH : B ≤ H) (hs : σ*σ = 1) :
    let L := stretch c B
    0 < L ∧ 0 < H/L ∧ H/L*4 ≤ H/2 ∧ 8*(H/L)*B^2 ≤ B⁻¹*H ∧ |σ*(H/L)| = H/L := by
  intro L
  have b : 1 ≤ B := by linarith
  have h : 0 < H := by linarith
  have b0 : 0 < B := by linarith
  have h5 : B^5 ≤ L := by
    unfold L stretch
    split
    · exact pow_le_pow_right₀ b (by decide)
    · exact le_rfl
  have h8 := (hB.trans (le_self_pow₀ b (by decide : 5 ≠ 0))).trans h5
  have l0 : 0 < L := by linarith only [h8]
  have h8' : 8*B^3 ≤ L := by
    calc
      _ ≤ B*B^3 := by gcongr
      _ = B^4 := by ring
      _ ≤ _ := (pow_le_pow_right₀ b (by decide : 4 ≤ 5)).trans h5
  refine ⟨l0,div_pos h l0,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ l0 (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left h8 h.le]
  · rw [← mul_div_assoc,div_mul_eq_mul_div,inv_mul_eq_div,div_le_div_iff₀ l0 b0]
    nlinarith only [mul_le_mul_of_nonneg_left h8' h.le]
  · have he : |σ| = 1 := by
      rw [← sq] at hs
      rcases sq_eq_one_iff.mp hs with h'|h' <;> simp [h']
    rw [abs_mul,he,one_mul,abs_of_pos (div_pos h l0)]

theorem budgets_nonneg (q : Branch) {U v r : ℝ} (hH : 0 < H)
    (hu : 0 < U) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    0 ≤ q.N H U v r ∧ 0 ≤ q.Q H U v r := by
  cases q <;> simp only [Branch.N,Branch.Q] <;> constructor <;> positivity

#print axioms signed_spacing
#print axioms budgets_nonneg
end PaperII.FChart

