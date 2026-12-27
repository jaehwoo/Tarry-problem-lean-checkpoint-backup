import YRatio

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

def Calibrated (B L H ε : ℝ) (p : Gp) (σ d₀ : ℝ) (m : Model)
    (q : ℝ) (i : Fin 6) (G : ℝ) : Prop :=
  ∃ s x y z h u v w : ℝ, 0 < s ∧ s*4 ≤ H/2 ∧ 8*s*B^2 ≤ B⁻¹*H ∧
    0 < h ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    AxisBounds (L^10) (m.first h u w) x ∧ AxisBounds (L^10) (m.middle h u w) y ∧
    AxisBounds (L^10) (m.third h v w) z ∧ G/L^2000*2^42*(L^10)^190 ≤ m.gain h u v w ∧
    ((i = 4 ∧ q = σ*s*(1+d₀*p 5) ∧ |p 5| ≤ 1/4 ∧ |σ*s| * |p 3| * |p 5| ≤ ε/2^24) ∨
     (i = 3 ∧ q = σ*s*p 3 ∧ p 3 ≠ 0)) ∧
    (∀ r : ℝ → Gp, (∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, Rel B⁻¹ (r t j) (p j)) →
      RateWindow m ε 1 (fun t => diagonalState (inverseAxes x y z)
        (centralRate (σ*s) (r t 0) (r t 1) (r t 3) (r t 5))))

theorem Control.bl (c : Control B L H U V W p) : B ≤ L :=
  (le_self_pow₀ (by linarith [c.b]) (by decide : 60 ≠ 0)).trans c.l

theorem Control.big (c : Control B L H U V W p) : 8 ≤ L := c.b.trans c.bl

theorem Control.be (c : Control B L H U V W p) : B⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [c.b])

theorem Control.threshold (c : Control B L H U V W p) :
    B^20 ≤ B^60 := pow_le_pow_right₀ (by linarith [c.b]) (by decide)

theorem Control.left (c : Control B L H U V W p) (hu : B^20*H ≤ U*V) :
    U ≤ 4*(H*|p 0|) ∧ V ≤ 4*(H*|p 3|) :=
  ⟨(c.a.active c.b c.h (c.d.upper c.b c.h (c.up _)) hu).2,
    (c.d.active c.b c.h (c.a.upper c.b c.h (c.up _)) (hu.trans_eq (mul_comm _ _))).2⟩

theorem Control.two_step (c : Control B L H U V W p) {k : ℕ} (hk : k ≤ 59) :
    2*B^k ≤ L := by
  have b : 1 ≤ B := by linarith [c.b]
  calc
    _ ≤ B*B^k := mul_le_mul_of_nonneg_right (by linarith [c.b]) (by positivity)
    _ = B^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := (pow_le_pow_right₀ b (by omega : k+1 ≤ 60)).trans c.l

theorem widened {k : ℕ} {a x : ℝ} (hl : 8 ≤ L) (ha : 0 ≤ a) (hk : k ≤ 10)
    (hx : AxisBounds (L^k) a x) : AxisBounds (L^10) a x :=
  axis_widen hx ha (pow_le_pow_right₀ (by linarith) hk)

#print axioms Control.bl
#print axioms Control.big
#print axioms Control.be
#print axioms Control.threshold
#print axioms Control.left
#print axioms Control.two_step
#print axioms widened
end PaperII.YChart

