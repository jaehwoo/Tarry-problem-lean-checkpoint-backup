import YOnPath
import DTagScale
import YGrouped

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)

namespace Actual

def width (H x : ℝ) := 2*max 1 (H*|x|)

def branch (B L H : ℝ) (p : Gp) :=
  select (B^20) (B^60) L 1 H (width H (p 0)) (width H (p 3)) (width H (p 5)) 0

structure Data (H K B : ℝ) (J : CoefficientSpace 4) (p : Gp) (σ : ℝ) : Prop where
  path : PathInput H K B p σ J
  sign : σ*σ = 1
  upper : ∀ i, |p i| ≤ B
  significant : 1 ≤ B*|p 1|
  terminal : |p 5| ≤ 1/4

def Remainder (Y : Set (CoefficientSpace 4)) (H K B L : ℝ) :=
  {J ∈ Y | (∃ p σ, Data H K B J p σ) ∧
    ∀ p σ, Data H K B J p σ → width H (p 0)*width H (p 3) < B^20*H ∧
      L*H ≤ width H (p 3)*width H (p 5)}

structure Witness (Y : Set (CoefficientSpace 4)) (H K B L : ℝ) where
  J : CoefficientSpace 4
  p : Gp
  σ : ℝ
  mem : J ∈ Y
  data : Data H K B J p σ
  ordinary : Ordinary (branch B L H p)

variable {H K B L x y : ℝ} {Y : Set (CoefficientSpace 4)}

theorem width_one (H x : ℝ) : 1 ≤ width H x := by
  unfold width
  linarith only [le_max_left (1:ℝ) (H*|x|)]

theorem retarget (he : index (width H x) = index (width H y)) :
    Width H (width H y) x := by
  have hx := width_one H x
  have hy := width_one H y
  have h₁ := twice hx hy he
  have h₂ := twice hy hx he.symm
  unfold width at h₁ h₂
  exact ⟨hy,by unfold width;linarith only [h₁,le_max_right (1:ℝ) (H*|x|)],by unfold width;linarith only [h₂]⟩

namespace Witness

variable (z : Witness Y H K B L)
def labels : Bool × Bool := (decide (0 ≤ z.σ),decide (0 ≤ z.p 3))
def u := width H (z.p 0)
def v := width H (z.p 3)
def w := width H (z.p 5)
def singleton : Set (CoefficientSpace 4) := {z.J}
def label := tag (B^20) (B^60) L 1 H labels u v w (fun _ => 0) z
def part := group (ι:=Witness Y H K B L) singleton label (label z)

theorem width_bound (hB : 8 ≤ B) (hH : 1 ≤ H) (hL : B^60 ≤ L) (i : Fin 6) :
    1 ≤ width H (z.p i) ∧ width H (z.p i) ≤ L^10*H := by
  have b : 1 ≤ B := by linarith
  have l : 1 ≤ L := (one_le_pow₀ b).trans hL
  have h := (retarget (H:=H) (x:=z.p i) rfl).upper hB hH (z.data.upper i)
  refine ⟨width_one _ _,h.trans ?_⟩
  rw [← mul_assoc,mul_right_comm]
  have h4 : 4*B ≤ B^2 := by nlinarith
  exact mul_le_mul_of_nonneg_right ((h4.trans (pow_le_pow_right₀ b (by decide : 2 ≤ 60))).trans
    (hL.trans (le_self_pow₀ l (by decide)))) (by positivity)

theorem match_label (y : Witness Y H K B L) (he : label y = label z) :
    y.σ = z.σ ∧ GridSign (y.p 3) = GridSign (z.p 3) ∧
    Width H z.u (y.p 0) ∧ Width H z.v (y.p 3) ∧ Width H z.w (y.p 5) := by
  have h₁ : labels y = labels z := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have a : decide (0 ≤ y.σ) = decide (0 ≤ z.σ) := congrArg Prod.fst h₁
  have b : decide (0 ≤ y.p 3) = decide (0 ≤ z.p 3) := congrArg Prod.snd h₁
  have signed {x y : ℝ} (eq : decide (0 ≤ x) = decide (0 ≤ y)) : GridSign x = GridSign y := by
    simp only [decide_eq_decide] at eq
    simp only [GridSign,eq]
  refine ⟨(sign_eq y.data.sign).symm.trans ((signed a).trans (sign_eq z.data.sign)),
    signed b,retarget ?_,retarget ?_,retarget ?_⟩
  · exact congrArg (fun k => k.2.1) h₂
  · exact congrArg (fun k => k.2.2.1) h₂
  · exact congrArg (fun k => k.2.2.2.1) h₂

#print axioms width_one
#print axioms retarget
#print axioms width_bound
#print axioms match_label
end Witness
end Actual
end PaperII.YChart

