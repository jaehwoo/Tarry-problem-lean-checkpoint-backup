import PaperILean.VerticalRibbonTagFamilies
import PaperILean.OriginalWideRibbonCutoffs

noncomputable section
namespace PaperI.VerticalRibbon

open WideRibbon CollarNet OrderMSlice
open scoped BigOperators ENNReal

theorem vertical_width_capacity (k D wp gp : ℕ) :
    ∃ b : ℕ, ∀ P : ℝ, 2≤P →
      let K := P^b
      let K0 := P^gp
      (2:ℝ)^(2*k)*P^wp + partitionBound (2*k)*((2:ℝ)^(2*k)*P^wp)*(4:ℝ)^(2*k)≤K ∧
      K0≤K ∧ (2:ℝ)^(2*D)*(((2*D).factorial:ℝ)^2*K0)≤K ∧
      (2*K)^(dimension k-4)≤P^((b+1)*(dimension k-4)) := by
  let S := (2:ℝ)^(2*k) + partitionBound (2*k)*(2:ℝ)^(2*k)*(4:ℝ)^(2*k)
  let B := (2:ℝ)^(2*D)*(((2*D).factorial:ℝ)^2)
  have hS : 0≤S := by dsimp [S]; have := one_le_partitionBound (2*k); positivity
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨a,ha⟩ := uniform_constant_le_power (S+B+1)
  let d := max wp gp
  refine ⟨a+d,?_⟩
  intro P hP
  dsimp only
  have hP1 : 1≤P := by linarith
  have hP0 : 0<P := by linarith
  have hS' : S≤P^a := by linarith only [ha P hP,hB]
  have hB' : B≤P^a := by linarith only [ha P hP,hS]
  have hP1' : gp≤a+d := (le_max_right wp gp).trans (Nat.le_add_left _ _)
  refine ⟨?_,pow_le_pow_right₀ hP1 hP1',?_,?_⟩
  · have h : (2:ℝ)^(2*k)*P^wp+partitionBound (2*k)*((2:ℝ)^(2*k)*P^wp)*(4:ℝ)^(2*k) =
      S*P^wp := by dsimp [S]; ring
    rw [h,pow_add]
    exact mul_le_mul hS' (pow_le_pow_right₀ hP1 (le_max_left wp gp)) (by positivity) (by positivity)
  · have h : (2:ℝ)^(2*D)*(((2*D).factorial:ℝ)^2*P^gp)=B*P^gp := by dsimp [B]; ring
    rw [h,pow_add]
    exact mul_le_mul hB' (pow_le_pow_right₀ hP1 (le_max_right wp gp)) (by positivity) (by positivity)
  · rw [pow_mul,pow_succ]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_comm]
    gcongr

end PaperI.VerticalRibbon
