import MeshCapOrbit
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Supplement S645–671. Common-denominator bookkeeping in the coordinates
of one lifted half-angle chart. Degree counts include the displacement variables. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MvPolynomial
variable {d : ℕ}

def ChartBound (q : (Fin d → ℝ) → ℝ) (j n : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ n ∧ ∀ x, eval x p = q x ^ j * f x

namespace ChartBound
variable {q : (Fin d → ℝ) → ℝ} {j k n m : ℕ} {f g : (Fin d → ℝ) → ℝ}

theorem widen (hf : ChartBound q j n f) (h : n ≤ m) : ChartBound q j m f := by
  obtain ⟨p,hp,e⟩ := hf
  exact ⟨p,hp.trans h,e⟩

theorem const (c : ℝ) : ChartBound q 0 n (fun _ => c) :=
  ⟨C c, by simp, by simp⟩

theorem var (i : Fin d) : ChartBound q 0 1 (fun v => v i) :=
  ⟨X i, by simp, by simp⟩

theorem add (hf : ChartBound q j n f) (hg : ChartBound q j n g) : ChartBound q j n (fun v => f v + g v) := by
  obtain ⟨p,hp,e⟩ := hf
  obtain ⟨q,hq,d⟩ := hg
  exact ⟨p+q,(totalDegree_add p q).trans (max_le hp hq),by simp [e,d,mul_add]⟩

theorem mul (hf : ChartBound q j n f) (hg : ChartBound q k m g) :
    ChartBound q (j+k) (n+m) (fun v => f v * g v) := by
  obtain ⟨p,hp,e⟩ := hf
  obtain ⟨q,hq,d⟩ := hg
  refine ⟨p*q,(totalDegree_mul p q).trans (Nat.add_le_add hp hq),fun v => ?_⟩
  rw [map_mul,e,d,pow_add,mul_mul_mul_comm]

theorem scale (c : ℝ) (hf : ChartBound q j n f) : ChartBound q j n (fun v => c * f v) := by
  simpa only [zero_add] using (const (n := 0) c).mul hf

theorem right (hf : ChartBound q j n f) (c : ℝ) : ChartBound q j n (fun v => f v * c) :=
  hf.mul (const (n := 0) c)

theorem div (hf : ChartBound q j n f) (c : ℝ) : ChartBound q j n (fun v => f v / c) := by
  simpa only [div_eq_mul_inv] using hf.right c⁻¹

theorem sub (hf : ChartBound q j n f) (hg : ChartBound q j n g) : ChartBound q j n (fun v => f v - g v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type} [Fintype ι] {a : (Fin d → ℝ) → ι → ℝ}
    (ha : ∀ i, ChartBound q j n (fun v => a v i)) : ChartBound q j n (fun v => ∑ i, a v i) := by
  classical
  suffices H : ∀ s : Finset ι, ChartBound q j n (fun v => ∑ i ∈ s, a v i) from H _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (ha i).add ih

theorem pad (hf : ChartBound q j n f) (hd : ChartBound q 0 2 q) :
    ChartBound q (j+1) (n+2) f := by
  obtain ⟨p,hp,e⟩ := hf.mul hd
  refine ⟨p,hp,fun x => ?_⟩
  rw [e,pow_succ,mul_assoc,mul_comm (q x)]
  rfl

theorem clearOne (hf : ChartBound q 0 n f) (hn : ∀ x, q x ≠ 0) :
    ChartBound q 1 n (fun x => (q x)⁻¹ * f x) := by
  obtain ⟨p,hp,e⟩ := hf
  refine ⟨p,hp,fun x => ?_⟩
  rw [e,pow_zero,one_mul,pow_one,mul_inv_cancel_left₀ (hn x)]

end ChartBound

def chartDen (i : Fin d) (τ : ℝ) (x : Fin d → ℝ) : ℝ := 1 + (τ * x i)^2

theorem chartDen_ne (i : Fin d) (τ : ℝ) (x : Fin d → ℝ) : chartDen i τ x ≠ 0 := by
  unfold chartDen
  positivity

theorem chartDen_degree (i : Fin d) (τ : ℝ) :
    ChartBound (chartDen i τ) 0 2 (chartDen i τ) := by
  have h := (ChartBound.var (q := chartDen i τ) i).scale τ
  simpa only [← sq] using (ChartBound.const 1).add (h.mul h)

theorem chartDen_diff (i : Fin d) (τ : ℝ) :
    Differentiable ℝ (fun x => (chartDen i τ x)^3) := by
  unfold chartDen
  fun_prop

private theorem cos_half (z : ℝ) :
    Real.cos (2 * Real.arctan z) = (1 + z^2)⁻¹ * (1 - z^2) := by
  have hz : 0 < 1 + z^2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, Real.sq_sqrt hz.le]
  field_simp
  ring

private theorem sin_half (z : ℝ) :
    Real.sin (2 * Real.arctan z) = (1 + z^2)⁻¹ * (2 * z) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm,
    ← sq, Real.sq_sqrt (by positivity)]
  ring

theorem chart_rotation (i : Fin d) {τ : ℝ} (ht : 0 < τ) (c : ℝ) (j k : Fin 2) :
    ChartBound (chartDen i τ) 1 2
      (fun x => planarNormalizedOrbitMatrix τ (c + 2 * Real.arctan (τ * x i) / τ) j k) := by
  have he (x : Fin d → ℝ) : τ * (c + 2 * Real.arctan (τ * x i) / τ) =
      τ*c + 2 * Real.arctan (τ * x i) := by
    rw [mul_add, mul_div_cancel₀ _ ht.ne']
  have hx := (ChartBound.var (q := chartDen i τ) i).scale τ
  have hc : ChartBound (chartDen i τ) 1 2
      (fun x => Real.cos (2 * Real.arctan (τ * x i))) := by
    simpa only [cos_half, chartDen, sq] using
      ((ChartBound.const 1).sub (hx.mul hx)).clearOne (chartDen_ne i τ)
  have hs : ChartBound (chartDen i τ) 1 2
      (fun x => Real.sin (2 * Real.arctan (τ * x i))) := by
    simpa only [sin_half, chartDen] using
      ((hx.scale 2).widen (by decide : 1 ≤ 2)).clearOne (chartDen_ne i τ)
  have hs' := (hc.scale (Real.sin (τ*c))).add (hs.scale (Real.cos (τ*c)))
  have hc' := (hc.scale (Real.cos (τ*c))).sub (hs.scale (Real.sin (τ*c)))
  fin_cases j <;> fin_cases k <;> simp only [planarNormalizedOrbitMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, he, Real.cos_add, Real.sin_add]
  · exact hc'
  · simpa only [neg_one_mul] using (hs'.scale τ⁻¹).scale (-1)
  · exact hs'.scale τ
  · exact hc'

#print axioms chartDen_diff
#print axioms chart_rotation
end PaperI.PlanarPacket.Projected
