import YFullMargins
import YFullScale
noncomputable section
open PaperI PaperII.AChart
open PaperII.DChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.YChart.Swap

theorem conjugate_back (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    (L : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    conjugateLinear s (conjugateLinear (fun i => (s i)⁻¹) L) = L ∧
      conjugateShift s (conjugateShift (fun i => (s i)⁻¹) b) = b := by
  constructor
  · ext i j
    simp only [conjugateLinear,Matrix.mul_diagonal,Matrix.diagonal_mul,inv_inv]
    field_simp [hs]
  · ext i
    simp only [conjugateShift,Matrix.mulVec_diagonal]
    field_simp [hs]

private theorem undo_diagonal (m : Model)
    (F : (Fin m.m → Fin 3 → Fin 3 → ℝ) → (Fin m.m → Fin 3 → ℝ) → ℝ)
    (hf : ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) (s : Fin 3 → ℝ), (∀ i, s i ≠ 0) →
      F (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)) =
        (∏ a : Fin 3, s a ^ ((35:ℤ) - (exponents m a : ℤ))) * F L b)
    (L : Fin m.m → Fin 3 → Fin 3 → ℝ)
    (b : Fin m.m → Fin 3 → ℝ) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    F L b = m.factor x y z *
      F (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
        (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) := by
  let s : Fin 3 → ℝ := ![x,y,z]
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    fin_cases i <;> simp [s,hx,hy,hz]
  have hi : (![x⁻¹,y⁻¹,z⁻¹] : Fin 3 → ℝ) = fun i => (s i)⁻¹ := by
    ext i
    fin_cases i <;> rfl
  have h := hf (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
    (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) ![x,y,z] hs
  rw [weight_character m hx hy hz] at h
  have hl (t : Fin m.m) : conjugateLinear ![x,y,z] (conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t)) = L t :=
    by rw [hi]; exact (conjugate_back s hs (L t) (b t)).1
  have hb (t : Fin m.m) : conjugateShift ![x,y,z] (conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) = b t :=
    by rw [hi]; exact (conjugate_back s hs (L t) (b t)).2
  rw [funext hl,funext hb] at h
  exact h

attribute [local irreducible] fullMinor
theorem full_minor_factor (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ)
    (b : Fin m.m → Fin 3 → ℝ) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (fullMinor m L b).det = m.factor x y z *
      (fullMinor m (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
        (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t))).det := by
  exact undo_diagonal m (fun a c => (fullMinor m a c).det) (full_diagonal m) L b hx hy hz

private theorem lower_gain {m : Model} {a b g Δ : ℝ} (he : a = g*b)
    (hb : expected m/2 ≤ |b|) (hg : Δ*2^42 ≤ |g|) : Δ ≤ |a| := by
  have h := (half_model m).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [he,abs_mul]
  rcases le_total 0 Δ with hd|hd
  · exact (le_mul_of_one_le_right hd h).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  exact hd.trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem full_sampling :
    ∃ k : Model → ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
    ∀ (H U V W B x y z Δ : ℝ), 0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B →
    AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
    AxisBounds B (m.third H V W) z → Δ*2^42*B^190 ≤ m.gain H U V W →
    ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    FullClose m (P^(k m))⁻¹ (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
      (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) → Δ ≤ |(fullMinor m L b).det| := by
  obtain ⟨k,hk⟩ := full_margins
  refine ⟨k,?_⟩
  intro m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b hw
  obtain ⟨hx',hy',hz',hg⟩ := signed_threshold m hH hU hV hW hB hx hy hz hd
  exact lower_gain (full_minor_factor m L b hx' hy' hz') (hk m P hP _ _ hw) hg

#print axioms conjugate_back
#print axioms undo_diagonal
#print axioms full_minor_factor
#print axioms lower_gain
#print axioms full_sampling
end PaperII.YChart.Swap
