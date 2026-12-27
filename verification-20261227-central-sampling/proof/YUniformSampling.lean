import YFullGain
noncomputable section
open PaperI PaperII.AChart
open PaperII.DChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.YChart.Swap

attribute [local irreducible] fullMinor

theorem uniform_sampling :
    ∃ k : ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
    ∀ (H U V W B x y z Δ : ℝ), 0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B →
    AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
    AxisBounds B (m.third H V W) z → Δ*2^42*B^190 ≤ m.gain H U V W →
    ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    FullClose m (P^k)⁻¹ (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
      (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) → Δ ≤ |(fullMinor m L b).det| := by
  obtain ⟨k,hk⟩ := full_sampling
  refine ⟨Finset.univ.sup k,?_⟩
  intro m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b hw
  have hi : (P^(Finset.univ.sup k))⁻¹ ≤ (P^(k m))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (Finset.le_sup (Finset.mem_univ m)))
  exact hk m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b
    ⟨fun i j l => (hw.1 i j l).trans hi,fun i j => (hw.2 i j).trans hi⟩

#print axioms uniform_sampling
end PaperII.YChart.Swap
