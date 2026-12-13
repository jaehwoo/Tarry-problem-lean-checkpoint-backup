import PaperILean.GaussAtlasPublished

/-! Uniform bounds over the finite set of admitted normal orders. -/

noncomputable section
namespace PaperI.GaussAtlas

open scoped BigOperators

abbrev AdmissibleGaussOrder (k : ℕ) := {m : Fin (k/2+1) // 2 ≤ m.val}

theorem admissibleGaussOrder_bounds {k : ℕ} (m : AdmissibleGaussOrder k) :
    2 ≤ m.val.val ∧ m.val.val ≤ k/2 := ⟨m.property,by have := m.val.isLt; omega⟩

/-- Resolve all degree-dependent choices before any model or strip data.
Use each order's chart and catalogue with the same upper bounds on their
exponents, and require the same smaller comparison radius for every order. -/
theorem completeGaussAtlas_finite_order_rates (k : ℕ)
    (S : AdmissibleGaussOrder k → ℕ → ℕ → Prop)
    (h : ∀ m, ∃ e a, S m e a) :
    ∃ E A : ℕ, 0<E ∧ 0<A ∧
      ∀ m, ∃ e a, S m e a ∧ e≤E ∧ a≤A ∧
        ∀ (P : ℝ) (b : ℕ), 1≤P →
          (P^E)⁻¹≤(P^e)⁻¹ ∧ (P^A)⁻¹≤(P^a)⁻¹ ∧
          P^(a+b+1)≤P^(A+b+1) ∧ P^(b+(a+b+1))≤P^(b+(A+b+1)) ∧
          P^(4*(b+a+3))≤P^(4*(b+A+3)) := by
  classical
  choose e a hS using h
  let E : ℕ := 1+∑ m, e m
  let A : ℕ := 1+∑ m, a m
  refine ⟨E,A,by dsimp [E]; omega,by dsimp [A]; omega,?_⟩
  intro m
  have he₀ : e m ≤ ∑ j, e j := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  have ha₀ : a m ≤ ∑ j, a j := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  have he : e m≤E := by dsimp [E]; omega
  have ha : a m≤A := by dsimp [A]; omega
  refine ⟨e m,a m,hS m,he,ha,fun P b hp => ?_⟩
  have hpos : 0<P := zero_lt_one.trans_le hp
  exact ⟨inv_anti₀ (pow_pos hpos _) (pow_le_pow_right₀ hp he),
    inv_anti₀ (pow_pos hpos _) (pow_le_pow_right₀ hp ha),
    pow_le_pow_right₀ hp (by omega),pow_le_pow_right₀ hp (by omega),pow_le_pow_right₀ hp (by omega)⟩

/-- A common polynomial bound for the ambient determinant loss is chosen
over every admitted order and both chart types. -/
theorem completeGaussAtlas_finite_ambient_loss (k : ℕ)
    (C : AdmissibleGaussOrder k → Bool → ℝ) (e : AdmissibleGaussOrder k → Bool → ℕ)
    (hC : ∀ m w, 1≤C m w) :
    ∃ C₀ : ℝ, ∃ e₀ : ℕ, 1≤C₀ ∧ ∀ m w (H : ℝ), 1≤H →
      1+C m w*(H+1)^(e m w+1) ≤ 1+C₀*(H+1)^(e₀+1) := by
  classical
  let I := AdmissibleGaussOrder k × Bool
  let F : I → ℝ := fun a => C a.1 a.2
  let E : I → ℕ := fun a => e a.1 a.2
  let C₀ := 1+∑ a, F a
  let e₀ := ∑ a, E a
  have hPos : ∀ a, 0≤F a := fun a => zero_le_one.trans (hC a.1 a.2)
  have hC₀ : 1≤C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hPos a)
  refine ⟨C₀,e₀,hC₀,?_⟩
  intro m w H hH
  let a : I := (m,w)
  have hF : F a≤C₀ := (Finset.single_le_sum (f := F) (fun j _ => hPos j) (Finset.mem_univ a)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hE : E a≤e₀ := Finset.single_le_sum (f := E) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact add_le_add_left (mul_le_mul hF (pow_le_pow_right₀ (by linarith : 1≤H+1) (Nat.succ_le_succ hE))
    (by positivity) (zero_le_one.trans hC₀)) 1

end PaperI.GaussAtlas
