import MeshCapOrbit

/-! S595–674. A common power of the cutoff absorbs both the full-period
price and the restricted-layer price. Uniform fiber bounds suffice. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Set

private def priceCoeff (d N : ℕ) (H u : ℝ) : ℝ :=
  Nat.card (Rows d) * ((N : ℝ) * (2*H)^d / u^d)

private theorem price_le_power (d N : ℕ) (H u U K P E : ℝ)
    (hK : 1 ≤ K) (hP : 0 ≤ P) (hc : priceCoeff d N H u ≤ P)
    (he : (d : ℝ)*U+2 ≤ E) :
    price d N H K (u^d * K^(-((d:ℝ)*U))) ≤ P * K^E := by
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  rw [price_power d N H u U K h₀]
  exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hK he) (Real.rpow_nonneg h₀.le _) hP

theorem coupled_power_from_fibers
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    {C B c H σ d : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hc : 0 < c) (hH : 0 < H)
    (hM : 4*B+1 ≤ H/4) (hσ : 0 < σ) (hd : 0 < d) (N : ℕ)
    (hf : ∀ (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ}, 0 < τ → ∀ a : ℝ, ∀ r : Rows 3,
      FiberBound (project r ∘ fullMap ξ D τ) (strip 2 τ a) N)
    (hg : ∀ (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ}, 0 < τ → ∀ b a : ℝ, ∀ r : Rows 2,
      FiberBound (project r ∘ capMap ξ D τ b) (strip 1 τ a) N) :
    ∃ τ₀ L A : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < L ∧ 0 < A ∧
    ∀ {ι : Type} [Fintype ι] (ξ : Fin 9 → ℝ) (D : BinaryQuad)
      (δ τ K ζ : ℝ) (W : Set Raw) (s : ι → ℝ) (m : ι → Fin 2 → ℤ),
      0 < τ → τ ≤ 1 → δ ≤ τ → 2 ≤ K → 0 < ζ → ζ ≤ 1 →
      (∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ)) →
      (∀ i j, s i ≠ s j → σ ≤ |s i - s j|) →
      (∀ i j, s i = s j → m i = m j → i = j) →
      (∀ i, |δ * (ζ * m i 0)| ≤ B ∧ |(δ / τ) * (ζ * m i 1)| ≤ B) →
      let J := fun i => jet ξ τ D (state τ (s i) (mesh ζ (m i))) (s i)
      (∀ i, ‖J i‖ ≤ C*K ∧ ‖(J i).2‖ ≤ C ∧ ∀ y : Raw, ‖y-J i‖ ≤ d → y ∈ W) →
      (τ₀ ≤ τ → ∀ i j, s i = s j → midpointStop c δ τ (J i) (J j)) →
      (τ < τ₀ → δ / τ ≤ 1/4 → ∀ y ∈ W, Window H K y ∧ FullStop c y) →
      (τ < τ₀ → 1/4 < δ / τ → ∀ y ∈ W, Window H K y ∧ ShortStop c y) →
      (Fintype.card ι : ℝ) ≤ L * K^A / ζ^3 := by
  obtain ⟨t,L,u,v,U,V,ht,ht',hL,hu,hv,hU,hV,h⟩ :=
    coupled_from_fibers qe pc hC hB hc hH hM hσ hd
  let P := max 1 (max (priceCoeff 3 N H u) (priceCoeff 2 N H v))
  let E := max (3*U+2) (2*V+2)
  have hp : 1 ≤ P := le_max_left _ _
  have hp₀ : 0 < P := zero_lt_one.trans_le hp
  have he : 0 < E := lt_of_lt_of_le (by positivity : 0 < 3*U+2) (le_max_left _ _)
  refine ⟨t,L*P,E+3,ht,ht',mul_pos hL hp₀,by positivity,?_⟩
  intro ι _ ξ D δ τ K ζ W s m hτ hτ' hδ hk hζ hζ' hs hsep hinj hphys J hj hmid hfull hshort
  have hK : 1 ≤ K := one_le_two.trans hk
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  have h3 : price 3 N H K (u^3*K^(-(3*U))) ≤ P * K^E := by
    simpa only [Nat.cast_ofNat] using price_le_power 3 N H u U K P E hK hp₀.le
      ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num only [Nat.cast_ofNat]; exact le_max_left _ _)
  have h2 : price 2 N H K (v^2*K^(-(2*V))) ≤ P * K^E := by
    simpa only [Nat.cast_ofNat] using price_le_power 2 N H v V K P E hK hp₀.le
      ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num only [Nat.cast_ofNat]; exact le_max_right _ _)
  have h1 : 1 ≤ P * K^E := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hK he.le)
  refine (h ξ D δ τ K ζ W s m N hτ hτ' hδ hk hζ hζ' hs hsep hinj hphys hj hmid hfull hshort
    (fun _ _ => hf ξ D hτ) (fun _ _ b _ => hg ξ D hτ b)).trans ?_
  apply div_le_div_of_nonneg_right _ (pow_nonneg hζ.le _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le h1 (max_le h3 h2)) hL.le)
    (pow_nonneg h₀.le 3)).trans_eq ?_
  have hpow : K^(3:ℝ) = K^(3:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast K 3
  rw [Real.rpow_add h₀, hpow]
  ring

#print axioms coupled_power_from_fibers
end PaperI.PlanarPacket.Projected
