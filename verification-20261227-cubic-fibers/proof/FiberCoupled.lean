import FiberChart
import FiberAnglePrice

/-! S645–674. Uniform full and restricted prices on the original
closed period, then the coupled packing estimate. The fixed layer
in the cap map is the second lattice coordinate. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MeasureTheory Set

theorem full_period_volume_uniform
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (C c₀ : ℝ) (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ τ₀ c A : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ K a : ℝ) (W : Set Raw),
      0 < τ → τ ≤ τ₀ → 2 ≤ K →
      (∀ y ∈ W, Window C K y ∧ FullStop c₀ y) →
      μ {p | jet ξ τ D p.1 p.2 ∈ W ∧ p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤
        ENNReal.ofReal (price 3 1458 C K (c^3*K^(-(3*A)))) := by
  obtain ⟨τ₀,c,A,h₀,h₁,hc',hA,h⟩ := full_period_volume qe pc C c₀ hC hc₀
  refine ⟨τ₀,c,A,h₀,h₁,hc',hA,?_⟩
  intro ξ D τ K a W ht ht' hk hw
  exact h ξ D τ K a W 1458 ht ht' hk hw (full_fiber ξ D ht a)

#print axioms full_period_volume_uniform

theorem cap_period_area_uniform
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (C c₀ : ℝ) (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ τ₀ c A : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ (ξ : Fin 9 → ℝ) (D : BinaryQuad) (δ τ K b a M : ℝ) (W : Set Raw),
      0 < τ → τ ≤ τ₀ → 2 ≤ K → 1/4 < δ / τ → δ ≤ τ → M ≤ C/4 →
      (∀ y ∈ W, Window C K y ∧ ShortStop c₀ y) →
      volume {p : ℝ × ℝ | (|τ*p.1| ≤ M ∧ layerJet ξ τ D b p.1 p.2 ∈ W) ∧
        p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤
        ENNReal.ofReal (price 2 162 C K (c^2*K^(-(2*A)))) := by
  obtain ⟨τ₀,c,A,h₀,h₁,hc',hA,h⟩ := cap_period_area qe pc C c₀ hC hc₀
  refine ⟨τ₀,c,A,h₀,h₁,hc',hA,?_⟩
  intro ξ D δ τ K b a M W ht ht' hk hcap hd hm hw
  exact h ξ D δ τ K b a M W 162 ht ht' hk hcap hd hm hw (cap_fiber ξ D ht b a)

#print axioms cap_period_area_uniform

theorem coupled_uniform
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    {C B c H σ d : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hc : 0 < c) (hH : 0 < H)
    (hM : 4*B+1 ≤ H/4) (hσ : 0 < σ) (hd : 0 < d) :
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
  refine coupled_power_from_fibers qe pc hC hB hc hH hM hσ hd 1458
    (fun ξ D _ ht => full_fiber ξ D ht) ?_
  intro ξ D τ ht b a r y ι _ g gi gu gy gr
  exact (cap_fiber ξ D ht b a r y ι g gi gu gy gr).trans (by decide)

#print axioms coupled_uniform
end PaperI.PlanarPacket.Projected
