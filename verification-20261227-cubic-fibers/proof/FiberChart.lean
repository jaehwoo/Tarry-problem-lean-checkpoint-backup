import FiberChartJet
import FiberAngleStrip
import FiberRootSharp

/-! Supplement S645–671. Counts of nonsingular preimages on a closed
period. The bounds are uniform over the projected rows, jet coefficients,
aspect ratio, lifted interval and fixed layer. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected

private theorem chart_degree_fiber {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (i : Fin d) {τ : ℝ} (ht : 0 < τ) (a : ℝ)
    (hf : ContDiff ℝ 1 f)
    (hb : ∀ c : ℝ, ∀ j : Fin d, ChartBound (chartDen i τ) 3 9
      (fun x => (f ∘ angleChart i τ c) x j)) :
    FiberBound f (strip i τ a) (9^d + 9^d) := by
  refine strip_fiber i ht a f hf (9^d) ?_
  intro c
  refine sharp_rational_fibers (D := 9) (hf.comp (angleChart_smooth i τ c))
    (chartDen_diff i τ) (fun x => pow_ne_zero _ (chartDen_ne i τ x)) ?_
  intro y j
  have hd := chartDen_degree i τ
  exact (hb c j).sub ((((ChartBound.const (n := 3) (y j)).pad hd).pad hd).pad hd)

theorem full_fiber (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ)
    (a : ℝ) (r : Rows 3) :
    FiberBound (project r ∘ fullMap ξ D τ) (strip 2 τ a) 1458 :=
  chart_degree_fiber 2 ht a ((project r).contDiff.comp (fullMap_smooth ξ D ht))
    (fun c => full_chart_degree ξ D ht c r)

theorem cap_fiber (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ)
    (b a : ℝ) (r : Rows 2) :
    FiberBound (project r ∘ capMap ξ D τ b) (strip 1 τ a) 162 :=
  chart_degree_fiber 1 ht a ((project r).contDiff.comp (capMap_smooth ξ D ht b))
    (fun c => cap_chart_degree ξ D ht b c r)

/-- The finite-family bound also bounds the extended cardinality of the
entire nonsingular fiber, without any finiteness hypothesis on it. -/
theorem FiberBound.encard {d N : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : Set (Fin d → ℝ)} (hb : FiberBound f U N) (y : Fin d → ℝ) :
    {x | x ∈ U ∧ f x = y ∧ detAt f x ≠ 0}.encard ≤ N := by
  let s := {x | x ∈ U ∧ f x = y ∧ detAt f x ≠ 0}
  change s.encard ≤ N
  rcases s.finite_or_infinite with hs|hs
  · letI := hs.fintype
    rw [Set.encard, ENat.card_eq_coe_fintype_card, Nat.cast_le]
    exact hb y s Subtype.val Subtype.val_injective (fun i => i.2.1)
      (fun i => i.2.2.1) (fun i => i.2.2.2)
  · letI := hs.to_subtype
    let g := Infinite.natEmbedding s
    have h := hb y (Fin (N+1)) (fun i => (g i).1)
      (Subtype.val_injective.comp (g.injective.comp Fin.val_injective))
      (fun i => (g i).2.1) (fun i => (g i).2.2.1) (fun i => (g i).2.2.2)
    rw [Fintype.card_fin] at h
    exact (Nat.not_succ_le_self N h).elim

#print axioms FiberBound.encard
#print axioms full_fiber
#print axioms cap_fiber
end PaperI.PlanarPacket.Projected
