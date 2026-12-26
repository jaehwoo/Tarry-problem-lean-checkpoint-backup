import FiberChartPoly
import FiberAngle

/-! S645–671. Uniform polynomial presentations of the actual projected jets.
Both entries of a restricted translation include the layer rotation. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Matrix
variable {d : ℕ} {q : (Fin d → ℝ) → ℝ}

private theorem shift_degree (J : Raw) (w : (Fin d → ℝ) → Shift)
    (hd : ChartBound q 0 2 q)
    (ht : ∀ i, ChartBound q 1 3 (fun x => (w x).1 i))
    (hm : ∀ a i, ChartBound q 1 3 (fun x => motion (w x) a i)) (r : Fin 14) :
    ChartBound q 3 9 (fun x => binaryFlatten (move J (w x)) r) := by
  have h1 (c : ℝ) : ChartBound q 1 3 (fun _ => c) :=
    (ChartBound.const (n := 1) c).pad hd
  have h2 (c : ℝ) : ChartBound q 2 6 (fun _ => c) :=
    ((h1 c).pad hd).widen (by decide)
  rcases h : binaryOutputEquiv.symm r with i|ij|ijk <;>
    simp only [binaryFlatten,h,Sum.elim_inl,Sum.elim_inr,move,binaryAffineJetAction,
      Matrix.mulVec,dotProduct]
  · refine ChartBound.sum fun a => (hm a i).mul (k := 2) (m := 6) ?_
    refine ChartBound.add (ChartBound.add (h2 _) ?_) ?_
    · refine ChartBound.sum fun b => ?_
      exact (((ht b).scale _).pad hd).widen (by decide)
    · refine ChartBound.scale _ (ChartBound.sum fun b => ChartBound.sum fun c => ?_)
      exact ((ht b).scale _).mul (ht c)
  · refine ChartBound.sum fun a => ChartBound.sum fun b =>
      ((hm a ij.1).mul (hm b ij.2)).mul (k := 1) (m := 3) ?_
    refine ChartBound.add (h1 _) ?_
    exact ChartBound.sum fun c => (ht c).right _
  · refine ChartBound.sum fun a => ChartBound.sum fun b => ChartBound.sum fun c => ?_
    exact (((hm a ijk.1).mul (hm b ijk.2.1)).mul (hm c ijk.2.2)).right _

private theorem lifted_degree (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ)
    (i : Fin d) (c : ℝ) (z : (Fin d → ℝ) → BinaryVec)
    (hz : ∀ j, ChartBound (chartDen i τ) 1 3 (fun x => z x j)) (r : Fin 14) :
    ChartBound (chartDen i τ) 3 9 (fun x =>
      binaryFlatten (jet ξ τ D (z x) (angleChart i τ c x i)) r) := by
  let w := fun x => rightShift τ (z x) (angleChart i τ c x i)
  have he (x) : jet ξ τ D (z x) (angleChart i τ c x i) = move (jet ξ τ D 0 0) (w x) := by
    have ho := orbit_right ξ τ ht D 0 (z x) 0 (angleChart i τ c x i)
    rw [planarNormalizedOrbitMatrix_zero,one_mulVec,zero_add,zero_add] at ho
    exact ho
  simp_rw [he]
  refine shift_degree _ w (chartDen_degree i τ) hz ?_ r
  intro a b
  have heq (x) : motion (w x) a b = planarNormalizedOrbitMatrix τ (angleChart i τ c x i) a b := by
    simp only [w, motion, rightShift]
    ring
  simp only [heq, angleChart_self]
  exact (chart_rotation i ht c a b).widen (by decide)

theorem full_chart_degree (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ)
    (c : ℝ) (r : Rows 3) (j : Fin 3) :
    ChartBound (chartDen (2 : Fin 3) τ) 3 9
      (fun x => ((project r ∘ fullMap ξ D τ) ∘ angleChart 2 τ c) x j) := by
  let z := fun x : Fin 3 → ℝ => (fullParam (angleChart 2 τ c x)).1
  refine lifted_degree ξ D ht 2 c z ?_ (r j)
  intro k
  have h (m : Fin 3) (hm : m ≠ 2) : ChartBound (chartDen (2 : Fin 3) τ) 1 3
      (fun x => angleChart 2 τ c x m) := by
    simp only [angleChart_ne hm]
    exact (ChartBound.var m).pad (chartDen_degree 2 τ)
  fin_cases k
  · exact h 0 (by decide)
  · exact h 1 (by decide)

theorem cap_chart_degree (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ)
    (b c : ℝ) (r : Rows 2) (j : Fin 2) :
    ChartBound (chartDen (1 : Fin 2) τ) 3 9
      (fun x => ((project r ∘ capMap ξ D τ b) ∘ angleChart 1 τ c) x j) := by
  let z := fun x : Fin 2 → ℝ =>
    state τ (angleChart 1 τ c x 1) ![angleChart 1 τ c x 0,b]
  refine lifted_degree ξ D ht 1 c z ?_ (r j)
  intro k
  simp only [z, state, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, angleChart_self, angleChart_ne (by decide : (0:Fin 2) ≠ 1)]
  have h := chart_rotation (1 : Fin 2) ht c k
  exact ((h 0).mul (ChartBound.var 0)).add (((h 1).right b).widen (by decide))

#print axioms full_chart_degree
#print axioms cap_chart_degree
end PaperI.PlanarPacket.Projected
