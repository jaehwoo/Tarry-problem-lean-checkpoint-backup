import PaperILean.GaussAtlasUniformNearModel
import Mathlib.Topology.Instances.Matrix

/-! Actual coefficient-map continuation off the normalized slice. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set Metric CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology

private theorem eventually_contDiffAt_nat {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ} {f : E → F} {x : E}
    (h : ContDiffAt ℝ N f x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ N f y := by
  obtain ⟨s,hs,hxs,hf⟩ := h.contDiffOn' (m := (N : WithTop ℕ∞)) le_rfl (by simp)
  have h : ContDiffOn ℝ N f s := by
    simpa only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] using hf
  exact (hs.eventually_mem hxs).mono fun y hy => (h y hy).contDiffAt (hs.mem_nhds hy)

private theorem ambientTaylorJacobianEntry_continuousAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E × Tangent → ℝ) (i j : ℕ) (q R : E) (hS : ContDiffAt ℝ (i+j+2 : ℕ) S (q,0)) :
    ContinuousAt (fun q' => ambientTaylorJacobianEntry S i j q' R) q := by
  let v := mixedSlots i j R
  let α := ((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹
  have hT : ContinuousAt (fun q' : E => iteratedFDeriv ℝ (i+j+1) S (q',0)) q := by
    have h := hS.iteratedFDeriv_right (m := 0) (i := i+j+1)
      (by simp only [zero_add]; exact coe_order_le (Nat.le_succ _))
    have hI : ContinuousAt (fun x : E => (x,(0:Tangent))) q := continuousAt_id.prodMk continuousAt_const
    exact h.continuousAt.comp_of_eq hI rfl
  have hv : ContinuousAt (fun q' : E => α * iteratedFDeriv ℝ (i+j+1) S (q',0) v) q :=
    continuousAt_const.mul ((continuous_eval_const v).continuousAt.comp hT)
  have he : ∀ᶠ q' : E in 𝓝 q, ContDiffAt ℝ (i+j+2 : ℕ) S (q',0) :=
    (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : E => (0:Tangent)) q)).eventually
      (eventually_contDiffAt_nat hS)
  apply hv.congr
  filter_upwards [he] with q' hq'
  exact (mixedTaylor_coefficient_tensor S q' R i j (hq'.of_le (coe_order_le (Nat.le_succ _)))).symm

theorem normalizedGaussComparison_jointRows {k n : ℕ} {C Y : FullCoefficients k × Tangent → ℝ} {H : ℝ}
    {W : Set (GaussParameters k (GaussData (2*k)))} (hW : NormalizedGaussComparison k n C Y H W)
    {q : GaussParameters k (GaussData (2*k))} (hq : q ∈ W) (r : Rows k) :
    ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k n r.1.val C Y) (q,0) := by
  obtain ⟨D,_,e,h⟩ := actualGauss_JointJetBound k n r.1.val
  exact (h q.1 q.2 H C Y hW.Hbound (hW.parameters q hq) (hW.seedCenter q hq) (hW.graphCenter q hq)
    (hW.gaussCenter q hq) (hW.graphSmooth q hq) (hW.gaussSmooth q hq)
    (hW.graphRoot q hq) (hW.gaussRoot q hq) (hW.normalNonzero q hq) (hW.normalInverse q hq)
    (hW.curvatureNonzero q hq) (hW.curvatureInverse q hq)).1

theorem externalGaussJacobian_continuousAt {k n : ℕ} (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (q : GaussParameters k (GaussData (2*k))) (V : FullIndex k → FullCoefficients k)
    (hS : ∀ r : Rows k, ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k n r.1.val C Y) (q,0)) :
    ContinuousAt (fun z => externalGaussJacobian k n w C Y z V) q := by
  rw [continuousAt_pi]
  intro r
  rw [continuousAt_pi]
  intro c
  exact ambientTaylorJacobianEntry_continuousAt (parametricAtlasRow k n r.1.val C Y) _ _ q (V c,0)
    ((hS r).of_le (coe_order_le (Nat.add_le_add_right (rowPair_totalOrder w r) 2)))

/-- The full determinant is bounded below in an open complete-coefficient
neighborhood, including perturbations transverse to the physical slice.
This qualitative neighborhood does not enter the explicit normalized
comparison radius. -/
theorem externalGaussJacobian_ambient_neighborhood {k m : ℕ} (w : Bool)
    (C Y : FullCoefficients k × Tangent → ℝ)
    (q : GaussParameters k (GaussData (2*k))) (V : FullIndex k → FullCoefficients k)
    (hS : ∀ r : Rows k, ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k (m-1) r.1.val C Y) (q,0))
    (δ : ℝ) (hδ : 0 < δ)
    (hDet : δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k (m-1) w C Y q V)|) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' ∈ ball q ε,
      let J := externalGaussJacobian k (m-1) w C Y q' V
      δ/2 ≤ |atlasDet (coefficientGauge k) J| ∧
      ∀ (r : Rows k) (c : FullIndex k),
        J r c = fderiv ℝ (fun P => fullGaussAtlas k m w C Y (fixedGaussSeed k (2*k) q'.2)
          (fixedGaussReference (2*k) q'.2) P r) q'.1 (V c) := by
  let J := fun z => externalGaussJacobian k (m-1) w C Y z V
  let g := fun z => |atlasDet (coefficientGauge k) (J z)|
  have hJ := externalGaussJacobian_continuousAt w C Y q V hS
  have hT : ContinuousAt (fun z => (J z).submatrix id (coefficientGauge k)) q := by
    rw [continuousAt_pi]
    intro r
    rw [continuousAt_pi]
    intro c
    exact (continuousAt_pi.mp (continuousAt_pi.mp hJ r) (coefficientGauge k c))
  have hDetC : Continuous (fun A : Matrix (Rows k) (Rows k) ℝ => A.det) := continuous_id.matrix_det
  have hg : ContinuousAt g q := (hDetC.continuousAt.comp hT).abs
  have hOpen : ∀ᶠ z in 𝓝 q, δ/2 ≤ g z :=
    (hg.eventually (lt_mem_nhds (show δ/2 < g q by linarith))).mono fun _ hz => hz.le
  have hNear : ∀ r : Rows k, ∀ᶠ z in 𝓝 q, ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k (m-1) r.1.val C Y) (z,0) := by
    intro r
    exact (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : GaussParameters k (GaussData (2*k)) => (0:Tangent)) q)).eventually
      (eventually_contDiffAt_nat (hS r))
  have hRows : ∀ᶠ z in 𝓝 q, ∀ r : Rows k, ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k (m-1) r.1.val C Y) (z,0) :=
    Filter.eventually_all.mpr hNear
  obtain ⟨ε,hε,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hOpen.and hRows)
  refine ⟨ε,hε,fun q' hq' => ⟨(hBall q' hq').1,?_⟩⟩
  intro r c
  exact externalGaussJacobian_entry rfl w C Y q'.1 q'.2 V r c
    (((hBall q' hq').2 r).of_le (coe_order_le (Nat.le_succ _)))

end PaperI.GaussAtlas

