import Mathlib.MeasureTheory.Integral.Prod
import CubicSumTransfer
import PaperILean.IntegralBridges
import PaperILean.CoarseIncidenceData

/-! II624–635. The two restricted integrals use Borel selectors and
the jointly measurable pieces from the same resolution. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.CubicLocalComparison MeasureTheory
open scoped Classical Matrix.L2OpNorm
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

theorem continuous_section {P X B : Type} [TopologicalSpace P]
    [TopologicalSpace X] [TopologicalSpace B] (g : (P × X) × B → ℝ)
    (hs : Continuous (fun y => g y ^ 2)) (hn : ∀ y, 0 ≤ g y)
    (x : X) (b : B) : Continuous (fun p => g ((p,x),b)) := by
  have h : Continuous g := by
    have he : (fun u => Real.sqrt (g u ^ 2)) = g := funext fun u => Real.sqrt_sq (hn u)
    have hr := hs.sqrt
    rw [he] at hr
    exact hr
  have ht : Continuous (fun p : P => ((p,x),b)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  exact h.comp ht

theorem jet_continuous (c : PhysicalSpace) (B : PositiveFrame) :
    Continuous (fun P : CoefficientSpace 3 => jetTensorHSNorm P c B.val 3) :=
  continuous_section (fun p : (CoefficientSpace 3 × PhysicalSpace) × Matrix (Fin 3) (Fin 3) ℝ =>
    jetTensorHSNorm p.1.1 p.1.2 p.2 3) (continuous_joint 3)
    (fun p => jetTensorHSNorm_nonneg p.1.1 p.1.2 p.2 3) c B.val

#print axioms jet_continuous

theorem hit_measurable (g : Grid θ l u X)
    (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b : ℝ) (hK : 1 ≤ K) (above : Bool) (i : g.Key) :
    MeasurableSet (hit g U a L hL K b above i) := by
  let j := g.label bump i
  have hs := select_measurable g.family (g.label bump) coreRatio
    (fun Q k => passes L hL (cubicThreshold K) b (14*θ) radiusFactor (g.label bump k) Q)
    (fun k => (closed_passes L hL (cubicThreshold K) b (14*θ) radiusFactor (cubicThreshold_pos K hK) (g.label bump k)).measurableSet) i
  have hl : Continuous (fun P : CoefficientSpace 3 => linearJetEuclideanNorm P j.c j.B.val) := by
    apply continuous_linearJetEuclideanNorm_coeff
  have hu := jet_continuous j.c j.B
  cases above
  · exact hs.inter ((measurableSet_le hu.measurable (measurable_const (a := eta K))).inter
      (measurableSet_le hl.measurable (measurable_const (a := small K))))
  · exact hs.inter ((measurableSet_lt (measurable_const (a := eta K)) hu.measurable).inter
      (measurableSet_le hl.measurable (measurable_const (a := K))))

theorem grouped_measurable (g : Grid θ l u X)
    (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b R : ℝ) (hK : 1 ≤ K) (C : ℕ → ℝ)
    (hres : Resolution g U a C R L hL (cubicThreshold K) b)
    (above : Bool) (d : Fin 3 → ℝ) :
    Measurable (grouped g U a L hL K b above d) := by
  have hφ : Measurable (fun p : CoefficientSpace 3 × PhysicalSpace =>
      Complex.exp (Complex.I * (phase p.1 p.2 : ℂ))) :=
    (measurable_const.mul (Complex.measurable_ofReal.comp
      (contDiff_phase_joint (k := 3)).continuous.measurable)).cexp
  obtain ⟨_,_,_,hm,_⟩ := hres
  let s := chosen g L hL K b
  have ha (i : g.Key) :
      Measurable (fun P => (parents g U a (s P) i).value P) :=
    ((hm i).mul hφ).stronglyMeasurable.integral_prod_right' (ν := physicalMeasure) |>.measurable
  rw [show grouped g U a L hL K b above d = _ from
    funext (low_support g U a L hL K b above d)]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hit_measurable g U a L hL K b hK above i) (ha i) measurable_const

#print axioms hit_measurable
#print axioms grouped_measurable
end PaperII.CubicSum
