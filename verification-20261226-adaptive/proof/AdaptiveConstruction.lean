import AdaptivePiecesDerivatives
import AdaptivePacking
import AdaptiveSelection

/-! II559–599. The selection, positive resolution, packing, and derivative
estimates all refer to the same fixed catalogue and same chosen indices.
The passing-core cover and relative comparison still enter as geometric
hypotheses on the catalogue before the greedy rule. -/

noncomputable section
open PaperI PaperII.DifferentialWeight
open scoped Classical Matrix.L2OpNorm
namespace PaperII.Adaptive

/-- Simultaneous all-order bounds with constants fixed before the labels,
coefficient range, pass predicates, amplitude and all variable radii. -/
theorem adaptive_construction (r r₁ L K : ℝ) (hr : 0 < r) (hr₁ : 0 < r₁)
    (hL : r₁ < L) (hK : 1 ≤ K) (hscale : (1 + 2*K)*r ≤ r₁) :
    ∃ C : ℕ → ℝ, (∀ N, 0 < C N) ∧
      ∀ {ι : Type} (J : Finset ι) (j : ι → Label) (pass : CoefficientSpace 3 → ι → Prop)
        (D : Set (CoefficientSpace 3)) (X U : Set PhysicalSpace) (a : PhysicalSpace → ℂ),
      MeasurableSet D → Bornology.IsBounded X →
      SmoothCompactAmplitude a → tsupport a ⊆ U →
      (∀ i, (j i).φ = fixedPhysicalBump r₁ L hr₁ hL) →
      (∀ i, 0 < (j i).ρ ∧ (j i).ρ ≤ 1) →
      (∀ i ∈ J, (j i).c ∈ X) →
      (∀ i, MeasurableSet {P | pass P i}) →
      (∀ P ∈ D, ∀ i ∈ J, pass P i → (j i).ρ * ‖(j i).B.val‖ ≤ 1) →
      (∀ P ∈ D, ∀ x ∈ U, ∃ k ∈ J, pass P k ∧ x ∈ core r (j k)) →
      (∀ P ∈ D, ∀ i ∈ J, pass P i → ∀ k ∈ J, pass P k →
        (frameBall (j i).c L (carrier (j i)).val ∩
         frameBall (j k).c L (carrier (j k)).val).Nonempty →
        ‖(carrier (j i)).val⁻¹ * (carrier (j k)).val‖ ≤ K) →
      let sel := select J j r pass
      (∀ i, MeasurableSet {P | P ∈ D ∧ i ∈ sel P}) ∧
      (∀ i, Measurable (fun p : CoefficientSpace 3 × PhysicalSpace =>
        piece U a j (sel p.1) i p.2)) ∧
      ∀ P ∈ D, (∀ i ∈ sel P, i ∈ J ∧ pass P i) ∧
        PositivePieces J (sel P) j L U a ∧
        (∑ i ∈ sel P, (j i).ρ^3 * (j i).B.val.det) ≤ massBound X r ∧
        (∀ x, (((sel P).filter fun i => x ∈ tsupport (cutoff j i)).card : ℝ) ≤
          overlapBound r L K) ∧
        ∀ (N : ℕ) (A : ℝ), CN a N A → ∀ i ∈ sel P,
          CN (fun v => piece U a j (sel P) i (chartAt (j i) v)) N (C N * A) := by
  let φ := fixedPhysicalBump r₁ L hr₁ hL
  have hφ := fixedPhysicalBump_contDiff r₁ L hr₁ hL
  have hc := fixedPhysicalBump_hasCompactSupport r₁ L hr₁ hL
  choose C hC hder using
    (fun n => piece_derivatives φ hφ hc n K (overlapBound r L K) hK)
  refine ⟨C,hC,?_⟩
  intro ι J j pass D X U a hD hX ha haU he hp hx hm hsize hcover hcmp
  let sel := select J j r pass
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hpL := hr₁.trans hL
  have hrL : r ≤ L := by
    refine le_trans ?_ (hscale.trans hL.le)
    exact le_mul_of_one_le_left hr.le (by linarith)
  have hb (i : ι) : Bump L (j i) := by
    refine ⟨(hp i).1,(hp i).2,?_,?_⟩
    · rw [he i]
      exact fun x => ⟨fixedPhysicalBump_nonneg _ _ _ _ x, fixedPhysicalBump_le_one _ _ _ _ x⟩
    · rw [he i]
      exact fixedPhysicalBump_tsupport_subset _ _ _ _
  have sm (i : ι) : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (j i).φ := by
    rw [he i]
    exact hφ
  have plateau (i : ι) (_hi : i ∈ J) (u : PhysicalSpace) (hu : physicalEuclideanNorm u ≤ r₁) :
      (j i).φ u = 1 := by
    rw [he i]
    exact fixedPhysicalBump_one _ _ _ _ _ hu
  have selm := select_measurable J j r pass hm
  have hcov (P : CoefficientSpace 3) (hP : P ∈ D) (x : PhysicalSpace) (hxu : x ∈ U) :
      ∃ i ∈ sel P, cutoff j i x = 1 := by
    refine select_cover J j r r₁ K pass P hr hk hscale (fun i _ => (hp i).1) plateau
      ?_ (hcover P hP x hxu)
    intro i hi hpi k hki hpk hmeet
    obtain ⟨y,hy,hy'⟩ := hmeet
    exact hcmp P hP i hi hpi k hki hpk ⟨y,
      frameBall_mono_radius _ _ _ _ hr hrL hy, frameBall_mono_radius _ _ _ _ hr hrL hy'⟩
  obtain ⟨hmeas,hpieces⟩ := positive_pieces J j sel D U a L hpL ha haU
    (select_subset J j r pass) (fun i _ => selm i) hb sm hcov
  refine ⟨fun i => hD.inter (selm i),hmeas,?_⟩
  intro P hP
  have mem (i : ι) (hi : i ∈ sel P) := select_mem J j r pass P hi
  have hs (i : ι) (hi : i ∈ sel P) :=
    hsize P hP i (mem i hi).1 (mem i hi).2
  have cmp (i : ι) (hi : i ∈ sel P) (k : ι) (hk' : k ∈ sel P) :=
    hcmp P hP i (mem i hi).1 (mem i hi).2 k (mem k hk').1 (mem k hk').2
  have hd := select_disjoint J j r pass P
  have hov := adaptive_overlap (sel P) j r L K hr hrL hk (fun i _ => hb i) hd cmp
  have mass := adaptive_mass (sel P) j X hX r hr (fun i hi => hx i (mem i hi).1)
    (fun i _ => (hp i).1) hs hd
  refine ⟨mem,hpieces P hP,mass,hov,?_⟩
  intro N A hA
  exact hder N j (sel P) L hpL (fun i _ => he i) (fun i _ => hb i)
    hov cmp hs U a A (hpieces P hP).lower ha haU hA

#print axioms adaptive_construction
end PaperII.Adaptive
