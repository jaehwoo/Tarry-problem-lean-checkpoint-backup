import WeightedEstimate

/-! Paper II, II569–576 and II595–599. Positive partition of the physical
amplitude on the same Borel subfamily for which there is a plateau cover.
The supporting frames are the actual adaptive dilations. -/

noncomputable section
open PaperI PaperII.DifferentialWeight
open scoped Classical
namespace PaperII.Adaptive

variable {ι : Type*}

/-- The same physical cutoffs as those integrated in the weights at II531. -/
def cutoff (j : ι → Label) (i : ι) : PhysicalSpace → ℝ :=
  affineBump (j i).φ (j i).c (j i).ρ (j i).B

/-- The formula at II597, including its two zero-extension conventions. -/
def piece (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (j : ι → Label) (s : Finset ι) (i : ι) : PhysicalSpace → ℂ :=
  finiteNormalizedAmplitude U a s (cutoff j) i

theorem sum_lower {s : Finset ι} {j : ι → Label} {L : ℝ}
    (hb : ∀ i, Bump L (j i)) {x : PhysicalSpace}
    (hcover : ∃ i ∈ s, cutoff j i x = 1) :
    1 ≤ finiteBumpSum s (cutoff j) x := by
  obtain ⟨i,hi,hone⟩ := hcover
  rw [← hone]
  exact Finset.single_le_sum (f := fun k => cutoff j k x) (fun k _ =>
    (affineBump_range _ (hb k).range _ _ _ x).1) hi

/-- The positivity assertions use the whole selected family, before restricting
the linear jet. The absolute reconstruction sums over the original catalogue.
The norm inequality has constant one. -/
structure PositivePieces (J s : Finset ι) (j : ι → Label) (L : ℝ)
    (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ) : Prop where
  lower : ∀ x ∈ U, 1 ≤ finiteBumpSum s (cutoff j) x
  smooth : ∀ i, SmoothCompactAmplitude (piece U a j s i)
  support : ∀ i, tsupport (piece U a j s i) ⊆
    tsupport a ∩ frameBall (j i).c (L * (j i).ρ) (j i).B.val
  absent : ∀ i, i ∉ s → ∀ x, piece U a j s i x = 0
  reconstruction : ∀ x, a x = ∑ i ∈ s, piece U a j s i x
  absolute : ∀ x, ∑ i ∈ J, ‖piece U a j s i x‖ = ‖a x‖
  domination : ∀ i x, ‖piece U a j s i x‖ ≤ ‖a x‖ * cutoff j i x

/-- II569–575 and II595–599. No regularity of the choice of frames as a
function of the coefficients is needed beyond Borel membership in a fixed list.
The joint measurability conclusion holds even outside the covered coefficient
set D, where we assert no reconstruction. -/
theorem positive_pieces (J : Finset ι) (j : ι → Label) (sel : CoefficientSpace 3 → Finset ι)
    (D : Set (CoefficientSpace 3)) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (ha : SmoothCompactAmplitude a) (haU : tsupport a ⊆ U)
    (hsel : ∀ P, sel P ⊆ J) (hm : ∀ i ∈ J, MeasurableSet {P | i ∈ sel P})
    (hb : ∀ i, Bump L (j i)) (hφ : ∀ i, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (j i).φ)
    (hcover : ∀ P ∈ D, ∀ x ∈ U, ∃ i ∈ sel P, cutoff j i x = 1) :
    (∀ i, Measurable (fun p : CoefficientSpace 3 × PhysicalSpace =>
      piece U a j (sel p.1) i p.2)) ∧
    ∀ P ∈ D, PositivePieces J (sel P) j L U a := by
  have hsm (i : ι) : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (cutoff j i) :=
    affineBump_contDiff _ (hφ i) _ _ _
  have hsub : Function.support a ⊆ U := (subset_tsupport a).trans haU
  have hn (i : ι) (x : PhysicalSpace) : 0 ≤ cutoff j i x :=
    (affineBump_range _ (hb i).range _ _ _ x).1
  constructor
  · intro i
    apply finiteNormalizedAmplitude_measurable_of_support U a ha.1.continuous.measurable hsub
      sel J (cutoff j) hsel _ (fun k => (hsm k).continuous.measurable) i
    intro k
    by_cases hk : k ∈ J
    · exact hm k hk
    · have he : {P | k ∈ sel P} = ∅ := by
        ext P
        exact ⟨fun h => (hk (hsel P h)).elim, fun h => False.elim h⟩
      rw [he]
      exact MeasurableSet.empty
  intro P hP
  have lower (x : PhysicalSpace) (hx : x ∈ U) := sum_lower hb (hcover P hP x hx)
  have pos (x : PhysicalSpace) (hx : x ∈ U) := zero_lt_one.trans_le (lower x hx)
  have nz (x : PhysicalSpace) (hx : x ∈ U) := (pos x hx).ne'
  refine ⟨lower, finiteNormalizedAmplitude_smoothCompact U a _ _ ha haU (fun i _ => hsm i) nz,
    ?_, ?_, ?_, ?_, finiteNormalizedAmplitude_norm_le U a _ _ hn lower⟩
  · intro i x hx
    obtain ⟨hx₁,hx₂⟩ := finiteNormalizedAmplitude_tsupport_subset U a (sel P) (cutoff j) i hx
    exact ⟨hx₁,affineBump_tsupport_subset _ L hL (hb i).support _ _ (hb i).pos _ hx₂⟩
  · intro i hi x
    simp [piece,finiteNormalizedAmplitude,hi]
  · intro x
    exact (finiteNormalizedAmplitude_reconstruction U a _ _ hsub nz x).symm
  · intro x
    exact (finiteNormalizedAmplitude_norm_sum_over_fixed U a _ _ _ (hsel P) x).trans
      (finiteNormalizedAmplitude_absolute_reconstruction U a _ _ hsub (fun i _ => hn i) pos x)

#print axioms sum_lower
#print axioms positive_pieces
end PaperII.Adaptive
