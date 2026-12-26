import AdaptiveCarrier

/-! Paper II 586–599. Test the minimizing ellipsoid and the adaptive radius,
then apply the fixed-order greedy rule to the scaled carriers. -/
open PaperI PaperII.DifferentialWeight
open scoped Classical
noncomputable section
namespace PaperII.Adaptive

variable {ι : Type*}

def core (r₀ : ℝ) (j : Label) : Set PhysicalSpace :=
  frameBall j.c r₀ (carrier j).val

/-- The order is fixed on the entire family, independently of P. -/
def select (J : Finset ι) (j : ι → Label) (r₀ : ℝ)
    (pass : CoefficientSpace 3 → ι → Prop) (P : CoefficientSpace 3) : Finset ι :=
  (greedyCoreSelection (fun i => core r₀ (j i)) pass J.toList P).toFinset

theorem select_mem (J : Finset ι) (j : ι → Label) (r₀ : ℝ)
    (pass : CoefficientSpace 3 → ι → Prop) (P : CoefficientSpace 3) {i : ι}
    (hi : i ∈ select J j r₀ pass P) : i ∈ J ∧ pass P i := by
  have h := greedyCoreSelection_mem (fun k => core r₀ (j k)) pass J.toList P
    (List.mem_toFinset.mp hi)
  exact ⟨Finset.mem_toList.mp h.1,h.2⟩

theorem select_subset (J : Finset ι) (j : ι → Label) (r₀ : ℝ)
    (pass : CoefficientSpace 3 → ι → Prop) (P : CoefficientSpace 3) :
    select J j r₀ pass P ⊆ J :=
  fun _ hi => (select_mem J j r₀ pass P hi).1

theorem select_measurable (J : Finset ι) (j : ι → Label) (r₀ : ℝ)
    (pass : CoefficientSpace 3 → ι → Prop)
    (hp : ∀ i, MeasurableSet {P | pass P i}) (i : ι) :
    MeasurableSet {P | i ∈ select J j r₀ pass P} := by
  simp only [select,List.mem_toFinset]
  exact greedyCoreSelection_measurable_mem _ _ hp J.toList i

theorem select_disjoint (J : Finset ι) (j : ι → Label) (r₀ : ℝ)
    (pass : CoefficientSpace 3 → ι → Prop) (P : CoefficientSpace 3) :
    ((select J j r₀ pass P : Finset ι) : Set ι).PairwiseDisjoint (fun i => core r₀ (j i)) := by
  intro i hi k hk hne
  have h := greedyCoreSelection_pairwise (fun u => core r₀ (j u)) pass J.toList P
  exact h.forall (fun _ _ h' => h'.symm) (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hk) hne

/-- A passing core meeting x need not survive. In either case there is a
retained core meeting this passing core, including self-intersection. -/
theorem select_meets (J : Finset ι) (j : ι → Label) (r₀ : ℝ)
    (pass : CoefficientSpace 3 → ι → Prop) (P : CoefficientSpace 3)
    (k : ι) (hk : k ∈ J) (hpk : pass P k) (hne : (core r₀ (j k)).Nonempty) :
    ∃ i ∈ select J j r₀ pass P, (core r₀ (j i) ∩ core r₀ (j k)).Nonempty := by
  rcases greedyCoreSelection_maximal (fun i => core r₀ (j i)) pass J.toList P k
      (Finset.mem_toList.mpr hk) hpk with h | ⟨i,hi,hd⟩
  · exact ⟨k,List.mem_toFinset.mpr h,by simpa only [Set.inter_self] using hne⟩
  · exact ⟨i,List.mem_toFinset.mpr hi, Set.not_disjoint_iff_nonempty_inter.mp hd⟩

open scoped Matrix.L2OpNorm

/-- The plateau dilation is chosen after the fixed comparison constant K.
Only passing cores need to be compared, without a bound on their side ratios. -/
theorem select_cover (J : Finset ι) (j : ι → Label) (r₀ r₁ K : ℝ)
    (pass : CoefficientSpace 3 → ι → Prop) (P : CoefficientSpace 3)
    (hr : 0 < r₀) (hK : 0 < K) (hscale : (1 + 2*K)*r₀ ≤ r₁)
    (hρ : ∀ i ∈ J, 0 < (j i).ρ)
    (hφ : ∀ i ∈ J, ∀ u, physicalEuclideanNorm u ≤ r₁ → (j i).φ u = 1)
    (hcmp : ∀ i ∈ J, pass P i → ∀ k ∈ J, pass P k →
      (core r₀ (j i) ∩ core r₀ (j k)).Nonempty →
      ‖(carrier (j i)).val⁻¹ * (carrier (j k)).val‖ ≤ K)
    {x : PhysicalSpace} (hx : ∃ k ∈ J, pass P k ∧ x ∈ core r₀ (j k)) :
    ∃ i ∈ select J j r₀ pass P, affineBump (j i).φ (j i).c (j i).ρ (j i).B x = 1 := by
  obtain ⟨k,hk,hpk,hxk⟩ := hx
  obtain ⟨i,hi,he⟩ := select_meets J j r₀ pass P k hk hpk ⟨x,hxk⟩
  obtain ⟨hij,hpi⟩ := select_mem J j r₀ pass P hi
  have hx' := frameBall_intersection_capture (j i).c (j k).c (carrier (j i)) (carrier (j k))
    r₀ K hr hK (hcmp i hij hpi k hk hpk he) he hxk
  have hr₁ : 0 < r₁ := lt_of_lt_of_le (by positivity) hscale
  refine ⟨i,hi,affineBump_one_on_plateau (j i).φ r₁ hr₁ (hφ i hij) (j i).c (j i).ρ
    (hρ i hij) (j i).B ?_⟩
  apply frameBall_subset_closed
  rw [← carrier_ball _ r₁ (hρ i hij)]
  exact frameBall_mono_radius _ _ _ _ (by positivity) hscale hx'

#print axioms select_mem
#print axioms select_subset
#print axioms select_measurable
#print axioms select_disjoint
#print axioms select_meets
#print axioms select_cover
end PaperII.Adaptive
