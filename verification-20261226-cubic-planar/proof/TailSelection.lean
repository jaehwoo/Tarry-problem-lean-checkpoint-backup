import TailInputs
/-! II624–665. The actual selected amplitudes of Proposition 3.13
populate every field of ResolutionData. All estimates use the same list. -/
open PaperI PaperII.Adaptive PaperII.CubicLocalComparison
open scoped Classical Matrix.L2OpNorm
noncomputable section
namespace PaperII.AdaptiveTail

def parameters (X : Set PhysicalSpace) (C₀ b M : ℝ) (hC₀ : 2 ≤ C₀) (hb : 0 < b)
    (hM : 0 ≤ M) : Bounds where
  C₀ := C₀
  A := 2
  M := 20
  b := b/radiusFactor
  D := b
  H := 2
  Bamp := M
  V := max 0 (massBound X coreRatio)
  hc := by linarith
  ha := by norm_num
  hm := by norm_num
  hb := div_pos hb (by norm_num [radiusFactor])
  hd := hb
  hh := by norm_num
  hf := hM
  hv := le_max_left _ _

theorem thresholds (K : ℝ) : eta K = cubicThreshold K := by
  unfold eta cubicThreshold
  rw [neg_div]

variable {X : Set PhysicalSpace} {θ l u : ℝ}

def chosen (g : Grid θ l u X) (L : ℝ) (hL : 0 < L) (K b : ℝ)
    (P : CoefficientSpace 3) :=
  select g.family (g.label bump) coreRatio
    (fun Q i => passes L hL (cubicThreshold K) b (14*θ) radiusFactor (g.label bump i) Q) P

def parents (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (s : Finset g.Key) (i : g.Key) : Parent :=
  let j := g.label bump
  ⟨(j i).c, (j i).B, (j i).ρ, piece U a j s i⟩

theorem tail_on_grid (X U : Set PhysicalSpace) (C₀ b : ℝ) (hC₀ : 2 ≤ C₀) (hb : 0 < b)
    (C : ℕ → ℝ) (N : ℕ) (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (M : ℝ) (hM : 0 ≤ C N * M) (hd : CN a N M) :
    let q := parameters X C₀ b (C N * M) hC₀ hb hM
    ∃ D : ℝ, 0 < D ∧
    ∀ (CX R K θ l : ℝ) (_ : q.K₀ ≤ K) (_ : 1 ≤ Real.log (CX * R)),
    let L := cubicRegularization CX C₀ R K
    ∀ (hL : 0 < L) (g : Grid θ l (topRadius b L (cubicThreshold K)) X),
    Resolution g U a C R L hL (cubicThreshold K) b →
    ∀ (P : CoefficientSpace 3), coefficientEuclideanNorm P ≤ 2*R →
    (∀ x ∈ X, total P x (minimizingFrame P x L hL) ≤ 20) →
    ∀ {δ : Type*} [Fintype δ] [DecidableEq δ] (shape : g.Key → δ),
    let s := chosen g L hL K b P
    ‖amplitudeIntegral a P - fullGroups g.family s shape (parents g U a s) K P‖ ≤
      D * (K ^ ((1:ℝ)/12) / Real.log (CX * R)) ^ (-(N : ℤ)) := by
  intro q
  obtain ⟨D,hD,ht⟩ := adaptive_linear_tail q N
  refine ⟨D,hD,?_⟩
  intro CX R K t l hK hw L hL g hres P hP hjets δ _ _ shape s
  let j := g.label bump
  obtain ⟨hloc,hcut,_,_,hr⟩ := hres
  obtain ⟨hmem,hpieces,hm,_,hder⟩ := hr P hP
  have hs : s ⊆ g.family := fun i hi => (hmem i hi).1
  refine ht g.family s shape (parents g U a s) (fun x => minimizingFrame P x L hL)
    a (Adaptive.cutoff j) 1 K R CX P hK hw hs ha.2 ?_ hpieces.reconstruction
    (hm.trans (le_max_right _ _))
  intro i hi
  obtain ⟨hiJ,hpass,hf,hg⟩ := hmem i hi
  obtain ⟨hx,_,_,_,hu⟩ := hloc i hiJ
  have jet := (total_eq P (j i).c _).symm.trans_le (hjets _ hx)
  refine ⟨relative_two _ _ (hf.trans (by norm_num)), relative_two _ _ hg, jet,
    scale_pos g.hu i.1, ?_, ?_, (hpieces.smooth i).1, ?_, hcut i, ?_⟩
  · change b/radiusFactor * Real.sqrt L /
        (eta K + minimizingNorm L hL 3 (P,(j i).c)) ≤ (j i).ρ
    rw [thresholds]
    refine le_trans (le_of_eq ?_) hpass.2.1
    unfold radius
    ring
  · change (j i).ρ ≤ b * Real.sqrt L / eta K
    rw [thresholds]
    exact hu
  · intro x
    rw [one_mul]
    exact hpieces.domination i x
  · intro z n hn
    exact hder N M hd i hi n hn z

#print axioms thresholds
#print axioms tail_on_grid
end PaperII.AdaptiveTail
