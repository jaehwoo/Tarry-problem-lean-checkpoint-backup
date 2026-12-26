import AdaptiveBins

/-! II580–593. Use the same orientation nets in every radius bin and the
lattice with mesh θ r / 2 in each physical frame. The index includes the bin. -/
noncomputable section
open PaperI PaperII.DifferentialWeight
open scoped Matrix.L2OpNorm
namespace PaperII.Adaptive

abbrev Idx (L θ : ℝ) (hL : 0 < L) := Σ _ : ℕ, CoarseAffineIndex L θ hL

structure Grid (θ l u : ℝ) (X : Set PhysicalSpace) where
  L : ℝ
  hL : 0 < L
  hθ : 0 < θ
  hu : 0 < u
  hX : Bornology.IsBounded X
  nets : CoarseOrientationFamily L θ hL

namespace Grid
variable {θ l u : ℝ} {X : Set PhysicalSpace} (g : Grid θ l u X)

def pitch (n : ℕ) := (1/2:ℝ) * θ * scale u n
-- The mesh does not depend on the phase.
include g in
theorem pitch_pos (n : ℕ) : 0 < pitch (θ := θ) (u := u) n :=
  mul_pos (mul_pos (by norm_num) g.hθ) (scale_pos g.hu n)

abbrev Key := Idx g.L θ g.hL

def family : Finset g.Key :=
  (bins l u).sigma (fun n => coarseAffineCatalogue g.L θ g.hL g.nets
    (pitch (θ := θ) (u := u) n) (g.pitch_pos n) X g.hX)

def label (φ : PhysicalSpace → ℝ) (j : g.Key) : Label :=
  ⟨coarseIndexCenter g.L θ g.hL (pitch (θ := θ) (u := u) j.1) j.2,
   coarseIndexFrame g.L θ g.hL j.2, scale u j.1, φ⟩

theorem label_bounds (φ : PhysicalSpace → ℝ) (hu : u ≤ 1) (j : g.Key) :
    0 < (g.label φ j).ρ ∧ (g.label φ j).ρ ≤ 1 ∧
      (g.label φ j).ρ * ‖(g.label φ j).B.val‖ ≤ 1 := by
  have hp := scale_pos g.hu j.1
  have hs : scale u j.1 ≤ 1 :=
    (div_le_self g.hu.le (one_le_pow₀ (n := j.1) (by norm_num : (1:ℝ) ≤ 2))).trans hu
  exact ⟨hp,hs,(mul_le_of_le_one_right hp.le
    (coarseIndexFrame_opNorm_le_one g.L θ g.hL j.2)).trans hs⟩

theorem label_mem (φ : PhysicalSpace → ℝ) (j : g.Key) (hj : j ∈ g.family) :
    (g.label φ j).c ∈ X ∧ j.1 ∈ bins l u ∧ (g.label φ j).ρ = scale u j.1 := by
  obtain ⟨hn,hj'⟩ := Finset.mem_sigma.mp hj
  exact ⟨coarseIndexCenter_mem g.L θ g.hL g.nets _ (g.pitch_pos j.1) X g.hX _ hj',hn,rfl⟩

def Approximates (φ : PhysicalSpace → ℝ) (x : PhysicalSpace)
    (B : PositiveFrame) (ρ : ℝ) (i : g.Key) : Prop :=
  let j := g.label φ i
  (∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Q.transpose = 1 ∧ Q.det = 1 ∧
    ‖j.B.val⁻¹ * (B.val * Q) - 1‖ ≤ 5*θ) ∧
  (ρ ≤ j.ρ ∧ j.ρ ≤ 2 * ρ) ∧ x ∈ frameBall j.c (θ*j.ρ) j.B.val ∧
  physicalEuclideanNorm (B.val⁻¹.mulVec (j.c-x)) ≤ 4 * θ * ρ

theorem approximate (φ : PhysicalSpace → ℝ) {x : PhysicalSpace} {B : PositiveFrame}
    {ρ : ℝ} (hl : 0 < l) (hr : l ≤ ρ) (hr' : ρ ≤ u)
    (hcov : ∀ n ∈ bins l u, CoarseAffineFrameCovered g.L θ g.hL g.nets
      (pitch (θ := θ) (u := u) n) (g.pitch_pos n) X g.hX B x) :
    ∃ i ∈ g.family, g.Approximates φ x B ρ i := by
  obtain ⟨n,hn,hlo,hhi⟩ := bin_cover hl hr hr'
  obtain ⟨j,hj,Q,hQ,hd,he,hc,hb⟩ := hcov n hn
  have hp := scale_pos g.hu n
  refine ⟨⟨n,j⟩,Finset.mem_sigma.mpr ⟨hn,hj⟩,⟨Q,hQ,hd,he⟩,⟨hlo,hhi⟩,?_,?_⟩
  · exact frameBall_of_lattice_center_error (coarseIndexFrame g.L θ g.hL j) x _
      (1/2) θ (scale u n) θ (by norm_num) g.hθ hp g.hθ (by linarith [g.hθ]) hc
  · have hs : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    refine hb.trans ((mul_le_mul_of_nonneg_right hs (g.pitch_pos n).le).trans ?_)
    unfold pitch
    nlinarith [mul_le_mul_of_nonneg_left hhi g.hθ.le, mul_pos g.hθ (hl.trans_le hr)]

#print axioms label_bounds
#print axioms label_mem
#print axioms approximate
