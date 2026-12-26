import ThinDomain
import IncPackCatalogue
import IncRegStopRQ

/-! I303–340, I442–467. The original affine labels need no distinguished
net or orientation chart. Compare their actual ordered spectra and
transport the three relative bounds within each RQ bin. -/
noncomputable section
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.Incidence
open OriginalNets RegularCorrectionPacking GlobalChart

variable {κ : Type} {d ℓ : Fin 3 → ℝ} {B : PositiveFrame} {c : PhysicalSpace}
    {g : Gp} {A : Matrix (Fin 3) (Fin 3) ℝ}

def OriginalShape (d : Fin 3 → ℝ) (B : PositiveFrame) : Prop :=
  ∃ f : Fin 3 → ℝ, HasFrameSingularValues B f ∧ f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧
    ∀ i, d i / 4 < f i ∧ f i ≤ d i

theorem OriginalShape.representative (hs : OriginalShape d B)
    (h : IncFrame.Data ℓ c B.val g A) : GenuineShape ℓ d g := by
  obtain ⟨e,he,he01,he12,hb⟩ := hs
  have hp : 0 < (Matrix.diagonal ℓ * originalUpperLinearMatrix g).det := by
    rw [Matrix.det_mul, IncFrame.upper_det, mul_one]
    exact IncFrame.diag_pos h.pos
  let C : PositiveFrame := ⟨_,hp⟩
  obtain ⟨f,_,hf01,hf12,hf⟩ := exists_ordered_frameSingularValues C
  have hc : C.val = B.val * A⁻¹ := h.linear.symm
  have hu := IncFrame.singular_product_le he hf he01 he12 hf01 hf12 hc h.inverse
  have hl := IncFrame.singular_product_le hf he hf01 hf12 he01 he12 h.full_factor h.norm
  refine ⟨C,f,rfl,hf,hf01,hf12,?_⟩
  intro i
  exact ⟨by linarith only [(hb i).1,hl i],
    (by simpa only [one_mul] using hu i : f i ≤ e i).trans (hb i).2⟩

def OriginalPacking [Fintype κ] (c : κ → PhysicalSpace) (B : κ → PositiveFrame)
    (Λ : ℝ) : Prop :=
  ∀ i, ∀ M : ℝ, 2 ≤ M →
    ((Finset.univ.filter (fun j =>
      ‖(B i).val⁻¹ * (B j).val‖ ≤ M ∧ ‖((B i).val⁻¹ * (B j).val)⁻¹‖ ≤ M ∧
      physicalEuclideanNorm ((B i).val⁻¹ *ᵥ (c j - c i)) ≤ M)).card : ℝ) ≤ Λ * M^24

theorem OriginalPacking.bins [Fintype κ] {c : κ → PhysicalSpace} {B : κ → PositiveFrame}
    {Λ : ℝ} (hp : OriginalPacking c B Λ) {ρ : Type} (q : κ → ρ) (diag : ρ → Fin 3 → ℝ)
    (g : κ → Gp) (A : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (hf : ∀ j, IncFrame.Data (diag (q j)) (c j) (B j).val (g j) (A j)) :
    BinPacking q g Finset.univ (Λ * 2^24) 24 := by
  intro i _ M hM
  have h := hp i (2*M) (by linarith)
  rw [mul_pow, ← mul_assoc] at h
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) h
  intro j hj
  obtain ⟨hmem,hq,hr⟩ := Finset.mem_filter.mp hj
  have hy := hf j
  rw [hq] at hy
  exact Finset.mem_filter.mpr ⟨hmem,(hf i).relative_bounds hy hr⟩

theorem OriginalShape.bounds (hs : OriginalShape d B) (hd : 0 < d 0) (hd1 : ∀ i, d i ≤ 1) :
    ‖B.val⁻¹‖ ≤ (d 0 / (2:ℝ)^2)⁻¹ ∧ ‖B.val‖ ≤ (2:ℝ)^2 := by
  obtain ⟨e,he,h01,h12,hb⟩ := hs
  obtain ⟨O,V,hB⟩ := frame_specialOrthogonal_singular_decomposition B e he
  have hp := hasFrameSingularValues_pos _ _ he
  have hi : (Matrix.diagonal e)⁻¹ = Matrix.diagonal (fun i => (e i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hp _).ne']
  have hO := orthogonal_matrix_opNorm _ (rotationMatrix_orthogonal O)
  have hV := orthogonal_matrix_opNorm _ (rotationMatrix_orthogonal V)
  have hsandwich {Q R X : Matrix (Fin 3) (Fin 3) ℝ} (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1) :
      ‖Q*X*R‖ ≤ ‖X‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [hR,mul_one]
    exact (norm_mul_le _ _).trans_eq (by rw [hQ,one_mul])
  rw [hB]
  constructor
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hi,
      ← Matrix.transpose_nonsing_inv,
      Matrix.inv_eq_right_inv (rotationMatrix_orthogonal V), Matrix.transpose_transpose,
      Matrix.inv_eq_right_inv (rotationMatrix_orthogonal O), ← Matrix.mul_assoc]
    refine (hsandwich hV ((matrix_transpose_opNorm _).trans hO)).trans
      (positive_diagonal_opNorm_le _ _ (by positivity) ?_)
    intro i
    refine ⟨(inv_pos.mpr (hp i)).le, (inv_le_inv₀ (hp i) (by positivity)).mpr ?_⟩
    have h0 := orderedComparison_monotone e h01 h12 (Fin.zero_le i)
    linarith only [(hb 0).1,h0]
  · refine (hsandwich hO ((matrix_transpose_opNorm _).trans hV)).trans
      (positive_diagonal_opNorm_le _ _ (by norm_num) ?_)
    exact fun i => ⟨(hp i).le, ((hb i).2.trans (hd1 i)).trans (by norm_num)⟩

theorem original_bins (hd : ∀ i, 0 < d i) (hd1 : ∀ i, d i ≤ 1)
    (c : κ → PhysicalSpace) (B : κ → PositiveFrame) (hs : ∀ i, OriginalShape d (B i)) :
    ∃ (q : κ → Alphabet (d 0) 2) (g : κ → Gp) (A : κ → Matrix (Fin 3) (Fin 3) ℝ),
      ∀ j, IncFrame.Data (diagonal (d 0) 2 (q j)) (c j) (B j).val (g j) (A j) :=
  IncFrame.family (l:=2) (hd 0) c (fun j => (B j).val) (fun j => (B j).property.ne')
    (fun j => ((hs j).bounds (hd 0) hd1).1) (fun j => ((hs j).bounds (hd 0) hd1).2)

#print axioms original_bins
#print axioms OriginalPacking.bins
end PaperI.Incidence
