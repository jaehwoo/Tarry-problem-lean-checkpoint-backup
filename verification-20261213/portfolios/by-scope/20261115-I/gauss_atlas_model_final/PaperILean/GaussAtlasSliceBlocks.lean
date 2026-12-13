import PaperILean.GaussAtlasRetainedActual
import PaperILean.GaussAtlasPhysicalInput

/-! The raw four-row deletion is made on the original input and output
coordinate sets. The remaining square determinant keeps all other rows. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Matrix StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotientInterfaces (nonconstantIndexEquiv zeroIndex)
open IteratedNormalFiltrationBasis (FullIndex)
open scoped BigOperators

abbrev EmbeddingComplement {α : Type} {n : ℕ} (r : Fin n ↪ α) := {a : α // a ∉ Set.range r}

noncomputable instance {α : Type} [Fintype α] {n : ℕ} (r : Fin n ↪ α) : Fintype (EmbeddingComplement r) := by
  classical
  unfold EmbeddingComplement
  infer_instance

private def splitEmbedding {α : Type} {n : ℕ} (r : Fin n ↪ α) : Fin n ⊕ EmbeddingComplement r ≃ α := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range r))

theorem embeddingComplement_count {α : Type} [Fintype α] {n : ℕ} (r : Fin n ↪ α) :
    Fintype.card (EmbeddingComplement r) = Fintype.card α - n := by
  classical
  have he := Fintype.card_congr (Equiv.ofInjective r r.injective)
  rw [Fintype.card_fin] at he
  rw [Fintype.card_subtype_compl,← he]

def sliceComplementEquiv {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
    (r : Fin n ↪ α) (c : Fin n ↪ β) (e : α ≃ β) : EmbeddingComplement r ≃ EmbeddingComplement c := by
  classical
  apply Fintype.equivOfCardEq
  rw [embeddingComplement_count,embeddingComplement_count,Fintype.card_congr e]

def embeddedSliceMatrix {α β : Type} {n : ℕ} (r : Fin n ↪ α) (c : Fin n ↪ β)
    (M : Matrix α β ℝ) : Matrix (EmbeddingComplement r) (EmbeddingComplement c) ℝ :=
  fun a b => M a.val b.val

theorem absolute_atlasDet_reindex {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (e e' : α ≃ β) (M : Matrix α β ℝ) : |atlasDet e M| = |atlasDet e' M| := by
  let t := e.trans e'.symm
  have ht : M.submatrix id e = (M.submatrix id e').submatrix (Equiv.refl α) t := by
    ext a b
    change M a (e b) = M a (e' (e'.symm (e b)))
    rw [Equiv.apply_symm_apply]
  rw [atlasDet,atlasDet,ht,Matrix.abs_det_submatrix_equiv_equiv]

/-- Exactly the embedded rows and columns give the transverse block. The
remaining determinant is the square restriction in the actual free indices. -/
theorem atlasDet_split_embedded_zero {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    {n : ℕ} (r : Fin n ↪ α) (c : Fin n ↪ β) (e : α ≃ β) (M : Matrix α β ℝ)
    (hzero : ∀ i : Fin n, ∀ x : EmbeddingComplement c, M (r i) x.val=0) :
    |atlasDet e M| = |(M.submatrix r c).det| *
      |atlasDet (sliceComplementEquiv r c e) (embeddedSliceMatrix r c M)| := by
  classical
  let E := sliceComplementEquiv r c e
  let R := splitEmbedding r
  let C := splitEmbedding c
  let e' := R.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n)) E).trans C)
  rw [absolute_atlasDet_reindex e e']
  let family := (M.submatrix id e').submatrix R R
  have hMat : family = Matrix.fromBlocks (M.submatrix r c) 0
      (fun a b => M a.val (c b)) ((embeddedSliceMatrix r c M).submatrix id E) := by
    ext a b
    rcases a with a|a <;> rcases b with b|b
    · change M (R (.inl a)) (e' (R (.inl b))) = _
      have he : e' (R (.inl b)) = c b := by simp [e',C,splitEmbedding]
      rw [he]
      rfl
    · change M (R (.inl a)) (e' (R (.inr b))) = 0
      have he : e' (R (.inr b)) = (E b).val := by simp [e',C,splitEmbedding]
      rw [he]
      exact hzero _ (E b)
    · change M (R (.inr a)) (e' (R (.inl b))) = _
      have he : e' (R (.inl b)) = c b := by simp [e',C,splitEmbedding]
      rw [he]
      rfl
    · change M (R (.inr a)) (e' (R (.inr b))) = _
      have he : e' (R (.inr b)) = (E b).val := by simp [e',C,splitEmbedding]
      rw [he]
      rfl
  have hd := congrArg (fun A : Matrix _ _ ℝ => |A.det|) hMat
  change |((M.submatrix id e').submatrix R R).det| =
    |(Matrix.fromBlocks (M.submatrix r c) 0 (fun a b => M a.val (c b))
      ((embeddedSliceMatrix r c M).submatrix id E)).det| at hd
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₁₂,abs_mul] at hd
  exact hd

end PaperI.GaussAtlas
