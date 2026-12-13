import PaperILean.OriginalHaarWindowGluing

/-! The original indexed labels retain their weights under the model
normalization. The relative pack applies after composing with the actual
inverse right normalizing factors. -/

noncomputable section
namespace PaperI.FullParentCore
open scoped Classical

def relativeFrame (a g : Fin 6 → ℝ) : Fin 6 → ℝ :=
  originalUpperAffineComp (originalUpperAffineInv a) g

def relativeRegion (a g : Fin 6 → ℝ) (R : ℝ) : Prop :=
  ‖relativeFrame a g‖ ≤ R ∧ ‖originalUpperAffineInv (relativeFrame a g)‖ ≤ R

theorem originalFrame_relative_after_normalization (a g r : Fin 6 → ℝ) :
    relativeFrame a g = originalUpperAffineComp (relativeFrame a (originalUpperAffineComp g r))
      (originalUpperAffineInv r) := by
  unfold relativeFrame
  rw [originalUpperAffineComp_assoc, originalUpperAffineComp_assoc g r,
    (originalUpperAffineComp_inv r).2]
  have h : originalUpperAffineComp g 0 = g := by
    funext i
    fin_cases i <;> simp [originalUpperAffineComp]
  rw [h]

theorem originalFrame_pack_comparison (a g r : Fin 6 → ℝ) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hr : ‖originalUpperAffineInv r‖ ≤ T)
    (h : relativeRegion a (originalUpperAffineComp g r) R) :
    relativeRegion a g (3*(1+R+T+2*R*T)^3) := by
  let L := R+T+2*R*T
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hnorm : ‖relativeFrame a g‖ ≤ L := by
    rw [originalFrame_relative_after_normalization a g r]
    exact originalUpperAffineComp_norm_bound _ _ _ _ hR hT h.1 hr
  have hbase : L ≤ 3*(1+L)^3 := by
    have hpow : 1+L ≤ (1+L)^3 := le_self_pow₀ (by linarith) (by decide)
    linarith
  have hBound : 3*(1+L)^3 = 3*(1+R+T+2*R*T)^3 := by dsimp [L]; ring
  have hinv := originalUpperAffineInv_norm_bound _ L hL hnorm
  refine ⟨(hnorm.trans hbase).trans_eq hBound,?_⟩
  have hInvL : L*(1+L)^2 ≤ 3*(1+L)^3 := by
    nlinarith only [hL,sq_nonneg L,pow_nonneg hL 3]
  exact (hinv.trans hInvL).trans_eq hBound

theorem normalizedLabel_subset_original_pack {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (g r : ι → Fin 6 → ℝ) (a : Fin 6 → ℝ)
    (w : ι → ℝ) {R T Λ : ℝ} {C : ℕ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hr : ∀ j ∈ I, ‖originalUpperAffineInv (r j)‖ ≤ T)
    (hpack : ∀ a L, 2 ≤ L →
      ((I.filter fun j => relativeRegion a (g j) L).card : ℝ) ≤ Λ*L^C) :
    let L := 3*(1+R+T+2*R*T)^3
    let s := I.filter fun j => relativeRegion a (originalUpperAffineComp (g j) (r j)) R
    (s.card : ℝ) ≤ Λ*L^C ∧ ∀ j ∈ s, j ∈ I ∧ (j,w j) ∈ I.image (fun j => (j,w j)) := by
  classical
  dsimp only
  let L := 3*(1+R+T+2*R*T)^3
  have hL' : (1:ℝ) ≤ 1+R+T+2*R*T := by nlinarith only [hR,hT,mul_nonneg hR hT]
  have hL : 2 ≤ L := by
    have hp : (1:ℝ) ≤ (1+R+T+2*R*T)^3 := one_le_pow₀ hL'
    dsimp [L]
    linarith
  have hsub : (I.filter fun j => relativeRegion a (originalUpperAffineComp (g j) (r j)) R) ⊆
      (I.filter fun j => relativeRegion a (g j) L) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1,originalFrame_pack_comparison _ _ _ hR hT (hr j hj.1) hj.2⟩
  refine ⟨(Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hpack a L hL),?_⟩
  intro j hj
  have hin := (Finset.mem_filter.mp hj).1
  exact ⟨hin,Finset.mem_image_of_mem _ hin⟩

end PaperI.FullParentCore
