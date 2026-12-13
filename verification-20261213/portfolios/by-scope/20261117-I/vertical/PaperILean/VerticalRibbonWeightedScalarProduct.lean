import PaperILean.VerticalRibbonBoxes
import PaperILean.ScalarBlockAssembly
import PaperILean.ParentScalarRowCounts

/-! The complete weighted scalar roster and the two independent parent
amplitude adjustments in the vertically long orientation. -/

noncomputable section
namespace PaperI.VerticalRibbon

open scoped BigOperators
open ScalarBlockAssembly ParentScalarRowCounts

def verticalParentAmplitude (L W : ℝ) (a : ℕ × ℕ) : ℝ :=
  if a.2=0 then L^2 else W

def weightedVerticalScalarProduct (k m : ℕ) (L W : ℝ) : ℝ :=
  (∏ a : ScalarBlockAssembly.WeightedRows k m,
    boundedVerticalWidth L W (weightedPair k m a).1 (weightedPair k m a).2) *
  (∏ a ∈ weightedParentRows k m, verticalParentAmplitude L W a)

theorem parentVerticalWidth_eq_weight {L W : ℝ} (hL : 0<L) (hW : 0<W) (i j : ℕ) :
    parentVerticalWidth L W i j =
      boundedVerticalWidth L W i j * verticalParentAmplitude L W (i,j) := by
  by_cases hj : j=0
  · subst j
    simp only [parentVerticalWidth, if_pos rfl, boundedVerticalWidth, verticalParentAmplitude,
      Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    rw [show (2:ℝ)-(i:ℝ)=-(i:ℝ)+2 by ring, Real.rpow_add hL]
    norm_num
  · simp only [parentVerticalWidth, if_neg hj, boundedVerticalWidth, verticalParentAmplitude]
    rw [show (1:ℝ)-(j:ℝ)=-(j:ℝ)+1 by ring, Real.rpow_add hW, Real.rpow_one,mul_assoc]

private theorem prod_rpow_sum {α : Type} (s : Finset α) (L : ℝ) (hL : 0<L) (f : α → ℝ) :
    (∏ a ∈ s, L^(f a))=L^(∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,Real.rpow_add hL]

private theorem vertical_weight_spread_le (D : ℕ) :
    ScalarBlockAssembly.v D ≤ ScalarBlockAssembly.h D := by
  have h1 : t D ≤ s D := (IndexSumStage.index_sum_stage D).2.2.2
  have h2 : t (D-3) ≤ s (D-3) := (IndexSumStage.index_sum_stage (D-3)).2.2.2
  have hh : (∑ r ∈ Finset.Icc 3 (D/2), t (D-2*r)) ≤
      ∑ r ∈ Finset.Icc 3 (D/2), s (D-2*r) :=
    Finset.sum_le_sum (fun r _ => (IndexSumStage.index_sum_stage (D-2*r)).2.2.2)
  unfold ScalarBlockAssembly.v ScalarBlockAssembly.h
  omega

/-- The exact (j=0) and (j>0) factors use the same parent lists as the
archived row counts. The omitted parent constant never has width (L^2). -/
theorem weightedParentAmplitude_product (k m : ℕ) (hk : 7≤k) (hm : 2≤m) (hmk : m≤k/2)
    (L W : ℝ) :
    (∏ a ∈ weightedParentRows k m, verticalParentAmplitude L W a) =
      (L^2)^(if m=2 then 2*k else k) * W^(if m=2 then k^2 else k*(k+1)/2) := by
  classical
  let s := weightedParentRows k m
  have hsplit : (∏ a ∈ s, verticalParentAmplitude L W a) =
      (∏ a ∈ s.filter (fun a => a.2=0), verticalParentAmplitude L W a) *
      ∏ a ∈ s.filter (fun a => ¬ a.2=0), verticalParentAmplitude L W a :=
    (Finset.prod_filter_mul_prod_filter_not s (fun a : ℕ × ℕ => a.2=0) _).symm
  have hlong : s.filter (fun a => a.2=0) = pureLong s := by
    ext a
    simp only [pureLong, Finset.mem_filter]
    constructor
    · rintro ⟨ha,hz⟩
      have hn : a ≠ (0,0) := Finset.ne_of_mem_erase ha
      exact ⟨ha,hz,Nat.pos_of_ne_zero (fun hi => hn (Prod.ext hi hz))⟩
    · rintro ⟨ha,hz,_⟩
      exact ⟨ha,hz⟩
  have hshort : s.filter (fun a => ¬ a.2=0) = positiveShort s := by
    ext a
    simp [positiveShort, Nat.pos_iff_ne_zero]
  rw [hsplit, hlong, hshort]
  have hp := (parent_scalar_row_counts_stage k m hk hm hmk).2
  have hL : (∏ a ∈ pureLong s, verticalParentAmplitude L W a) = (L^2)^(pureLong s).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro a ha
    exact if_pos (Finset.mem_filter.mp ha).2.1
  have hW : (∏ a ∈ positiveShort s, verticalParentAmplitude L W a) = W^(positiveShort s).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro a ha
    exact if_neg (Finset.mem_filter.mp ha).2.ne'
  rw [hL,hW,hp.1,hp.2]

theorem weightedVerticalScalarProduct_exact (k m : ℕ) (hk : 7≤k) (hm : 2≤m)
    (hmk : m≤k/2) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    let D := k-m+2
    let U' := (U k D : ℝ)
    let V' := (ScalarBlockAssembly.v D : ℝ)
    let p := (if m=2 then 2*k else k : ℕ)
    let c := (if m=2 then k^2 else k*(k+1)/2 : ℕ)
    weightedVerticalScalarProduct k m L W =
      L^(-U'-V'+(p:ℝ))*W^(-U'+V'+(c:ℝ))*L^p := by
  classical
  dsimp only
  let D := k-m+2
  have hD : D≤k := by dsimp [D]; omega
  have hchi : chi D ≤ chi k := Nat.choose_mono 4 (by omega : D+3≤k+3)
  have hSD : ScalarBlockAssembly.v D ≤ U k D := by
    have hspread := vertical_weight_spread_le D
    unfold U
    omega
  have hs := (scalar_block_assembly_stage k m hk hm hmk).2.1
  have hi : (∑ z : ScalarBlockAssembly.WeightedRows k m, (weightedPair k m z).1) =
      U k D+ScalarBlockAssembly.v D := by
    simpa only [Prod.fst_sum] using congrArg Prod.fst hs
  have hj : (∑ z : ScalarBlockAssembly.WeightedRows k m, (weightedPair k m z).2) =
      U k D-ScalarBlockAssembly.v D := by
    simpa only [Prod.snd_sum] using congrArg Prod.snd hs
  have hI : (∑ z : ScalarBlockAssembly.WeightedRows k m, ((weightedPair k m z).1 : ℝ)) =
      (U k D : ℝ)+(ScalarBlockAssembly.v D : ℝ) := by
    exact_mod_cast hi
  have hJ : (∑ z : ScalarBlockAssembly.WeightedRows k m, ((weightedPair k m z).2 : ℝ)) =
      (U k D : ℝ)-(ScalarBlockAssembly.v D : ℝ) := by
    rw [← Nat.cast_sum, hj, Nat.cast_sub hSD]
  unfold weightedVerticalScalarProduct boundedVerticalWidth
  rw [weightedParentAmplitude_product k m hk hm hmk,
    Finset.prod_mul_distrib,prod_rpow_sum _ _ hL,prod_rpow_sum _ _ hW,
    Finset.sum_neg_distrib,Finset.sum_neg_distrib,hI,hJ]
  let p := (if m=2 then 2*k else k : ℕ)
  let c := (if m=2 then k^2 else k*(k+1)/2 : ℕ)
  change (L^(-((U k D : ℝ)+(ScalarBlockAssembly.v D : ℝ)))*
    W^(-((U k D : ℝ)-(ScalarBlockAssembly.v D : ℝ))))*((L^2)^p*W^c) = _
  have hp : (L^2)^p = L^p*L^p := by rw [← pow_mul, two_mul, pow_add]
  rw [hp]
  have hl : L^(-((U k D : ℝ)+(ScalarBlockAssembly.v D : ℝ))) * L^p =
      L^(-(U k D : ℝ)-(ScalarBlockAssembly.v D : ℝ)+(p:ℝ)) := by
    rw [← Real.rpow_natCast L p, ← Real.rpow_add hL]
    congr 1
    ring
  have hw : W^(-((U k D : ℝ)-(ScalarBlockAssembly.v D : ℝ))) * W^c =
      W^(-(U k D : ℝ)+(ScalarBlockAssembly.v D : ℝ)+(c:ℝ)) := by
    rw [← Real.rpow_natCast W c, ← Real.rpow_add hW]
    congr 1
    ring
  calc
    _ = (L^(-((U k D : ℝ)+(ScalarBlockAssembly.v D : ℝ))) * L^p) *
        (W^(-((U k D : ℝ)-(ScalarBlockAssembly.v D : ℝ))) * W^c) * L^p := by ring
    _ = _ := by rw [hl, hw]

end PaperI.VerticalRibbon
