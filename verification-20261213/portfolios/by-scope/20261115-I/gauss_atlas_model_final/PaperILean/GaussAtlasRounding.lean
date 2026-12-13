import PaperILean.CollarSeedGrid
import Mathlib.Analysis.Normed.Group.Basic

/-! Independent finite rounding of the fixed reference directions and the
actual chart seed coordinates, with their own mesh widths. -/

noncomputable section
namespace PaperI.GaussAtlas

open scoped BigOperators

def roundedBox {I : Type} [Fintype I] [DecidableEq I] (B ε : I → ℝ) : Finset (I → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (-⌈B i / ε i⌉) (⌈B i / ε i⌉)

def roundedBoxPoint {I : Type} (ε : I → ℝ) (z : I → ℤ) : I → ℝ :=
  fun i => (z i : ℝ)*ε i

theorem roundedBox_select {I : Type} [Fintype I] [DecidableEq I] (B ε x : I → ℝ)
    (hε : ∀ i, 0 < ε i) (hx : ∀ i, |x i| ≤ B i) :
    ∃ z ∈ roundedBox B ε, ∀ i, |roundedBoxPoint ε z i - x i| < ε i := by
  let z := fun i => ⌊x i / ε i⌋
  refine ⟨z,?_,?_⟩
  · rw [roundedBox,Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : |x i / ε i| ≤ B i/ε i := by
      rw [abs_div,abs_of_pos (hε i)]
      exact (div_le_div_iff_of_pos_right (hε i)).2 (hx i)
    obtain ⟨hlo,hhi⟩ := abs_le.mp hi
    constructor
    · apply Int.le_floor.mpr
      rw [Int.cast_neg]
      exact (neg_le_neg (Int.le_ceil _)).trans hlo
    · exact (Int.floor_le_floor hhi).trans (Int.floor_le_ceil _)
  · intro i
    have h := Int.sub_floor_div_mul_nonneg (x i) (hε i)
    rw [abs_sub_comm]
    simpa [roundedBoxPoint,z,abs_of_nonneg h] using Int.sub_floor_div_mul_lt (x i) (hε i)

theorem roundedBox_card {I : Type} [Fintype I] [DecidableEq I] (B ε : I → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hε : ∀ i, 0 < ε i) :
    ((roundedBox B ε).card : ℝ) ≤ ∏ i : I, (2*B i/ε i+3) := by
  rw [roundedBox,Fintype.card_piFinset]
  push_cast
  apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro i _
  let r : ℤ := ⌈B i/ε i⌉
  have hr : 0 ≤ r := Int.ceil_nonneg (div_nonneg (hB i) (hε i).le)
  have hr' : (r:ℝ) ≤ B i/ε i+1 := (Int.ceil_lt_add_one _).le
  have hcard : ((Finset.Icc (-r) r).card : ℝ) = 2*(r:ℝ)+1 := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ r+1-(-r) := by omega
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hnonneg]
    push_cast
    ring
  change ((Finset.Icc (-r) r).card : ℝ) ≤ _
  rw [hcard,mul_div_assoc]
  linarith

/-- Real trace of the high seed jet in the determinant comparison, with the
large-`L` threshold chosen after the prescribed error. -/
theorem higherSeed_small_after_rounding (j : ℕ) (hj : 2 ≤ j)
    (P L W c ε x z : ℝ) (hP : 0 ≤ P) (hL : 1 ≤ L) (hWL : W ≤ L)
    (hc : 0 ≤ c) (hce : c ≤ ε/2) (hPL : P ≤ ε/2*L)
    (hx : |x| ≤ P / L^(j-1)) (hz : |z-x| ≤ c*W/L^j) : |z| ≤ ε := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : L ≤ L^(j-1) := by
    conv_lhs => rw [← pow_one L]
    exact pow_le_pow_right₀ hL (by omega)
  have hp' : L ≤ L^j := by
    conv_lhs => rw [← pow_one L]
    exact pow_le_pow_right₀ hL (by omega)
  have hbound : P/L^(j-1) ≤ ε/2 :=
    (div_le_div_of_nonneg_left hP hL0 hp).trans ((div_le_iff₀ hL0).mpr hPL)
  have hround : c*W/L^j ≤ c := by
    apply (div_le_iff₀ (pow_pos hL0 _)).mpr
    exact mul_le_mul_of_nonneg_left (hWL.trans hp') hc
  rw [show z = (z-x)+x by ring]
  exact (abs_add_le _ _).trans (by linarith [hx.trans hbound,hz.trans hround])

end PaperI.GaussAtlas
