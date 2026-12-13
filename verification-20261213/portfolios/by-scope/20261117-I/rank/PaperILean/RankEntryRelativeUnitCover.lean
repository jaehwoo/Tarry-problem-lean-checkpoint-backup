import PaperILean.GaussAtlasRounding
import PaperILean.OriginalFullParentCorePacking
import PaperILean.RankEntryModelShift

/-! The three actual normal-group coordinates admit a fixed relative unit
cover. The other three coordinates are identically zero. -/

noncomputable section
namespace PaperI.RankEntryModelShift

open GaussAtlas FullParentCore
open scoped BigOperators

def normalFrameOfTriple (x : Fin 3 → ℝ) : Fin 6 → ℝ :=
  normalFrame (x 2) (x 0) (x 1)

theorem normalFrame_relative (x y : Fin 3 → ℝ) :
    relativeFrame (normalFrameOfTriple x) (normalFrameOfTriple y) =
      normalFrameOfTriple (y - x) := by
  funext i
  fin_cases i <;> simp [relativeFrame, originalUpperAffineComp, originalUpperAffineInv,
    normalFrameOfTriple, normalFrame, Pi.sub_apply] <;> ring

theorem normalFrame_inverse (x : Fin 3 → ℝ) :
    originalUpperAffineInv (normalFrameOfTriple x) = normalFrameOfTriple (-x) := by
  funext i
  fin_cases i <;> simp [originalUpperAffineInv, normalFrameOfTriple, normalFrame]

theorem normalFrame_norm_lt {x : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, |x i| < r) : ‖normalFrameOfTriple x‖ < r := by
  apply (pi_norm_lt_iff hr).mpr
  intro i
  fin_cases i <;> simp [normalFrameOfTriple, normalFrame, Real.norm_eq_abs, hx, hr]

def normalFrameUnitCover (H : ℝ) : Finset (Fin 6 → ℝ) :=
  (roundedBox (fun _ : Fin 3 => H) (fun _ => 1)).image
    (fun z => normalFrameOfTriple (roundedBoxPoint (fun _ => 1) z))

theorem normalFrame_mem_relative_unit_cover {H : ℝ} (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ H) :
    ∃ g ∈ normalFrameUnitCover H,
      ‖relativeFrame g (normalFrameOfTriple x)‖ < 1 ∧
      ‖originalUpperAffineInv (relativeFrame g (normalFrameOfTriple x))‖ < 1 := by
  obtain ⟨z, hz, hclose⟩ :=
    roundedBox_select (fun _ => H) (fun _ => 1) x (fun _ => zero_lt_one) hx
  let y := roundedBoxPoint (fun _ => 1) z
  refine ⟨normalFrameOfTriple y, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
  rw [normalFrame_relative, normalFrame_inverse]
  constructor
  · apply normalFrame_norm_lt zero_lt_one
    intro i
    simpa only [Pi.sub_apply, abs_sub_comm] using hclose i
  · apply normalFrame_norm_lt zero_lt_one
    intro i
    simpa only [Pi.neg_apply, Pi.sub_apply, abs_neg, abs_sub_comm] using hclose i

theorem normalFrameUnitCover_card {H : ℝ} (hH : 0 ≤ H) :
    ((normalFrameUnitCover H).card : ℝ) ≤ (2 * H + 3)^3 := by
  have himage : ((normalFrameUnitCover H).card : ℝ) ≤
      ((roundedBox (fun _ : Fin 3 => H) (fun _ => 1)).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  refine himage.trans ?_
  simpa only [div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    roundedBox_card (fun _ : Fin 3 => H) (fun _ => 1)
      (fun _ => hH) (fun _ => zero_lt_one)

theorem normalFrameUnitCover_power {P : ℝ} (hP : 2 ≤ P) (A : ℕ) :
    ((normalFrameUnitCover (P^A)).card : ℝ) ≤ P^(3*A+9) := by
  have hP1 : 1 ≤ P := by linarith
  have hA : 1 ≤ P^A := one_le_pow₀ hP1
  have hP3 : 5 ≤ P^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hP 3]
  have hR : 2 * P^A + 3 ≤ P^A * P^3 := by
    calc
      _ ≤ P^A * 5 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hP3 (by positivity)
  calc
    _ ≤ (2 * P^A + 3)^3 := normalFrameUnitCover_card (by positivity)
    _ ≤ (P^A * P^3)^3 := pow_le_pow_left₀ (by positivity) hR _
    _ = P^(3*A+9) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega

end PaperI.RankEntryModelShift
