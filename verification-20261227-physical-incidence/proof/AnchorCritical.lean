import RateSixIncidence
import RateSixTransfer
import PaidFourTable
import AnchorUnion

/-! The critical branch is confined to k=6. Each positive rate uses the
same top V and the same original affine map as the unbanded pieces. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Anchors

variable {κ : Type} [Fintype κ] {k : ℕ} {W D M p η : ℝ}
  {c : κ → PhysicalSpace} {B : κ → Matrix (Fin 3) (Fin 3) ℝ}
  {sel : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)}

def Critical (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k))
    (D M W : ℝ) : Prop :=
  (∀ F ∈ U, ∀ j, ¬ sel F j) ∨
  k = 6 ∧ ∃ V : ℝ, 1 ≤ V ∧ V ≤ W ∧
  ∃ E : κ → ℕ → ℕ → ℕ → Set (CoefficientSpace k),
    (∀ j r n t, coefficientMeasure k (E j r n t) ≤
      ENNReal.ofReal (W*V*RateSix.tail r n t)) ∧
    ∀ F ∈ U, ∃ (a : κ → ℕ) (r n t : ℕ → ℕ),
      let J := univ.filter (sel F)
      let I := J.image a
      (∀ z, ((I.filter (fun i => r i = z)).card : ℝ) ≤ M) ∧
      (∀ i ∈ I, ((J.filter (fun j => a j = i)).card : ℝ) ≤ D * (2:ℝ)^(n i)) ∧
      ∀ j ∈ J, affineCoefficientMap k (c j) (B j) F ∈ E j (r (a j)) (n (a j)) (t (a j))

def rateCost (k : ℕ) (p η : ℝ) := if k = 6 then RateSix.price p η else 1

theorem rate_pos (hp : 1 < p) (hs : (1+η)*(p-1) < surfaceExponent k) :
    0 < rateCost k p η := by
  by_cases h : k = 6
  · subst k
    exact RateSix.price_pos hp hs
  · simp [rateCost,h]

theorem critical (hp : 1 < p) (hη : 0 < η) (hs : (1+η)*(p-1) < surfaceExponent k)
    (hU : MeasurableSet U) (hD : 0 ≤ D) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hB : ∀ j, (B j).det ≠ 0) (H : Critical c B sel U D M W) :
    Dominated (fun j => |(B j).det|) sel U p (rateCost k p η*(M*D)^(p-1)*(W*W)) := by
  rcases H with h|⟨rfl,V,hV,hle,E,ht,hc⟩
  · exact empty_majorant hp h
  let X j r n t := (affineCoefficientMap 6 (c j) (B j)) ⁻¹' E j r n t
  have hX : ∀ j r n t, coefficientMeasure 6 (X j r n t) ≤
      ENNReal.ofReal (W*V*|(B j).det|^(-(chi 6 : ℝ))*RateSix.tail r n t) := by
    intro j r n t
    refine (RateSix.original_anchor 6 (c j) (B j) (hB j) _ (ht j r n t)).trans_eq ?_
    congr 1
    ring
  let L : RateSix.Data (fun j => |(B j).det|) sel U D M V W :=
    ⟨hU,hD,hM,hV,hW,X,hX,hc⟩
  have hz : 0 < RateSix.price p η := RateSix.price_pos hp hs
  intro b hb
  obtain ⟨f,hf,hg,hi⟩ := RateSix.incidence hp hη hs (fun j => abs_pos.mpr (hB j)) L b hb
  refine ⟨f,hf,hg,hi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hW)
      (mul_nonneg hz.le (Real.rpow_nonneg (mul_nonneg hM hD) _))
  · exact sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hb j) _)
      (Real.rpow_nonneg (abs_nonneg _) _)

#print axioms rate_pos
#print axioms critical
end PaperII.Anchors
