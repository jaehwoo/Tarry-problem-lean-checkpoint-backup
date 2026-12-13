import PaperILean.CorridorBandScaleBox
import PaperILean.CorridorBandGraphModelBoxes
import PaperILean.ShortProjectionCapsPacking

/-! Model-box area and genuine original affine-frame packing, transferred to
actual individual corridor and arc cells without identifying equal centers. -/

namespace PaperI.CorridorBands

open Set MeasureTheory Classical
open scoped ENNReal Matrix.L2OpNorm
open PaperI.BoundedCharacteristic PaperI.ShortProjectionCaps

noncomputable section

structure BandModelNeighborhoods {ι : Type*} [DecidableEq ι] (L : Finset ι)
    (center : ι → Plane) (orig : ι → AffineMatrix) (E : Set Plane) (d : Plane → ℝ) (P : ℝ)
    (radiusPower areaPower framePower : ℕ) where
  radius : ℝ
  area : ℝ
  frameBound : ℝ
  box : ι → Set Plane
  radius_pos : 0 < radius
  area_pos : 0 < area
  radius_inv : radius⁻¹ ≤ P^radiusPower
  area_inv : area⁻¹ ≤ P^areaPower
  frame_lb : 2 ≤ frameBound
  frame_ub : frameBound ≤ P^framePower
  box_inside : ∀ i ∈ L, box i ⊆ intrinsicNeighborhood E d (center i) radius
  box_measurable : ∀ i ∈ L, MeasurableSet (box i)
  area_lower : ∀ i ∈ L, ENNReal.ofReal area ≤ volume (box i)
  area_upper : ∀ i ∈ L, volume (box i) ≤ ENNReal.ofReal (P^areaPower)
  relative : ∀ i ∈ L, ∀ j ∈ L, IntrinsicReach E d (center i) (center j) (4*radius) →
    matrixRelativeNorm (orig i) (orig j) ≤ frameBound ∧ matrixRelativeNorm (orig j) (orig i) ≤ frameBound

theorem BandModelNeighborhoods.local_index_count {ι : Type*} [DecidableEq ι] {L : Finset ι}
    {center : ι → Plane} {orig : ι → AffineMatrix} {E : Set Plane} {d : Plane → ℝ}
    {P Λ : ℝ} {rpow apow fpow k : ℕ}
    (model : BandModelNeighborhoods L center orig E d P rpow apow fpow)
    (original : OriginalPacking L orig Λ k) {M : Finset ι} (hM : M ⊆ L) :
    ∀ i ∈ M, ((M.filter fun j => IntrinsicReach E d (center i) (center j) (4*model.radius)).card : ℝ) ≤
      Λ*P^(fpow*k) := by
  intro i hi
  have hsub : (M.filter fun j => IntrinsicReach E d (center i) (center j) (4*model.radius)) ⊆
      L.filter (fun j => matrixRelativeNorm (orig i) (orig j) ≤ model.frameBound ∧
        matrixRelativeNorm (orig j) (orig i) ≤ model.frameBound) := by
    intro j hj
    obtain ⟨hjM,hreach⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hM hjM,model.relative i (hM hi) j (hM hjM) hreach⟩
  calc
    _ ≤ ((L.filter fun j => matrixRelativeNorm (orig i) (orig j) ≤ model.frameBound ∧
        matrixRelativeNorm (orig j) (orig i) ≤ model.frameBound).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ Λ * model.frameBound^k := original.count i (hM hi) _ model.frame_lb
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [model.frame_lb]) model.frame_ub _) original.nonnegative

theorem coframeLength_nonneg {d : Plane → ℝ} {γ : ℝ → Plane} {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ coframeLength d γ T :=
  intervalIntegral.integral_nonneg hT fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem actualCorridorLength_nonneg {d : Plane → ℝ} {a b : ℝ} {l r : ℝ → ℝ}
    (hab : a ≤ b) : 0 ≤ actualCorridorLength d a b l r :=
  add_nonneg (sub_nonneg.mpr hab) (intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)

theorem actualCorridorPerimeter_nonneg {d : Plane → ℝ} {a b : ℝ} {l r : ℝ → ℝ}
    (hab : a ≤ b) (ha : l a ≤ r a) (hb : l b ≤ r b) :
    0 ≤ actualCorridorPerimeter d a b l r := by
  unfold actualCorridorPerimeter
  exact add_nonneg (add_nonneg (add_nonneg (coframeLength_nonneg (sub_nonneg.mpr hab))
    (coframeLength_nonneg (sub_nonneg.mpr hab))) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)

theorem bandModel_corridor_count {ι : Type} [DecidableEq ι] {L : Finset ι}
    {center : ι → Plane} {orig : ι → AffineMatrix} {E : Set Plane} {d : Plane → ℝ}
    {P Λ a b w₀ U T : ℝ} {l r : ℝ → ℝ} {rpow apow fpow k : ℕ} (hP : 2 ≤ P)
    (model : BandModelNeighborhoods L center orig E d P rpow apow fpow)
    (original : OriginalPacking L orig Λ k) (h : LocalCorridorBounds a b l r E d w₀ U T)
    {M : Finset ι} (hM : M ⊆ L) (hcenter : ∀ i ∈ M, center i ∈ graphCorridor a b l r) :
    (M.card : ℝ) ≤ P^(fpow*k+max rpow apow+2) * Λ *
      (1 + volume.real (graphCorridor a b l r) + actualCorridorPerimeter d a b l r) := by
  have hp : 0 ≤ P := by linarith
  have hp' : 1 ≤ P := by linarith
  have hK : 0 ≤ Λ*P^(fpow*k) := mul_nonneg original.nonnegative (pow_nonneg hp _)
  have hloc := model.local_index_count original hM
  have hpack := graphCorridor_model_box_packing (ι := ι) (L := M) (center := center)
    h model.radius_pos model.area_pos hK hcenter model.box
    (fun i hi => model.box_inside i (hM hi)) (fun i hi => model.box_measurable i (hM hi))
    (fun i hi => model.area_lower i (hM hi)) hloc
  let V := volume.real (graphCorridor a b l r)
  let Q := actualCorridorPerimeter d a b l r
  let B := P^(max rpow apow+2)
  have hB : 0 ≤ B := pow_nonneg hp _
  have h₄ : 4 ≤ B := by
    calc
      (4 : ℝ) = 2^2 := by norm_num
      _ ≤ P^2 := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ B := pow_le_pow_right₀ hp' (by omega : 2 ≤ max rpow apow+2)
  have hA : model.area⁻¹ ≤ B := model.area_inv.trans
    (pow_le_pow_right₀ hp' (by omega : apow ≤ max rpow apow+2))
  have hR : model.radius⁻¹ ≤ B := model.radius_inv.trans
    (pow_le_pow_right₀ hp' (by omega : rpow ≤ max rpow apow+2))
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := actualCorridorPerimeter_nonneg h.hab.le
    (h.sides_le a ⟨le_rfl,h.hab.le⟩) (h.sides_le b ⟨h.hab.le,le_rfl⟩)
  have hBnd : V/model.area+4+Q/model.radius ≤ B*(1+V+Q) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have h₁ := mul_le_mul_of_nonneg_left hA hV
    have h₂ := mul_le_mul_of_nonneg_left hR hQ
    nlinarith
  calc
    _ ≤ Λ*P^(fpow*k) * (V/model.area+4+Q/model.radius) := hpack
    _ ≤ Λ*P^(fpow*k) * (B*(1+V+Q)) := mul_le_mul_of_nonneg_left hBnd hK
    _ = P^(fpow*k+max rpow apow+2) * Λ * (1 + V + Q) := by
      dsimp [B]
      rw [show fpow*k+max rpow apow+2 = fpow*k+(max rpow apow+2) by omega,pow_add]
      ring

theorem bandModel_arc_count {ι : Type} [DecidableEq ι] {L : Finset ι}
    {center : ι → Plane} {orig : ι → AffineMatrix} {E C : Set Plane} {d : Plane → ℝ}
    {P Λ : ℝ} {rpow apow fpow k : ℕ} (hP : 2 ≤ P)
    (model : BandModelNeighborhoods L center orig E d P rpow apow fpow)
    (original : OriginalPacking L orig Λ k) (h : ActualBandArc C E d)
    {M : Finset ι} (hM : M ⊆ L) (hcenter : ∀ i ∈ M, center i ∈ C) :
    (M.card : ℝ) ≤ P^(fpow*k+rpow) * Λ * (1 + coframeLength d h.path h.duration) := by
  have hp : 0 ≤ P := by linarith
  have hK : 0 ≤ Λ*P^(fpow*k) := mul_nonneg original.nonnegative (pow_nonneg hp _)
  have hpack := h.packing (ι := ι) (L := M) (center := center)
    model.radius_pos hK hcenter (model.local_index_count original hM)
  let Q := coframeLength d h.path h.duration
  have hQ : 0 ≤ Q := coframeLength_nonneg h.time_pos.le
  have hB : 1 ≤ P^rpow := one_le_pow₀ (by linarith)
  have haux : 1+Q/model.radius ≤ P^rpow*(1+Q) := by
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left model.radius_inv hQ]
  calc
    _ ≤ Λ*P^(fpow*k) * (1+Q/model.radius) := hpack
    _ ≤ Λ*P^(fpow*k) * (P^rpow*(1+Q)) := mul_le_mul_of_nonneg_left haux hK
    _ = P^(fpow*k+rpow) * Λ * (1+Q) := by rw [pow_add]; ring

end

end PaperI.CorridorBands
