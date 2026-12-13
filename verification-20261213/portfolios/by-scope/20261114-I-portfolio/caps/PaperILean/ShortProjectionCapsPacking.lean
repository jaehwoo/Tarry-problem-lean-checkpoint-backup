import PaperILean.ShortProjectionCapsFlow
import Mathlib.Algebra.Order.Floor.Semiring

open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix.L2OpNorm

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic CorridorBands

abbrev AffineMatrix := Matrix (Fin 4) (Fin 4) ℝ

def matrixRelativeNorm (g h : AffineMatrix) : ℝ := ‖g⁻¹ * h‖

/-- This is the original indexed affine-family bound in I315–323,
in homogeneous coordinates retaining translation and inverse. -/
structure OriginalPacking {ι : Type*} [DecidableEq ι] (labels : Finset ι)
    (orig : ι → AffineMatrix) (Λ : ℝ) (exponent : ℕ) : Prop where
  nonnegative : 0 ≤ Λ
  count : ∀ i ∈ labels, ∀ B : ℝ, 2 ≤ B →
    ((labels.filter fun j =>
      matrixRelativeNorm (orig i) (orig j) ≤ B ∧
      matrixRelativeNorm (orig j) (orig i) ≤ B).card : ℝ) ≤ Λ*B^exponent

private theorem right_normalization_comparison
    {O Q A B R S : AffineMatrix}
    (hA : A=O*R) (hB : B=Q*S)
    (hR : IsUnit R.det) (hS : IsUnit S.det)
    {P : ℝ} (hP : 2≤P) {K H : ℕ}
    (hRn : ‖R‖≤P^H) (hSn : ‖S⁻¹‖≤P^H)
    (hAB : matrixRelativeNorm A B ≤ P^K) :
    matrixRelativeNorm O Q ≤ P^(H+K+H) := by
  have hcancel : R * (A⁻¹ * B) * S⁻¹ = O⁻¹ * Q := by
    rw [hA,hB,Matrix.mul_inv_rev]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv R hR,one_mul,Matrix.mul_assoc (O⁻¹ * Q),Matrix.mul_nonsing_inv S hS,
      Matrix.mul_one]
  rw [matrixRelativeNorm, ← hcancel]
  have hnon : 0≤P := by linarith
  calc
    ‖R * (A⁻¹ * B) * S⁻¹‖ ≤ (‖R‖ * ‖A⁻¹ * B‖) * ‖S⁻¹‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (P^H * P^K)*P^H := by
      exact mul_le_mul
        (mul_le_mul hRn hAB (norm_nonneg _) (pow_nonneg hnon _)) hSn
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [pow_add]

private theorem grid_coordinate {x a L : ℝ} (h : x ∈ Icc a (a+L)) :
    Nat.floor (x-a) < Nat.ceil L+1 := by
  have hx : 0 ≤ x-a := sub_nonneg.mpr h.1
  apply (Nat.floor_lt hx).mpr
  simp only [Nat.cast_add, Nat.cast_one]
  linarith [h.2, Nat.le_ceil L]

private theorem floor_same_distance {x y a : ℝ} (hx : a ≤ x) (hy : a ≤ y)
    (h : Nat.floor (x-a) = Nat.floor (y-a)) : |x-y|<1 := by
  have hₓ := Nat.floor_le (sub_nonneg.mpr hx)
  have hᵧ := Nat.floor_le (sub_nonneg.mpr hy)
  have hx' := Nat.lt_floor_add_one (x-a)
  have hy' := Nat.lt_floor_add_one (y-a)
  rw [h] at hₓ hx'
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem grid_card_estimate {L m τ : ℝ} (hm : 1≤m) (hL : m≤L)
    (hτ : 0≤τ) (hτm : τ≤m) :
    ((Nat.ceil L+1 : ℕ) : ℝ)*((Nat.ceil (2*τ)+1 : ℕ) : ℝ) ≤ 12*L*m := by
  have h₁ : ((Nat.ceil L+1 : ℕ) : ℝ) ≤ 3*L := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0≤L by linarith)]
  have h₂ : ((Nat.ceil (2*τ)+1 : ℕ) : ℝ) ≤ 4*m := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0≤2*τ by linarith)]
  calc
    _ ≤ (3*L)*(4*m) :=
      mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by linarith)
    _ = _ := by ring

private theorem same_grid_count {ι J : Type*} [DecidableEq ι] [DecidableEq J] [Fintype J]
    {labels : Finset ι} (bin : ι → J) {K : ℝ}
    (hbin : ∀ q : J, ((labels.filter fun i => bin i=q).card : ℝ) ≤ K) :
    (labels.card : ℝ) ≤ (Fintype.card J : ℝ)*K := by
  classical
  let B := fun q : J => labels.filter fun i => bin i=q
  have hcover : labels ⊆ Finset.univ.biUnion B := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨bin i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  calc
    (labels.card : ℝ) ≤ ((Finset.univ.biUnion B).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hcover
    _ ≤ (∑ q : J, (B q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := (Finset.univ : Finset J)) (t := B))
    _ ≤ ∑ _q : J, K := Finset.sum_le_sum (fun q _ => hbin q)
    _ = _ := by simp

/-- Packing through the actual characteristic tube. Each bin is compared in a
single original representative's model box using the signed flow and one
horizontal segment. Distinct original indices are kept even at the same site. -/
theorem original_label_count
    {ι : Type*} [DecidableEq ι]
    {P m τ M a b z₀ δ Λ : ℝ} {C Cf H k : ℕ}
    (hP : 2≤P) (hm : 1≤m) (hτ : 0<τ) (hτm : τ≤m)
    (hM : 3<M) (hL : m≤b-a)
    {D E : Set Plane} {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ}
    (hd : ∀ p∈D, ContDiffAt ℝ 1 d p)
    (hv : ∀ p∈D, fderiv ℝ d p (d p,1)=v p)
    (hV : ∀ p∈D, |v p|≤P^C)
    {F : ℝ → ℝ → ℝ}
    (hsol : ∀ s∈Icc a b, DirectedSolution D d z₀ 1 (-(2*m)) (2*m) (F s))
    (hLip : ∀ t∈window τ, ∀ s∈Icc a b, ∀ u∈Icc a b,
      |F s t-F u t|≤2*|s-u|)
    (labels : Finset ι) (rep : ι → Plane) (orig r : ι → AffineMatrix)
    (hbox : ∀ i ∈ labels, CertifiedBox P δ M C Cf E d v frame (rep i))
    (hunit : ∀ i∈labels, IsUnit (orig i).det ∧ IsUnit (r i).det)
    (hnorm : ∀ i∈labels, ‖r i‖≤P^H ∧ ‖(r i)⁻¹‖≤P^H)
    (hnormalized : ∀ i∈labels, originalAffineHomogeneousMatrix (frame (rep i)) =
      orig i * r i)
    (hpack : OriginalPacking labels orig Λ k)
    (start time : ι → ℝ)
    (hparam : ∀ i∈labels, start i∈Icc a b ∧ time i∈window τ ∧
      point (F (start i)) z₀ (time i)=rep i) :
    (labels.card : ℝ) ≤ P^(4+(1+H+Cf+H)*k)*Λ*(b-a)*m := by
  classical
  let n := Nat.ceil (b-a)+1
  let l := Nat.ceil (2*τ)+1
  let J := Fin n × Fin l
  let A (i : ι) := Nat.floor (start i-a)
  let T (i : ι) := Nat.floor (time i-(-τ))
  let bin (i : ι) : J :=
    if hi : i∈labels then
      (⟨A i, grid_coordinate (by
        obtain ⟨hl,hh⟩ := (hparam i hi).1
        exact ⟨hl,by linarith⟩)⟩,
       ⟨T i, grid_coordinate (a := -τ) (L := 2*τ) (x := time i) (by
        obtain ⟨hl,hh⟩ := (hparam i hi).2.1
        simpa only [show -τ+2*τ=τ by ring] using (show time i∈Icc (-τ) τ from ⟨hl,hh⟩))⟩)
    else (⟨0,Nat.zero_lt_succ _⟩, ⟨0,Nat.zero_lt_succ _⟩)
  let B := P^(1+H+Cf+H)
  let K := Λ*B^k
  have hP₀ : 0≤P := by linarith
  have hB : 2≤B := by
    have hpow : 1 ≤ P^(H+Cf+H) := one_le_pow₀ (by linarith)
    have h := mul_le_mul_of_nonneg_left hpow hP₀
    dsimp [B]
    rw [show 1+H+Cf+H=1+(H+Cf+H) by omega,pow_add,pow_one]
    linarith
  have hK : 0≤K := mul_nonneg hpack.nonnegative (by positivity)
  have toWindow {t : ℝ} (ht : t∈window τ) : t∈window (2*m) :=
    abs_le.mp ((abs_le.mpr ht).trans (by linarith))
  have hboxpair (i j : ι) (hi : i∈labels) (hj : j∈labels) (hb : bin i=bin j) :
      matrixRelativeNorm (orig i) (orig j) ≤ B ∧
      matrixRelativeNorm (orig j) (orig i) ≤ B := by
    obtain ⟨hai,hti,hei⟩ := hparam i hi
    obtain ⟨haj,htj,hej⟩ := hparam j hj
    have ha : A i = A j := by
      have he := congrArg (fun q : J => q.1.val) hb
      simpa [bin,hi,hj] using he
    have ht : T i = T j := by
      have he := congrArg (fun q : J => q.2.val) hb
      simpa [bin,hi,hj] using he
    have hsa : |start i-start j|<1 := floor_same_distance hai.1 haj.1 ha
    have hta : |time j-time i|<1 := by
      rw [abs_sub_comm]
      exact floor_same_distance (a := -τ) hti.1 htj.1 (by simpa [T] using ht)
    have hh : IntrinsicReach univ d (point (F (start i)) z₀ (time i))
        (point (F (start j)) z₀ (time i)) 2 := by
      apply horizontal_reach (p := point (F (start i)) z₀ (time i))
        (q := point (F (start j)) z₀ (time i)) rfl
      change |F (start j) (time i)-F (start i) (time i)| < 2
      rw [abs_sub_comm]
      exact (hLip _ hti _ hai _ haj).trans_lt (by linarith)
    have hv' := signed_flow_reach hd hv hV (hsol _ haj) (toWindow hti) (toWindow htj) hta
    have hpath := hh.trans (by norm_num) (by norm_num) hv'
    rw [hei,hej,show (2:ℝ)+1=3 by norm_num] at hpath
    let O := hbox i hi
    have hjO := reach_stays_in_box O.isOpen_carrier O.mem_carrier O.buffer (hpath.mono hM.le)
    have hcmp : matrixRelativeNorm (originalAffineHomogeneousMatrix (frame (rep i)))
        (originalAffineHomogeneousMatrix (frame (rep j))) ≤ P^Cf := by
      rw [matrixRelativeNorm,originalAffineHomogeneousMatrix_relative]
      exact O.frame_comparison _ O.mem_carrier _ hjO
    have hcmp' : matrixRelativeNorm (originalAffineHomogeneousMatrix (frame (rep j)))
        (originalAffineHomogeneousMatrix (frame (rep i))) ≤ P^Cf := by
      rw [matrixRelativeNorm,originalAffineHomogeneousMatrix_relative]
      exact O.frame_comparison _ hjO _ O.mem_carrier
    have hBC : P^(H+Cf+H) ≤ B := by
      dsimp [B]
      rw [show 1+H+Cf+H=1+(H+Cf+H) by omega,pow_add P 1,pow_one]
      exact le_mul_of_one_le_left (pow_nonneg hP₀ _) (by linarith)
    exact ⟨(right_normalization_comparison (hnormalized i hi) (hnormalized j hj)
        (hunit i hi).2 (hunit j hj).2 hP (hnorm i hi).1 (hnorm j hj).2 hcmp).trans hBC,
      (right_normalization_comparison (hnormalized j hj) (hnormalized i hi)
        (hunit j hj).2 (hunit i hi).2 hP (hnorm j hj).1 (hnorm i hi).2 hcmp').trans hBC⟩
  have hfiber (q : J) : ((labels.filter fun i => bin i=q).card : ℝ) ≤ K := by
    by_cases h : (labels.filter fun i => bin i=q).Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨hiL,hiB⟩ := Finset.mem_filter.mp hi
      have hsub : (labels.filter fun j => bin j=q) ⊆
          labels.filter (fun j =>
            matrixRelativeNorm (orig i) (orig j) ≤ B ∧
            matrixRelativeNorm (orig j) (orig i) ≤ B) := by
        intro j hj
        obtain ⟨hjL,hjB⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hjL,hboxpair i j hiL hjL (hiB.trans hjB.symm)⟩
      exact (show ((labels.filter fun j => bin j=q).card : ℝ) ≤ _ from by
        exact_mod_cast Finset.card_le_card hsub).trans (hpack.count i hiL B hB)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
      exact hK
  have hcount := same_grid_count bin hfiber
  have hJ : (Fintype.card J : ℝ) ≤ 12*(b-a)*m := by
    change (Fintype.card (Fin n × Fin l) : ℝ) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    exact grid_card_estimate hm hL hτ.le hτm
  calc
    _ ≤ (12*(b-a)*m)*K := hcount.trans (mul_le_mul_of_nonneg_right hJ hK)
    _ ≤ _ := by
      dsimp [K,B]
      rw [pow_add P 4,pow_mul]
      have haux : (12:ℝ) ≤ P^4 := (by norm_num : (12:ℝ) ≤ 2^4).trans
        (pow_le_pow_left₀ (by norm_num) hP _)
      have hh := mul_le_mul_of_nonneg_right haux
        (show 0≤Λ*(P^(1+H+Cf+H))^k*(b-a)*m from by
          have := hpack.nonnegative
          have : 0≤b-a := by linarith
          positivity)
      nlinarith only [hh]

end PaperI.ShortProjectionCaps
