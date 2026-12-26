import CurveTransport
import PaidFourCompact

/-! I1424–1442 and II5150–5156. Unit intervals in intrinsic time
bound the number of original labels on each assigned piece. A point
and a short piece are included by taking H = 1. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularCorrectionPacking PaperI.GlobalChart Set
open scoped Classical
namespace PaperII.Anchors

variable {κ ρ : Type} [Fintype κ] {P Λ a b H : ℝ} {t : ℕ}

def curveRadiusPower (t : ℕ) := 7+(6+3*t)*4
def packingExponent (t : ℕ) := curveRadiusPower t*24+1

private theorem unit_packing (q : κ → ρ) (g : κ → Gp) (i : ρ) (J : Finset κ)
    (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hp : BinPacking q g Finset.univ Λ 24)
    (hq : ∀ j ∈ J, q j = i) (c : Gp)
    (hu : ∀ j ∈ J, ∃ u : Gp, g j = originalUpperAffineComp c u ∧ ‖u‖ ≤ 64*(P^t)^3) :
    (J.card : ℝ) ≤ P^(curveRadiusPower t*24)*Λ := by
  have h1 : 1 ≤ P := by linarith
  have h0 : 0 ≤ P := by linarith
  have he : 64*(P^t)^3 ≤ P^(6+3*t) := by
    rw [pow_add, Nat.mul_comm 3 t, pow_mul]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (64:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hP _)) (by positivity)
  have hR : 2 ≤ P^(curveRadiusPower t) :=
    hP.trans (le_self_pow₀ h1 (by unfold curveRadiusPower; omega))
  have hx : 72*(P^(6+3*t))^4 ≤ P^(curveRadiusPower t) := by
    unfold curveRadiusPower
    rw [pow_add P 7 ((6+3*t)*4),pow_mul P (6+3*t) 4]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (72:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ (by norm_num) hP _)) (by positivity)
  by_cases hJ : J.Nonempty
  · obtain ⟨z,hz⟩ := hJ
    obtain ⟨u,heq,hzu⟩ := hu z hz
    rw [pow_mul P (curveRadiusPower t) 24, mul_comm]
    refine le_trans ?_ (hp z (Finset.mem_univ z) _ hR)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨v,hv,hjv⟩ := hu j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hq j hj).trans (hq z hz).symm,?_⟩
    rw [heq,hv,left_radius]
    exact (LowDegrees.compact_relative (one_le_pow₀ h1) (hzu.trans he) (hjv.trans he)).trans hx
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ,Finset.card_empty,Nat.cast_zero]
    positivity

theorem regular_packing (q : κ → ρ) (g : κ → Gp) (i : ρ) (J : Finset κ)
    (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hp : BinPacking q g Finset.univ Λ 24)
    (hq : ∀ j ∈ J, q j = i) (f v : ℝ → Gp) (hH : 1 ≤ H) (hlen : b-a ≤ H)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (v x) x)
    (hv : ContinuousOn v (Icc a b))
    (hs : ∀ x ∈ Icc a b, ‖originalAffineBodyCoordinates (f x) (v x)‖ ≤ P^t)
    (hc : ∀ j ∈ J, ∃ x ∈ Icc a b, ∃ r : Gp, ‖r‖ ≤ 1 ∧ originalUpperAffineComp (g j) r = f x) :
    (J.card : ℝ) ≤ P^(packingExponent t)*Λ*H := by
  have h1 : 1 ≤ P := by linarith
  have h0 : 0 ≤ P := by linarith
  have hH0 : 0 ≤ H := by linarith
  choose! x hx hr using hc
  let n : κ → ℕ := fun j => ⌊x j-a⌋₊
  let I := Finset.range (⌊H⌋₊+1)
  have hi : MapsTo n (J : Set κ) (I : Set ℕ) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      ((sub_le_sub_right (hx j hj).2 a).trans hlen)))
  have hcard : (I.card : ℝ) ≤ P*H := by
    unfold I
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact (add_le_add (Nat.floor_le hH0) hH).trans (by
      rw [← two_mul]; exact mul_le_mul_of_nonneg_right hP hH0)
  rw [Finset.card_eq_sum_card_fiberwise hi,Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum (g:=fun _ => P^(curveRadiusPower t*24)*Λ) ?_) ?_
  · intro m _
    apply unit_packing (t:=t) q g i (J.filter (fun j => n j = m)) hP hΛ hp
      (fun j hj => hq j (Finset.mem_filter.mp hj).1) (f (a+m))
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨r,hrr,heq⟩ := hr j hj
    have hm : (⌊x j-a⌋₊ : ℝ) = m := congrArg Nat.cast (show ⌊x j-a⌋₊ = m from hj')
    have hl := Nat.floor_le (sub_nonneg.mpr (hx j hj).1)
    have hu := Nat.lt_floor_add_one (x j-a)
    exact corrected_transport f v (one_le_pow₀ h1) hd hv hs
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hx j hj).2 (by linarith) (by linarith)
      _ _ hrr heq
  · rw [Finset.sum_const,nsmul_eq_mul,packingExponent,pow_succ]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem bounded_packing (q : κ → ρ) (g : κ → Gp) (i : ρ) (J : Finset κ)
    (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hp : BinPacking q g Finset.univ Λ 24)
    (hq : ∀ j ∈ J, q j = i) (z : Gp)
    (hc : ∀ j ∈ J, ∃ r : Gp, ‖r‖ ≤ 1 ∧ originalUpperAffineComp (g j) r = z) :
    (J.card : ℝ) ≤ P^(packingExponent 0)*Λ := by
  have h := regular_packing (t:=0) (a:=0) (b:=0) (H:=1)
    q g i J hP hΛ hp hq (fun _ => z) (fun _ => 0) le_rfl (by norm_num)
    (fun x _ => hasDerivAt_const x z) continuousOn_const
    (fun x _ => by
      have hz : originalAffineBodyCoordinates z 0 = 0 := by
        ext j; fin_cases j <;> simp [originalAffineBodyCoordinates]
      simp [hz])
    (fun j hj => ⟨0,⟨le_rfl,le_rfl⟩,hc j hj⟩)
  simpa only [mul_one] using h

#print axioms regular_packing
#print axioms bounded_packing
end PaperII.Anchors
