import ACentralSum
import DBandDisplacement

/-! II1054. Count the four displacement indices, retaining the extra
interchange scale X only on its two branches. The bound on the exact
displacement t is the estimate of I1641. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

namespace Central
open PaperII.DChart (index)

variable {H U V W K A Z T t B : ℝ}

def auxScale (W t : ℝ) : Regime → ℝ
  | .swapMixed | .swapCubic => max 1 (t*W)
  | _ => 1

def scales (B K H : ℝ) := B^3*H*(1+K)

def key (K A Z T H U V W t : ℝ) :=
  let q := select K A Z T H U V W t
  (q,index U,index V,index W,index (auxScale W t q))

def grid (D : ℝ) :=
  let S := Finset.range (index D + 1)
  (Finset.univ : Finset Regime) ×ˢ S ×ˢ S ×ˢ S ×ˢ S

theorem grid_card (D : ℝ) : (grid D).card = 5 * (index D + 1)^4 := by
  have hc : Fintype.card Regime = 5 := by decide
  simp only [grid,Finset.card_product,Finset.card_univ,hc,Finset.card_range]
  ring

theorem key_mem (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hk : 1 ≤ K) (ha : K ≤ A) (hz : K ≤ Z) (hB : 1 ≤ B)
    (uh : U ≤ B*H) (vh : V ≤ B*H) (wh : W ≤ B*H)
    (th : U*V < K*H → Z*H ≤ V*W → t ≤ B*(V/H)*(1+U*V/H)) :
    key K A Z T H U V W t ∈ grid (scales B K H) := by
  have h := zero_lt_one.trans_le hH
  have b := zero_lt_one.trans_le hB
  have h1 : B*H ≤ scales B K H := by
    unfold scales
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide : (3:ℕ) ≠ 0)) h.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [hk]))
  have h2 : 1 ≤ scales B K H := hu.trans (uh.trans h1)
  have hs : U*V < K*H → Z*H ≤ V*W → max 1 (t*W) ≤ scales B K H := by
    intro h3 h4
    apply max_le h2
    have hv' := (div_le_iff₀ h).mpr vh
    have hr := (div_le_iff₀ h).mpr h3.le
    calc
      _ ≤ B*(V/H)*(1+U*V/H)*W := mul_le_mul_of_nonneg_right (th h3 h4) (by positivity)
      _ ≤ B*B*(1+K)*(B*H) := by gcongr
      _ = _ := by unfold scales; ring
  have hw' : auxScale W t (select K A Z T H U V W t) ≤ scales B K H := by
    have hr := select_allowed hH ha hz T U V W t
    generalize select K A Z T H U V W t = q at hr ⊢
    cases q <;> simp only [Allowed,auxScale] at hr ⊢
    · exact h2
    · exact h2
    · exact h2
    · exact hs hr.2.1 hr.1
    · exact hs hr.2.1 hr.1
  have hm {x : ℝ} (hx : x ≤ scales B K H) :
      index x ∈ Finset.range (index (scales B K H) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono hx)))
  simp only [grid,key,Finset.mem_product]
  exact ⟨Finset.mem_univ _,hm (uh.trans h1),hm (vh.trans h1),hm (wh.trans h1),hm hw'⟩

#print axioms grid_card
#print axioms key_mem
end Central
end PaperII.AChart
