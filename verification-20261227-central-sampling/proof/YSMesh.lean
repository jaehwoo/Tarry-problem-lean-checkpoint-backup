import YSTimeGrid
import YBSpacing
import YBSamples

/-! The original b lattice can be fixed per H and branch. Its spacing
depends only on conditioning, H, and the side of the threshold, even
when the slope and the time step vary within the family. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

variable {B C H N Q σ θ u d R V ε : ℝ}

theorem mesh (hN : 1 ≤ N) (hQ : 1 ≤ N*|Q|) (hq : N*|Q| ≤ C)
    (hH : 0 < H) (ht : 0 < θ) (hs : |σ| = 1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ θ*H ∧ θ*H ≤ C*s ∧ |σ*s| = s ∧
      σ*s*Q = σ*GridSign Q*(θ*H/N) := by
  have hn : 0 < N := by linarith
  have hp : 0 < |Q| := pos_of_mul_pos_right (zero_lt_one.trans_le hQ) hn.le
  let s := θ*H/(N*|Q|)
  have hs0 : 0 < s := by unfold s;positivity
  have he : s*(N*|Q|) = θ*H := div_mul_cancel₀ _ (by positivity)
  have hl := mul_le_mul_of_nonneg_left hQ hs0.le
  have hu := mul_le_mul_of_nonneg_left hq hs0.le
  rw [he,mul_one] at hl
  rw [he,mul_comm s] at hu
  refine ⟨s,hs0,hl,hu,by rw [abs_mul,hs,abs_of_pos hs0,one_mul],?_⟩
  have heq : GridSign Q*|Q| = Q := by
    unfold GridSign
    split
    · next h => rw [one_mul,abs_of_nonneg h]
    next h => rw [abs_of_neg (lt_of_not_ge h)];ring
  calc
    _ = σ*s*(GridSign Q*|Q|) := by rw [heq]
    _ = _ := by unfold s;field_simp;ring

theorem mesh_small (hB : 256 ≤ B) (hε : 8388608*(1/B^4) ≤ ε) :
    1/B^7 ≤ ε/2^24 := by
  have hp : 0 < B := by linarith
  have hh : 2 ≤ B^3 := (by linarith : 2 ≤ B).trans (le_self_pow₀ (by linarith) (by norm_num))
  have h1 := (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/B^7)).trans_eq
    (show B^3*(1/B^7) = 1/B^4 by field_simp;ring)
  linarith only [h1,hε]

theorem mesh_shear (hB : 256 ≤ B) (hH : 0 < H)
    (hQ : 1 ≤ B*|Q|) (ht : 0 < θ) (ht' : θ ≤ thetaQ B)
    (hu : H*|u| ≤ R) (hd : H*|d| ≤ V) (hr : R*V/H ≤ B)
    {w : ℝ} (hw : |w| ≤ θ*H) :
    |w| * |u| * |d| ≤ 1/B^7*|Q| := by
  have hp : 0 < B := by linarith
  have hR := (by positivity : 0 ≤ H*|u|).trans hu
  have hd' : H*|u| * |d| ≤ B := by
    have hv := (mul_le_mul hu hd (by positivity) hR).trans ((div_le_iff₀ hH).mp hr)
    apply le_of_mul_le_mul_left _ hH
    linarith only [hv]
  calc
    _ ≤ θ*H*|u| * |d| := by gcongr
    _ = θ*(H*|u| * |d|) := by ring
    _ ≤ thetaQ B*B := mul_le_mul ht' hd' (by positivity) (ht.le.trans ht')
    _ ≤ thetaQ B*B*(B*|Q|) := le_mul_of_one_le_right (by unfold thetaQ;positivity) hQ
    _ = _ := by unfold thetaQ; field_simp;ring

#print axioms mesh
#print axioms mesh_small
#print axioms mesh_shear
end PaperII.YChart.Swap

