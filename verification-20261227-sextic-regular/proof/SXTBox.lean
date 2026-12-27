import SXTConvert
import SXTPrices
import SXFVolume
import SXATransport
import TNetCost

/-! II1362–1366, II1388–1392. The box of I1574 with B₀ enlarged to H² up to
the chart loss has four-sample cost H²⁷. This common enlargement
avoids displacing an anchor or summing over the smaller sub-boxes. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperII.SRChart
open PaperII.FChart (RefRates Valid NetBounds OrderedBox ordered_net Rect signed_spacing)
namespace PaperII.SFChart

variable {B H P t W K β : ℝ}

def Realized (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 6) :=
  PathInput H K B p σ J ∧ σ*σ = 1 ∧ Valid B p

def region (H K B σ : ℝ) (c : Test) : Set (CoefficientSpace 6) :=
  {J | ∃ p G, Realized H K B p σ J ∧
    ReadyTest c p (σ*step c B H) B G ∧ H^175/B^20000*2^150 ≤ G}

theorem ordered_envelope (hh : 1 ≤ H) {q : ℝ} {x : Gp}
    (h : Rect H (H^2) (H^2) H W q x) :
    OrderedBox (H^3) (H^2) H W q x := by
  obtain ⟨a,b,c,d,e,f,hq⟩ := h
  have hz : H ≠ 0 := by positivity
  refine ⟨?_,hq⟩
  intro i
  fin_cases i
  · change |x 0| ≤ W*(H^3/H^2)
    rw [show H^3/H^2 = H from (div_eq_iff (pow_ne_zero 2 hz)).mpr (by ring)]
    exact a
  · change |x 1| ≤ W*(H^3/H)
    rw [show H^3/H = H^2 from (div_eq_iff hz).mpr (by ring)]
    exact b
  · rw [← pow_succ'] at c
    exact c
  · rw [mul_div_assoc] at d
    exact d
  · exact e
  · exact f

theorem region_cover (c : Test) {σ : ℝ} {n k : ℕ}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hh : B ≤ H)
    (hs : σ*σ = 1) (hk : B⁻¹ ≤ ((P^k)⁻¹)^2/16384)
    (ht : NetBounds P t B (100*(B^40)^3))
    (hc : ∀ (Δ : ℝ) (p : Tuple (c.cert.m-1)),
      Signed c.cert k n P Δ p → Alternative 6 P Δ β p) :
    SampleCover (c.cert.m-1) P K t β (B^20000) (H^175) (H^9) 1 (region H K B σ c) := by
  let W := 100*(B^40)^3
  let levels := fun i : Fin (c.cert.m-1) => σ*step c B H*((i.val:ℝ)+1)
  have b := ht.scale
  have h := b.trans hh
  have h0 := zero_lt_one.trans_le h
  have hBD : B ≤ B^40 := le_self_pow₀ b (by decide)
  have hD := b.trans hBD
  have hw : B ≤ W := hBD.trans ht.width
  have hw1 := b.trans hw
  have hw3 : H^2 ≤ W*H^3 := (pow_le_pow_right₀ h (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_left (by positivity) hw1)
  have hw2 : H ≤ W*H^2 := (le_self_pow₀ h (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hw1)
  obtain ⟨N,net,hN,hnet,_,hrnd⟩ := ordered_net h hw1 hw3 hw2 levels
  refine ⟨by positivity,by positivity,zero_le_one,{0},N,fun _ => net,?_,?_,fun _ => hnet,?_⟩
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using one_le_pow₀ (n:=20000) b
  · have ho : 0 ≤ FChart.orderedCost W := by
      unfold FChart.orderedCost FChart.orderedFactor FChart.prodCost
      positivity
    have hm : FChart.orderedCost W ≤ B^20000 :=
      (le_mul_of_one_le_right ho (one_le_pow₀ (n:=2) (one_le_pow₀ (n:=29) b))).trans ht.ordered
    rw [show (H^3)^3 * H^2 / H^2 = H^9 by rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 h0.ne'),← pow_mul]] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  rintro J ⟨p,G,⟨hp,_,ha,hχ,hd,_⟩,htest,hpay⟩
  have h2 : 2*B ≤ B^40 := calc
    _ ≤ B*B := by gcongr; linarith
    _ = B^2 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have bound (a : ℝ) (ha : |a| ≤ B) (z : ℝ) (hz : 0 < z) :
      2*(z*|a|) ≤ B^40*z := by
    rw [mul_left_comm 2, mul_comm (B^40)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans h2) hz.le
  have hr : 2*p.r H ≤ B^40*H := bound _ ha H h0
  have hv : 2*p.v H ≤ B^40*H^2 := (bound _ hχ H h0).trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by positivity))
  have hu : 2*p.u H ≤ B^40*H^2 := bound _ hd _ (by positivity)
  have hcap : H*H^2 ≤ B^40*H*H^2 := by
    rw [mul_assoc (B^40)]
    exact le_mul_of_one_le_left (by positivity) hD
  obtain ⟨_,hs',hroom,hst,_⟩ := signed_spacing c.flow hB hh hs
  obtain ⟨l,x,hwin,hcomp,hl,hx,hy⟩ := convert_path c k n hp hP b hn.le hk
    hs' hroom hst h0 htest hpay h0 (sq_pos_of_pos h0) (sq_pos_of_pos h0) hD hBD hcap hr hv hu
  have hf := hrnd l (hl.trans hw) x (hx.trans hw) (by
    intro i
    obtain ⟨z,y,hz,hy',he⟩ := hy i
    exact ⟨z,y,ordered_envelope h hz,hy'.trans hw,he⟩)
  refine ⟨0,Finset.mem_singleton_self _,x,hwin,⟨hf.1.trans ht.ordRad,?_⟩,hc _ _ hcomp⟩
  intro i
  obtain ⟨g,hg,u,hu,hb⟩ := hf.2 i
  exact ⟨g,hg,u,hu,hb.trans ht.ordRad⟩

#print axioms ordered_envelope
#print axioms region_cover
end PaperII.SFChart
