import HLYAnchored
import HLYPhysicalBudget
import HLASharpRealized
import DTagScale
import HLFResidual
import HLAYExtract

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

structure Width (H U x : ℝ) : Prop where
  base : 1 ≤ U
  low : H*|x| ≤ U
  high : U ≤ 4*max 1 (H*|x|)

structure Control (B L H U V W : ℝ) (p : Gp) : Prop where
  b : 8 ≤ B
  l : B^60 ≤ L
  h : 1 ≤ H
  up : ∀ i, |p i| ≤ B
  sig : 1 ≤ B*|p 1|
  small : |p 5| ≤ 1/4
  a : Width H U (p 0)
  d : Width H V (p 3)
  f : Width H W (p 5)

def GridSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sign_eq {x : ℝ} (h : x*x = 1) : GridSign x = x := by
  rw [← sq] at h
  rcases sq_eq_one_iff.mp h with e|e <;> rw [e] <;> norm_num [GridSign]

theorem sign_abs {x : ℝ} (h : x*x = 1) : |x| = 1 := by
  rw [← sq] at h
  rcases sq_eq_one_iff.mp h with e|e <;> simp [e]

theorem Width.upper {x : ℝ} (hu : Width H U x) (hb : 8 ≤ B) (h : 1 ≤ H) (hx : |x| ≤ B) :
    U ≤ 4*(H*B) :=
  hu.high.trans (mul_le_mul_of_nonneg_left (max_le
    (one_le_mul_of_one_le_of_one_le h (by linarith))
    (mul_le_mul_of_nonneg_left hx (by linarith))) (by norm_num))

theorem Width.active {x : ℝ} (hu : Width H U x) (hb : 8 ≤ B) (h : 1 ≤ H)
    (hv : V ≤ 4*(H*B)) (hl : B^20*H ≤ U*V) :
    1 ≤ H*|x| ∧ U ≤ 4*(H*|x|) := by
  have b : 1 ≤ B := by linarith
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hb 2
  have h₃ : 16*B < B^20 := calc
    _ < B^2*B := by gcongr; linarith
    _ = B^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have u : 1 ≤ H*|x| := by
    by_contra! hh
    have h4 : U ≤ 4 := by simpa only [max_eq_left hh.le,mul_one] using hu.high
    have hp := (hl.trans (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hu.base))).trans
      (mul_le_mul_of_nonneg_right h4 (by positivity))
    linarith only [hp,mul_lt_mul_of_pos_right h₃ (zero_lt_one.trans_le h)]
  exact ⟨u,by simpa only [max_eq_right u] using hu.high⟩

theorem relative_ratio {a b : ℝ} (hr : Rel B⁻¹ a b) (hb : b ≠ 0)
    (he : B⁻¹ ≤ ε/2^24) (hε : 0 < ε) : |a/b-1| ≤ ε/2048 := by
  rw [div_sub_one hb,abs_div,div_le_iff₀ (abs_pos.mpr hb)]
  exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

#print axioms sign_eq
#print axioms sign_abs
#print axioms Width.upper
#print axioms Width.active
#print axioms relative_ratio
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem axis_widen {A D X x : ℝ} (h : AxisBounds A X x) (hx : 0 ≤ X) (hAD : A ≤ D) :
    AxisBounds D X x :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hAD (abs_nonneg _)),
   h.2.trans (mul_le_mul_of_nonneg_right hAD hx)⟩

theorem axis_mul {A D X Y x y : ℝ} (ha : 0 ≤ A) (_hd : 0 ≤ D) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : AxisBounds A X x) (k : AxisBounds D Y y) : AxisBounds (A*D) (X*Y) (x*y) := by
  unfold AxisBounds
  rw [abs_mul]
  exact ⟨(mul_le_mul h.1 k.1 hy (by positivity)).trans_eq (by ring),
    (mul_le_mul h.2 k.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)⟩

theorem axis_inv {A X x : ℝ} (hx : 0 < X) (h : AxisBounds A X x) :
    AxisBounds A X⁻¹ (1/x) := by
  have he := abs_pos.mpr (h.ne_zero hx)
  constructor
  · rw [abs_div,abs_one,← one_div,← mul_div_assoc,div_le_div_iff₀ hx he,one_mul,mul_one]
    exact h.2
  · rw [abs_div,abs_one,← one_div,← mul_div_assoc,div_le_div_iff₀ he hx,one_mul,mul_one]
    exact h.1

theorem axis_rate {x : ℝ} (h : Width H U x) (hH : 1 ≤ H)
    (hu : U ≤ 4*(H*|x|)) (hl : 8 ≤ L) :
    AxisBounds L (U/H) x := by
  have hh := zero_lt_one.trans_le hH
  constructor
  · rw [div_le_iff₀ hh]
    exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ L by linarith) (mul_nonneg hh.le (abs_nonneg x))])
  · rw [← mul_div_assoc,le_div_iff₀ hh,mul_comm]
    exact h.low.trans (le_mul_of_one_le_left (zero_le_one.trans h.base) (by linarith))

theorem axis_two {x y : ℝ} (hl : 8 ≤ L) (hh : 1 ≤ H) (hu : 1 ≤ U)
    (h : AxisBounds L H x) (k : AxisBounds L (U/H) y) :
    AxisBounds (L^2) U (x*y) := by
  have q := axis_mul (by positivity) (by positivity) (by positivity) (by positivity) h k
  rwa [← sq,mul_div_cancel₀ _ (by positivity : H ≠ 0)] at q

theorem pay {G : ℝ} (hl : 8 ≤ L) (hg : 0 < G) :
    G/L^80000*2^7800*(L^10)^7000 ≤ G := by
  have b : 1 ≤ L := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc G]
  have h : (2:ℝ)^7800*(L^10)^7000 ≤ L^80000 := calc
    _ ≤ L^7800*(L^10)^7000 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by linarith) 7800) (by positivity)
    _ = L^(7800+10*7000) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  exact mul_le_mul_of_nonneg_left h hg.le

#print axioms axis_widen
#print axioms axis_mul
#print axioms axis_inv
#print axioms axis_rate
#print axioms axis_two
#print axioms pay
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

variable {Q : ℝ}

structure Step (H Q s : ℝ) : Prop where
  pos : 0 < s
  lo : H ≤ 2*Q*s
  hi : Q*s ≤ 4*H

theorem Step.fits (t : Step H Q s) (hb : 8 ≤ B) (_hh : 1 ≤ H) (hq : B^8 ≤ Q) :
    s*4 ≤ H/2 ∧ 8*s*B^2 ≤ B⁻¹*H := by
  have b : 1 ≤ B := by linarith
  have q : 32*B^3 ≤ Q := calc
    _ ≤ B^2*B^3 := mul_le_mul_of_nonneg_right
      ((by norm_num : (32:ℝ) ≤ 8^2).trans (pow_le_pow_left₀ (by norm_num) hb _)) (by positivity)
    _ = B^5 := by ring
    _ ≤ _ := (pow_le_pow_right₀ b (by decide)).trans hq
  have hp := mul_le_mul_of_nonneg_right q t.pos.le
  constructor
  · have hm : 32 ≤ Q := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ b)).trans q
    linarith only [mul_le_mul_of_nonneg_right hm t.pos.le,t.hi]
  · rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith only [hp,t.hi]

theorem Step.axis (t : Step H Q s) (hq : 8 ≤ Q) (hh : 1 ≤ H)
    (hs : |w| = s) (hl : 2*Q ≤ L) : AxisBounds L H w := by
  constructor
  · rw [hs]
    exact t.lo.trans (mul_le_mul_of_nonneg_right hl t.pos.le)
  · rw [hs]
    have h := mul_le_mul_of_nonneg_right hq t.pos.le
    linarith only [t.hi,h,t.pos,hh,mul_le_mul_of_nonneg_right
      (show 1 ≤ L by linarith) (zero_le_one.trans hh)]

theorem d_spacing {d : ℝ} (hh : 1 ≤ H) (hq : 0 < Q)
    (hd : Width H V d) (hv : V ≤ 4*(H*|d|)) (σ : ℝ) :
    ∃ s, Step H Q s ∧ σ*s*d = σ*GridSign d*(V/Q) := by
  have hp : 0 < H*|d| := by linarith [hd.base]
  have h := pos_of_mul_pos_right hp (zero_le_one.trans hh)
  have hv' := zero_lt_one.trans_le hd.base
  refine ⟨V/Q/|d|,⟨by positivity,?_,?_⟩,?_⟩
  · have he : 2*Q*(V/Q/|d|) = 2*V/|d| := by field_simp;ring
    rw [he,le_div_iff₀ h]
    linarith [hd.low]
  · rw [← mul_div_assoc,mul_div_cancel₀ V hq.ne',div_le_iff₀ h]
    linarith only [hv]
  · have he : GridSign d * |d| = d := by
      unfold GridSign
      split
      · next h => rw [one_mul,abs_of_nonneg h]
      next h => rw [abs_of_neg (lt_of_not_ge h)];ring
    calc
      _ = σ*(V/Q/|d|)*(GridSign d * |d|) := by rw [he]
      _ = _ := by field_simp;ring

theorem e_spacing {d f : ℝ} (hh : 1 ≤ H) (hq : 0 < Q)
    (hd : |d| ≤ 1/2) (hf : |f| ≤ 1/4) (σ : ℝ) :
    ∃ s, Step H Q s ∧ σ*s*(1+d*f) = σ*(H/Q) := by
  have h : |d*f| ≤ 1/2*(1/4) := by
    rw [abs_mul]
    exact mul_le_mul hd hf (abs_nonneg _) (by norm_num)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp : 0 < 1+d*f := by linarith
  refine ⟨H/Q/(1+d*f),⟨by positivity,?_,?_⟩,?_⟩
  · rw [mul_assoc,← mul_div_assoc,mul_div_cancel₀ H hq.ne',← mul_div_assoc,le_div_iff₀ hp]
    nlinarith
  · rw [← mul_div_assoc,mul_div_cancel₀ H hq.ne',div_le_iff₀ hp]
    nlinarith
  · rw [mul_assoc,div_mul_cancel₀ _ hp.ne']

#print axioms Step.fits
#print axioms Step.axis
#print axioms d_spacing
#print axioms e_spacing
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

variable {Q R x y : ℝ}

theorem large_ratio (hb : 8 ≤ B) (hh : 1 ≤ H) (hs : Step H Q s)
    (hw : |w| = s) (hx : U ≤ 4*(H*|x|)) (hy : V ≤ 4*(H*|y|))
    (hv : 1 ≤ V) (hr : B^8*Q*H ≤ U*V) :
    2*B^2 ≤ |w*x*y| := by
  have b : 1 ≤ B := by linarith
  have h := zero_lt_one.trans_le hh
  have hq := pos_of_mul_pos_left (h.trans_le hs.lo) hs.pos.le
  have q : 0 < Q := by linarith
  have h₈ : 64*B^2 ≤ B^8 := calc
    _ ≤ B^2*B^2 := mul_le_mul_of_nonneg_right
      ((by norm_num : (64:ℝ) ≤ 8^2).trans (pow_le_pow_left₀ (by norm_num) hb _)) (sq_nonneg _)
    _ = B^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_mul,abs_mul,hw]
  apply le_of_mul_le_mul_right _ (show 0 < 32*Q*H by positivity)
  calc
    _ = 64*B^2*Q*H := by ring
    _ ≤ B^8*Q*H := by gcongr
    _ ≤ U*V := hr
    _ ≤ 4*(H*|x|)*(4*(H*|y|)) := mul_le_mul hx hy (zero_le_one.trans hv) (by positivity)
    _ = H*(16*H*|x| * |y|) := by ring
    _ ≤ (2*Q*s)*(16*H*|x| * |y|) :=
      mul_le_mul_of_nonneg_right hs.lo (by positivity)
    _ = _ := by ring

theorem small_ratio (hb : 8 ≤ B) (hh : 1 ≤ H) (hs : Step H Q s)
    (hx : Width H U x) (hy : Width H V y)
    (hr : U*V ≤ R*H) (hq : B^8*R ≤ Q) :
    2*(s*|x| * |y|) ≤ B⁻¹ := by
  have b : 1 ≤ B := by linarith
  have h := zero_lt_one.trans_le hh
  have hq' := pos_of_mul_pos_left (h.trans_le hs.lo) hs.pos.le
  have q : 0 < Q := by linarith
  have r := pos_of_mul_pos_left (lt_of_lt_of_le
    (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hx.base hy.base)) hr) h.le
  have e : 8*B ≤ B^8 := calc
    _ ≤ B*B := by gcongr
    _ = B^2 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [← one_div,le_div_iff₀ (by positivity) ]
  apply le_of_mul_le_mul_left _ (show 0 < Q*H by positivity)
  calc
    _ = (Q*s)*(2*B*H*|x| * |y|) := by ring
    _ ≤ (4*H)*(2*B*H*|x| * |y|) := mul_le_mul_of_nonneg_right hs.hi (by positivity)
    _ = 8*B*((H*|x|)*(H*|y|)) := by ring
    _ ≤ 8*B*(U*V) := mul_le_mul_of_nonneg_left
      (mul_le_mul hx.low hy.low (by positivity) (zero_le_one.trans hx.base)) (by positivity)
    _ ≤ 8*B*(R*H) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 8*B*R*H := by ring
    _ ≤ Q*H := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right e r.le).trans hq) h.le
    _ = _ := by ring

theorem small_div (hb : 8 ≤ B) (hy : 2*B^2 ≤ |y|) (hx : |x| ≤ 2*B) :
    |x/y| ≤ B⁻¹ := by
  have h : 0 < |y| := lt_of_lt_of_le (by positivity) hy
  rw [abs_div,← one_div,div_le_div_iff₀ h (by positivity),one_mul]
  nlinarith

#print axioms large_ratio
#print axioms small_ratio
#print axioms small_div
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

def Calibrated (B L H ε : ℝ) (p : Gp) (σ d₀ : ℝ) (m : Model)
    (q : ℝ) (i : Fin 6) (G : ℝ) : Prop :=
  ∃ s x y z h u v w : ℝ, 0 < s ∧ s*4 ≤ H/2 ∧ 8*s*B^2 ≤ B⁻¹*H ∧
    0 < h ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    AxisBounds (L^10) (m.first h u w) x ∧ AxisBounds (L^10) (m.middle h u w) y ∧
    AxisBounds (L^10) (m.third h v w) z ∧ G/L^80000*2^7800*(L^10)^7000 ≤ m.gain h u v w ∧
    ((i = 4 ∧ q = σ*s*(1+d₀*p 5) ∧ |p 5| ≤ 1/4 ∧ |σ*s| * |p 3| * |p 5| ≤ ε/2^24) ∨
     (i = 3 ∧ q = σ*s*p 3 ∧ p 3 ≠ 0)) ∧
    (∀ r : ℝ → Gp, (∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, Rel B⁻¹ (r t j) (p j)) →
      RateWindow m ε 1 (fun t => diagonalState (inverseAxes x y z)
        (centralRate (σ*s) (r t 0) (r t 1) (r t 3) (r t 5))))

theorem Control.bl (c : Control B L H U V W p) : B ≤ L :=
  (le_self_pow₀ (by linarith [c.b]) (by decide : 60 ≠ 0)).trans c.l

theorem Control.big (c : Control B L H U V W p) : 8 ≤ L := c.b.trans c.bl

theorem Control.be (c : Control B L H U V W p) : B⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [c.b])

theorem Control.threshold (c : Control B L H U V W p) :
    B^20 ≤ B^60 := pow_le_pow_right₀ (by linarith [c.b]) (by decide)

theorem Control.left (c : Control B L H U V W p) (hu : B^20*H ≤ U*V) :
    U ≤ 4*(H*|p 0|) ∧ V ≤ 4*(H*|p 3|) :=
  ⟨(c.a.active c.b c.h (c.d.upper c.b c.h (c.up _)) hu).2,
    (c.d.active c.b c.h (c.a.upper c.b c.h (c.up _)) (hu.trans_eq (mul_comm _ _))).2⟩

theorem Control.two_step (c : Control B L H U V W p) {k : ℕ} (hk : k ≤ 59) :
    2*B^k ≤ L := by
  have b : 1 ≤ B := by linarith [c.b]
  calc
    _ ≤ B*B^k := mul_le_mul_of_nonneg_right (by linarith [c.b]) (by positivity)
    _ = B^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := (pow_le_pow_right₀ b (by omega : k+1 ≤ 60)).trans c.l

theorem widened {k : ℕ} {a x : ℝ} (hl : 8 ≤ L) (ha : 0 ≤ a) (hk : k ≤ 10)
    (hx : AxisBounds (L^k) a x) : AxisBounds (L^10) a x :=
  axis_widen hx ha (pow_le_pow_right₀ (by linarith) hk)

#print axioms Control.bl
#print axioms Control.big
#print axioms Control.be
#print axioms Control.threshold
#print axioms Control.left
#print axioms Control.two_step
#print axioms widened
end PaperII.LYChart
end


noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem chain_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (hb : B⁻¹ ≤ ε/2^24) (d₀ : ℝ)
    (hu : B^20*H ≤ U*V) (hf : B^20*H ≤ V*W) :
    Calibrated B L H ε p σ d₀ .Cb (σ*GridSign (p 3)*(V/B^8)) 3 (U^640*V^1160*W^639) := by
  have b : 1 ≤ B := by linarith [c.b]
  have hl := c.big
  have h := zero_lt_one.trans_le c.h
  have u := zero_lt_one.trans_le c.a.base
  have v := zero_lt_one.trans_le c.d.base
  have f := zero_lt_one.trans_le c.f.base
  obtain ⟨ha,hd⟩ := c.left hu
  have hF := (c.f.active c.b c.h (c.d.upper c.b c.h (c.up 3)) (hf.trans_eq (mul_comm _ _))).2
  obtain ⟨s,t,hq⟩ := d_spacing c.h (by positivity : 0 < B^8) c.d hd σ
  have hw : |σ*s| = s := by rw [abs_mul,sign_abs hσ,one_mul,abs_of_pos t.pos]
  have hw' := abs_pos.mp (hw.symm ▸ t.pos : 0 < |σ*s|)
  have ht : B^8 ≤ B^8 := pow_le_pow_right₀ b (by decide)
  have h8 := c.b.trans (le_self_pow₀ b (by decide : 8 ≠ 0))
  obtain ⟨hr,hs⟩ := t.fits c.b c.h ht
  have hx := t.axis (h8.trans ht) c.h hw (c.two_step (by decide))
  have hy := axis_rate c.a c.h ha hl
  have hz := axis_rate c.d c.h hd hl
  have a0 := hy.ne_zero (by positivity)
  have d0 := hz.ne_zero (by positivity)
  have hf' := axis_rate c.f c.h hF hl
  have f0 := hf'.ne_zero (by positivity)
  have h16 : B^8*B^8*H ≤ B^20*H := by
    rw [← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
  have hbig := large_ratio c.b c.h t hw ha hd c.d.base (h16.trans hu)
  have hbig' := large_ratio c.b c.h t hw hd hF c.f.base (h16.trans hf)
  have ax := axis_two hl c.h c.a.base hx hy
  have ay := axis_two hl c.h c.d.base hx hz
  have az := axis_two hl c.h c.f.base hx hf'
  have ayz := axis_mul (by positivity) (by positivity) v.le f.le ay az
  have axyz := axis_mul (by positivity) (by positivity) u.le (mul_pos v f).le ax ayz
  rw [show L^2*(L^2*L^2)=L^6 by ring,← mul_assoc U,
    show σ*s*p 0*(σ*s*p 3*(σ*s*p 5))=(σ*s)^3*p 0*p 3*p 5 by ring] at axyz
  rw [show L^2*L^2=L^4 by ring,show σ*s*p 3*(σ*s*p 5)=(σ*s)^2*p 3*p 5 by ring] at ayz
  refine ⟨s,(σ*s)^3*p 0*p 3*p 5,(σ*s)^2*p 3*p 5,σ*s*p 5,U,V,V,W,t.pos,hr,hs,u,v,v,f,
    widened hl (by positivity : 0 ≤ U*V*W) (by decide : 6 ≤ 10) axyz,
    widened hl (by positivity : 0 ≤ V*W) (by decide : 4 ≤ 10) ayz,
    widened hl f.le (by decide : 2 ≤ 10) az,
    pay hl (by positivity),Or.inr ⟨rfl,hq.symm,d0⟩,?_⟩
  intro r hrel
  apply central_chain (a:=fun t => r t 0) (b:=fun t => r t 1) (d:=fun t => r t 3)
    (f:=fun t => r t 5) hw' a0 d0 f0 hε
  intro z hzt
  have h₀ := (hrel z hzt 1).bound c.be
  have he : B⁻¹ ≤ ε/2048 := by linarith
  exact ⟨relative_ratio (hrel z hzt 0) a0 hb hε,
    (small_div c.b hbig (h₀.trans (mul_le_mul_of_nonneg_left (c.up 1) (by norm_num)))).trans he,
    relative_ratio (hrel z hzt 3) d0 hb hε,
    (small_div c.b hbig' (by rw [abs_one];linarith : |(1:ℝ)| ≤ 2*B)).trans he,
    relative_ratio (hrel z hzt 5) f0 hb hε⟩

#print axioms chain_calibration
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem linear_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (hb : B⁻¹ ≤ ε/2^24) (d₀ : ℝ)
    (hu : B^60*H ≤ U*V) (hf : V*W ≤ B^20*H) :
    Calibrated B L H ε p σ d₀ .Le (σ*GridSign (p 3)*(V/B^28)) 3 (H^1145*U^581*V^3) := by
  have b : 1 ≤ B := by linarith [c.b]
  have hl := c.big
  have h := zero_lt_one.trans_le c.h
  have u := zero_lt_one.trans_le c.a.base
  have v := zero_lt_one.trans_le c.d.base
  have f := zero_lt_one.trans_le c.f.base
  obtain ⟨ha,hd⟩ := c.left ((mul_le_mul_of_nonneg_right c.threshold h.le).trans hu)
  obtain ⟨s,t,hq⟩ := d_spacing c.h (by positivity : 0 < B^28) c.d hd σ
  have hw : |σ*s| = s := by rw [abs_mul,sign_abs hσ,one_mul,abs_of_pos t.pos]
  have hw' := abs_pos.mp (hw.symm ▸ t.pos : 0 < |σ*s|)
  have ht : B^8 ≤ B^28 := pow_le_pow_right₀ b (by decide)
  have h8 := c.b.trans (le_self_pow₀ b (by decide : 8 ≠ 0))
  obtain ⟨hr,hs⟩ := t.fits c.b c.h ht
  have hx := t.axis (h8.trans ht) c.h hw (c.two_step (by decide))
  have hy := axis_rate c.a c.h ha hl
  have hz := axis_rate c.d c.h hd hl
  have a0 := hy.ne_zero (by positivity)
  have d0 := hz.ne_zero (by positivity)
  have hbig := large_ratio c.b c.h t hw ha hd c.d.base (by
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide : 8+28 ≤ 60)) h.le).trans hu)
  have hsmall := small_ratio c.b c.h t c.d c.f hf (by rw [← pow_add])
  refine ⟨s,(σ*s)^2*p 0,σ*s,1/p 3,H,U,V,W,t.pos,hr,hs,h,u,v,f,?_,?_,?_,
    pay hl (by positivity),Or.inr ⟨rfl,hq.symm,d0⟩,?_⟩
  · have a := axis_two hl c.h c.a.base hx hy
    have k := axis_mul (by positivity) (by positivity) u.le h.le a hx
    rw [show L^2*L=L^3 by ring,show σ*s*p 0*(σ*s)=(σ*s)^2*p 0 by ring] at k
    exact widened hl (by positivity : 0 ≤ U*H) (by decide : 3 ≤ 10) k
  · exact axis_widen hx h.le (le_self_pow₀ (by linarith) (by decide))
  · have k := axis_inv (by positivity) hz
    rw [inv_div] at k
    exact axis_widen k (by positivity : 0 ≤ H/V) (le_self_pow₀ (by linarith) (by decide))
  intro r hrel
  apply central_linear (a:=fun t => r t 0) (b:=fun t => r t 1) (d:=fun t => r t 3)
    (f:=fun t => r t 5) hw' a0 d0 hε
  intro z hzt
  have h₀ := (hrel z hzt 1).bound c.be
  have h₁ := (hrel z hzt 5).bound c.be
  have he : B⁻¹ ≤ ε/2048 := by linarith
  refine ⟨relative_ratio (hrel z hzt 0) a0 hb hε,
    (small_div c.b hbig (h₀.trans (mul_le_mul_of_nonneg_left (c.up 1) (by norm_num)))).trans he,
    relative_ratio (hrel z hzt 3) d0 hb hε,?_⟩
  rw [abs_mul,abs_mul,hw]
  apply le_trans _ (hsmall.trans he)
  have hp := t.pos
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ s*|p 3| by positivity)]

#print axioms linear_calibration
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

variable {M x y : ℝ}
theorem mixed_side (hh : 1 ≤ H) (hb : 8 ≤ B) (hl : 8 ≤ L) (hm : 1 ≤ M)
    (t : Step H (L*B^18) s) (hw : |w| = s)
    (hx : H*|x| ≤ 2*M) (hy : 1 ≤ B*|y|) :
    |w*x/(M/(L*B^8)*y)| ≤ B⁻¹ := by
  have b : 1 ≤ B := by linarith
  have h := zero_lt_one.trans_le hh
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hy) (by linarith : 0 ≤ B)
  have hc : 8*B^2*B^8 ≤ B^18 := calc
    _ ≤ B*B^2*B^8 := by gcongr
    _ = B^11 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have hs := t.pos
  have hh' : s*|x| *B^2 ≤ M/(L*B^8) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 8*H by positivity)
    calc
      _ = 8*B^2*B^8*(L*s*(H*|x|)) := by ring
      _ ≤ B^18*(L*s*(H*|x|)) := by gcongr
      _ = L*B^18*s*(H*|x|) := by ring
      _ ≤ (4*H)*(2*M) := mul_le_mul t.hi hx (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_div,abs_mul,hw,abs_mul,abs_of_pos (show 0 < M/(L*B^8) by positivity),
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le b)
  calc
    _ = s*|x| *B^2 := by ring
    _ ≤ M/(L*B^8) := hh'
    _ ≤ M/(L*B^8)*(B*|y|) := le_mul_of_one_le_right (by positivity) hy
    _ = _ := by ring

theorem mixed_d (hh : 1 ≤ H) (hb : 8 ≤ B) (hl : 8 ≤ L) (hm : 1 ≤ M)
    (hε : 0 < ε) (he : B⁻¹ ≤ ε/2^24)
    (hx : H*|x| ≤ 2*V) (hr : M*V ≤ L*H) :
    |M/(L*B^8)*x| ≤ ε^2/(2048*1) := by
  have h := zero_lt_one.trans_le hh
  have b : 1 ≤ B := by linarith
  have e : 2*B^2 ≤ B^8 := by
    calc
      _ ≤ B*B^2 := by gcongr;linarith
      _ = B^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_mul,abs_of_pos (show 0 < M/(L*B^8) by positivity)]
  refine le_trans (b:=(B⁻¹)^2) ?_ ((pow_le_pow_left₀ (by positivity) he 2).trans ?_)
  · rw [inv_pow,← one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_of_mul_le_mul_left _ h
    calc
      _ = M*(H*|x|)*B^2 := by ring
      _ ≤ M*(2*V)*B^2 := by gcongr
      _ = M*V*(2*B^2) := by ring
      _ ≤ L*H*B^8 := mul_le_mul hr e (by positivity) (by positivity)
      _ = _ := by ring
  · rw [div_pow]
    gcongr;norm_num

#print axioms mixed_side
#print axioms mixed_d
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem mixed_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hb : B⁻¹ ≤ ε/2^24) {d₀ : ℝ} (hd₀ : |d₀| ≤ 1/2)
    (ha : U*V ≤ B^60*H) (hf : V*W ≤ L*H) :
    Calibrated B L H ε p σ d₀ .Me (σ*(H/(L*B^18))) 4 (H^1305) := by
  have b₀ := c.b
  have b : 1 ≤ B := by linarith
  have hl := c.big
  have l : 1 ≤ L := by linarith
  have h := zero_lt_one.trans_le c.h
  let M := max U W
  let m := M/(L*B^8)
  have um : U ≤ M := le_max_left _ _
  have wm : W ≤ M := le_max_right _ _
  have hm := c.a.base.trans um
  have hV := c.d.base
  have mb : M*V ≤ L*H := by
    rcases le_total U W with hu|hu
    · rw [show M = W from max_eq_right hu,mul_comm]
      exact hf
    rw [show M = U from max_eq_left hu]
    exact ha.trans (mul_le_mul_of_nonneg_right c.l h.le)
  obtain ⟨s,t,hq⟩ := e_spacing c.h (by positivity : 0 < L*B^18) hd₀ c.small σ
  have hw : |σ*s| = s := by rw [abs_mul,sign_abs hσ,one_mul,abs_of_pos t.pos]
  have h8 := c.b.trans (le_self_pow₀ b (by decide : 8 ≠ 0))
  have h18 : B^8 ≤ L*B^18 := (pow_le_pow_right₀ b (by decide : 8 ≤ 18)).trans
    (le_mul_of_one_le_left (by positivity) l)
  obtain ⟨hr,hs⟩ := t.fits c.b c.h h18
  have h₁ : 2*(L*B^18) ≤ L^2 := by
    rw [mul_left_comm,sq]
    exact mul_le_mul_of_nonneg_left (c.two_step (by decide)) (by positivity)
  have h₂ : L*B^8 ≤ L^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [c.two_step (by decide : 8 ≤ 59), show 0 < B^8 from by positivity]) (by positivity)
  have hx := t.axis (h8.trans h18) c.h hw h₁
  have hM : AxisBounds (L^2) M m := by
    have hlow : 1 ≤ L*B^8 := one_le_mul_of_one_le_of_one_le l (one_le_pow₀ b)
    have hp := zero_lt_one.trans_le hlow
    unfold AxisBounds m
    rw [abs_of_pos (by positivity : 0 < M/(L*B^8))]
    constructor
    · exact (mul_div_cancel₀ M hp.ne').symm.le.trans
        (mul_le_mul_of_nonneg_right h₂ (by positivity))
    · exact (div_le_self (by positivity) hlow).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ l))
  have hβ : AxisBounds L 1 (p 1) := by
    rw [AxisBounds,mul_one]
    exact ⟨c.sig.trans (mul_le_mul_of_nonneg_right c.bl (abs_nonneg _)),(c.up _).trans c.bl⟩
  have hxm := axis_mul (by positivity) (by positivity) h.le (by positivity) hx hM
  have hxmβ := axis_mul (by positivity) (by positivity) (by positivity) zero_le_one hxm hβ
  rw [mul_one,show L^2*L^2*L=L^5 by ring] at hxmβ
  have hsmall := small_ratio c.b c.h t c.d c.f hf (by
    rw [mul_comm _ L]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (by decide)) (by positivity))
  have m0 : 0 < m := by unfold m;positivity
  have b1 := hβ.ne_zero one_pos
  refine ⟨s,σ*s*m*p 1,σ*s,m,H,M,V,M,t.pos,hr,hs,h,by positivity,by positivity,by positivity,
    widened hl (by positivity : 0 ≤ H*M) (by decide : 5 ≤ 10) hxmβ,
    widened hl h.le (by decide : 2 ≤ 10) hx,
    widened hl (by positivity : 0 ≤ M) (by decide : 2 ≤ 10) hM,
    pay hl (by positivity),Or.inl ⟨rfl,hq.symm,c.small,?_⟩,?_⟩
  · rw [hw]
    linarith only [hsmall,hb,show 0 < B⁻¹ by positivity]
  intro r hrel
  apply central_mixed (a:=fun t => r t 0) (b:=fun t => r t 1) (d:=fun t => r t 3)
    (f:=fun t => r t 5) (abs_pos.mp (hw.symm ▸ t.pos : 0 < |σ*s|)) b1 m0.ne' hε one_pos
  intro z hzt
  have hside (j : Fin 6) {D : ℝ} (hw : Width H D (p j)) :
      H*|r z j| ≤ 2*D := calc
    _ ≤ H*(2*|p j|) := mul_le_mul_of_nonneg_left ((hrel z hzt j).bound c.be) h.le
    _ ≤ _ := by linarith only [hw.low]
  have small : B⁻¹ ≤ 1/2048 := by linarith only [h1,hb]
  refine ⟨(mixed_side c.h b₀ hl hm t hw ((hside 0 c.a).trans (by linarith)) c.sig).trans small,
    relative_ratio (hrel z hzt 1) b1 hb hε,
    mixed_d c.h b₀ hl hm hε hb (hside 3 c.d) mb,?_⟩
  have hlast := mixed_side c.h b₀ hl hm t hw ((hside 5 c.f).trans (by linarith))
    (show 1 ≤ B*|(1:ℝ)| by simpa using b)
  rw [mul_one] at hlast
  exact hlast.trans small

#print axioms mixed_calibration
end PaperII.LYChart
end


/-! II1592–1633, using II1451 and II1533. Case 20 uses its own cubic triple. Choose the perturbation margins before the chart
scale, and use the same level-selected tuple for both the original
coordinate windows and the comparison with the sampling determinant. -/
noncomputable section
open PaperII.LRChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

theorem sampling (hTable : PaperII.LRChart.CorrectTable) : ∃ k : Model → ℕ, ∀ a : ℕ, ∃ n : ℕ, Sampling k a n := by
  obtain ⟨k,hk⟩ := PaperII.LAChart.stable_windows hTable
  refine ⟨k,?_⟩
  intro a
  obtain ⟨n,hn⟩ := PaperII.LVChart.moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ m h₁ u₁ v₁ w₁ B E x y z Δ hh hU hV hW hB hE hx hy hz hΔ
  intro H U V W K J p f s σ R δ q i ε hf hp hs h4 hR hR' hH hu hv hw h₀ hb hd h₅ hδ he hc hrr
  have hε : 0 < ε := by unfold ε; positivity
  have h1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ P))
  have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,hf.sign,Real.sqrt_one]
  have hw' : |σ*s| = s := by rw [abs_mul,hσ,one_mul,abs_of_pos hs]
  have hnz := abs_pos.mp (hs.trans_eq hw'.symm)
  obtain ⟨g,r,l,hl,hg,hr⟩ := hp.anchored hR hH hu hv hw
    (by linarith only [he,h1]) (by linarith only [hs,hw',h4]) h₀ hb hd h₅
  have hrel := fun t ht => (hr t ht).1
  have hinit (j) : |f 0 j| ≤ 1/2 := (norm_le_pi_norm (f 0) j).trans hf.initial
  obtain ⟨T,hT,hq⟩ := choose_times hnz hε h1 hδ he hg hrel (hinit 3) hc
  refine ⟨picked m f s T,picked_window m hf hs h4 hT,?_,rfl,?_⟩
  · obtain ⟨x',y',z',hfac⟩ := PaperII.LRChart.signed_threshold m
      hh hU hV hW hB hx hy hz hΔ
    have hxyz : ∀ j, (![x,y,z] : Fin 3 → ℝ) j ≠ 0 := by
      intro j
      fin_cases j <;> simp [x',y',z']
    have hnorm := hg.diagonal (inverseAxes x y z) (fun j => inv_ne_zero (hxyz j))
    have hwindow := shifted_window m hε h1 hE hnorm (hrr r hrel) hT
    have hdet := PaperII.LAChart.signed_minor hTable m x' y' z' _ l
      (hk m P hP E hE _ hwindow) hfac
    rw [normalized_nodes m x' y' z' g T l] at hdet
    exact Or.inr ⟨_,hdet,hn P β hP hβ _ _
      (picked_moves m hT hg.1 hR' hl (fun t ht => (hr t ht).2.2.2))⟩
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  have hj : j.val+1 ≤ 3 := by omega
  have h := hr _ (hT.2 (j.val+1) hj).1
  have hi : i = 4 ∨ i = 3 := hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  refine ⟨h.2.1,?_⟩
  change |f (s*T (j.val+1)) i - _| ≤ _
  rw [h.2.2.1 i hi,hq _ hj,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact hinit i

#print axioms sampling
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

def Ordinary : Regime → Prop
  | .mixed | .linear | .chain => True
  | _ => False

def recipe : Regime → Model
  | .mixed => .Me
  | .linear => .Le
  | .chain => .Cb
  | .swapMixed => .Md
  | .swapCubic => .Cd

def spacing (B L H V σ d : ℝ) : Regime → ℝ
  | .mixed => σ*(H/(L*B^18))
  | .linear => σ*GridSign d*(V/B^28)
  | .chain => σ*GridSign d*(V/B^8)
  | _ => 0

theorem calibrate (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hb : B⁻¹ ≤ ε/2^24)
    {d₀ : ℝ} (hd₀ : |d₀| ≤ 1/2)
    {r : Regime} (ho : Ordinary r) (hr : Allowed (B^20) (B^60) L 1 H U V W 0 r) :
    Calibrated B L H ε p σ d₀ (recipe r)
      (spacing B L H V σ (p 3) r) (cutAxis r) (gain H U V W 0 r) := by
  cases r with
  | mixed => exact mixed_calibration c hσ hε h1 hb hd₀ hr.1 hr.2
  | linear => exact linear_calibration c hσ hε hb d₀ hr.1 hr.2.le
  | chain => exact chain_calibration c hσ hε hb d₀ hr.1 hr.2
  | swapMixed | swapCubic => exact False.elim ho

theorem Inside.larger {a d : ℝ} {x : Gp} (h : Inside H U V W a x)
    (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (hd : a ≤ d) :
    Inside H U V W d x := by
  obtain ⟨ha,hb,hc,he,hf,hg⟩ := h
  exact ⟨ha.trans (by gcongr),hb.trans (by gcongr),hc.trans (by gcongr),
    he.trans (by gcongr),hf.trans (by gcongr),hg.trans (by gcongr)⟩

theorem on_path {k : Model → ℕ} {a n : ℕ} (hsam : Sampling k a n)
    {P K : ℝ} {J : CoefficientSpace 11} (hP : 2 ≤ P)
    (c : Control B L H U V W p) (hb : B = P^a)
    (hk : ∀ m, B⁻¹ ≤ (P^(k m))⁻¹/2^24)
    (hpath : PathInput H K B p σ J)
    {r : Regime} (ho : Ordinary r) (hr : Allowed (B^20) (B^60) L 1 H U V W 0 r) :
    ∃ h : Tuple ((recipe r).m-1), PaperI.OriginalNets.Window K J h ∧
      Alternative 11 P (gain H U V W 0 r/L^80000) n h ∧ ‖h 0‖ ≤ L^10 ∧
      ∀ i : Fin ((recipe r).m-1), Inside H U V W (L^10) (h i.succ) ∧
        |h i.succ (cutAxis r) - spacing B L H V σ (p 3) r*((i.val:ℝ)+1)| ≤ 1 := by
  obtain ⟨f,hf,hp⟩ := hpath
  have h₀ : |f 0 3| ≤ 1/2 := (norm_le_pi_norm (f 0) 3).trans hf.initial
  have h1 := inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ P by linarith) (n:=k (recipe r)))
  have hl := c.big
  have hn := c.b
  obtain ⟨s,x,y,z,h,u,v,w,hs,hr',hfit,hh,hu,hv,hw,hx,hy,hz,hg,hq,hrate⟩ :=
    calibrate c hf.sign (by positivity) h1 (hk _) h₀ ho hr
  obtain ⟨g,hwin,hdet,hg0,hbounds⟩ := hsam P n hP le_rfl (recipe r) h u v w (L^10) 1 x y z _
    hh hu hv hw (one_le_pow₀ (by linarith)) one_pos hx hy hz hg
    hf (hp s hs hr' hfit) hs hr' hn hb.le c.h c.a.base c.d.base c.f.base c.a.low
    (c.up 1) c.d.low c.f.low (by positivity) (hk _) hq hrate
  refine ⟨g,hwin,hdet,by rw [hg0,norm_zero];positivity,?_⟩
  intro i
  obtain ⟨hi,hb'⟩ := hbounds i
  exact ⟨hi.larger c.h c.a.base c.d.base c.f.base
    (pow_le_pow_left₀ (by positivity) c.bl 10),hb'.trans (by norm_num)⟩

#print axioms calibrate
#print axioms Inside.larger
#print axioms on_path
end PaperII.LYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)

namespace Actual

def width (H x : ℝ) := 2*max 1 (H*|x|)

def branch (B L H : ℝ) (p : Gp) :=
  select (B^20) (B^60) L 1 H (width H (p 0)) (width H (p 3)) (width H (p 5)) 0

structure Data (H K B : ℝ) (J : CoefficientSpace 11) (p : Gp) (σ : ℝ) : Prop where
  path : PathInput H K B p σ J
  sign : σ*σ = 1
  upper : ∀ i, |p i| ≤ B
  significant : 1 ≤ B*|p 1|
  terminal : |p 5| ≤ 1/4

def Remainder (Y : Set (CoefficientSpace 11)) (H K B L : ℝ) :=
  {J ∈ Y | (∃ p σ, Data H K B J p σ) ∧
    ∀ p σ, Data H K B J p σ → width H (p 0)*width H (p 3) < B^20*H ∧
      L*H ≤ width H (p 3)*width H (p 5)}

structure Witness (Y : Set (CoefficientSpace 11)) (H K B L : ℝ) where
  J : CoefficientSpace 11
  p : Gp
  σ : ℝ
  mem : J ∈ Y
  data : Data H K B J p σ
  ordinary : Ordinary (branch B L H p)

variable {H K B L x y : ℝ} {Y : Set (CoefficientSpace 11)}

theorem width_one (H x : ℝ) : 1 ≤ width H x := by
  unfold width
  linarith only [le_max_left (1:ℝ) (H*|x|)]

theorem retarget (he : index (width H x) = index (width H y)) :
    Width H (width H y) x := by
  have hx := width_one H x
  have hy := width_one H y
  have h₁ := twice hx hy he
  have h₂ := twice hy hx he.symm
  unfold width at h₁ h₂
  exact ⟨hy,by unfold width;linarith only [h₁,le_max_right (1:ℝ) (H*|x|)],by unfold width;linarith only [h₂]⟩

namespace Witness

variable (z : Witness Y H K B L)
def labels : Bool × Bool := (decide (0 ≤ z.σ),decide (0 ≤ z.p 3))
def u := width H (z.p 0)
def v := width H (z.p 3)
def w := width H (z.p 5)
def singleton : Set (CoefficientSpace 11) := {z.J}
def label := tag (B^20) (B^60) L 1 H labels u v w (fun _ => 0) z
def part := group (ι:=Witness Y H K B L) singleton label (label z)

theorem width_bound (hB : 8 ≤ B) (hH : 1 ≤ H) (hL : B^60 ≤ L) (i : Fin 6) :
    1 ≤ width H (z.p i) ∧ width H (z.p i) ≤ L^10*H := by
  have b : 1 ≤ B := by linarith
  have l : 1 ≤ L := (one_le_pow₀ b).trans hL
  have h := (retarget (H:=H) (x:=z.p i) rfl).upper hB hH (z.data.upper i)
  refine ⟨width_one _ _,h.trans ?_⟩
  rw [← mul_assoc,mul_right_comm]
  have h4 : 4*B ≤ B^2 := by nlinarith
  exact mul_le_mul_of_nonneg_right ((h4.trans (pow_le_pow_right₀ b (by decide : 2 ≤ 60))).trans
    (hL.trans (le_self_pow₀ l (by decide)))) (by positivity)

theorem match_label (y : Witness Y H K B L) (he : label y = label z) :
    y.σ = z.σ ∧ GridSign (y.p 3) = GridSign (z.p 3) ∧
    Width H z.u (y.p 0) ∧ Width H z.v (y.p 3) ∧ Width H z.w (y.p 5) := by
  have h₁ : labels y = labels z := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have a : decide (0 ≤ y.σ) = decide (0 ≤ z.σ) := congrArg Prod.fst h₁
  have b : decide (0 ≤ y.p 3) = decide (0 ≤ z.p 3) := congrArg Prod.snd h₁
  have signed {x y : ℝ} (eq : decide (0 ≤ x) = decide (0 ≤ y)) : GridSign x = GridSign y := by
    simp only [decide_eq_decide] at eq
    simp only [GridSign,eq]
  refine ⟨(sign_eq y.data.sign).symm.trans ((signed a).trans (sign_eq z.data.sign)),
    signed b,retarget ?_,retarget ?_,retarget ?_⟩
  · exact congrArg (fun k => k.2.1) h₂
  · exact congrArg (fun k => k.2.2.1) h₂
  · exact congrArg (fun k => k.2.2.2.1) h₂

#print axioms width_one
#print axioms retarget
#print axioms width_bound
#print axioms match_label
end Witness
end Actual
end PaperII.LYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

namespace Actual

variable {H K B L P : ℝ} {Y : Set (CoefficientSpace 11)}

theorem spacing_constant {d d' : ℝ} (he : GridSign d = GridSign d')
    (B L H V σ : ℝ) (r : Regime) :
    spacing B L H V σ d r = spacing B L H V σ d' r := by
  cases r <;> simp only [spacing,he]

theorem arity (r : Regime) : additional r = (recipe r).m-1 := by cases r <;> rfl

theorem Witness.frames (z : Witness Y H K B L)
    {k : Model → ℕ} {a n : ℕ} (hsam : Sampling k a n)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hL : B^60 ≤ L) (hH : 1 ≤ H) (hb : B = P^a)
    (hk : ∀ m, B⁻¹ ≤ (P^(k m))⁻¹/2^24) :
    let r := branch B L H z.p
    Frames (additional r) P K n (L^80000) (gain H z.u z.v z.w 0 r) H z.u z.v z.w
      (L^10) (cutAxis r) z.part := by
  intro r
  have hth : B^20 ≤ B^60 := pow_le_pow_right₀ (by linarith) (by decide)
  have ha : Allowed (B^20) (B^60) L 1 H z.u z.v z.w 0 r :=
    select_allowed hH hth (hth.trans hL) 1 z.u z.v z.w 0
  rw [arity]
  refine ⟨fun i => spacing B L H z.v z.σ (z.p 3) r*((i.val:ℝ)+1),?_⟩
  rintro J ⟨y,he,hm⟩
  change J = y.J at hm
  subst J
  obtain ⟨hs,hd,hu,hv,hw⟩ := z.match_label y he
  have c : Control B L H z.u z.v z.w y.p :=
    ⟨hB,hL,hH,y.data.upper,y.data.significant,y.data.terminal,hu,hv,hw⟩
  have hy := on_path hsam hP c hb hk y.data.path z.ordinary ha
  rw [hs,spacing_constant hd] at hy
  exact hy

theorem decompose (hB : 8 ≤ B) (hL : B^60 ≤ L) (hH : 1 ≤ H)
    (hY : ∀ J ∈ Y, ∃ p σ, Data H K B J p σ) :
    Y ⊆ (⋃ z : Witness Y H K B L, z.singleton) ∪ Remainder Y H K B L := by
  intro J hj
  by_cases hx : ∃ p σ, Data H K B J p σ ∧ Ordinary (branch B L H p)
  · obtain ⟨p,σ,hp,ho⟩ := hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨J,p,σ,hj,hp,ho⟩,rfl⟩)
  refine Or.inr ⟨hj,hY J hj,?_⟩
  intro p σ hp
  have ht : B^20 ≤ B^60 := pow_le_pow_right₀ (by linarith) (by decide)
  have hh := select_allowed hH ht (ht.trans hL) 1 (width H (p 0)) (width H (p 3))
    (width H (p 5)) 0
  have hn : ¬ Ordinary (branch B L H p) := fun ho => hx ⟨p,σ,hp,ho⟩
  unfold branch at hn
  generalize select _ _ _ _ _ _ _ _ _ = r at hn hh
  cases r <;> simp only [Ordinary,not_true_eq_false,Allowed] at hn hh <;>
    first | contradiction | exact ⟨hh.2.1,hh.1⟩

#print axioms spacing_constant
#print axioms arity
#print axioms Witness.frames
#print axioms decompose
end Actual
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
open PaperII.LAChart.Central
open scoped Classical
namespace PaperII.LYChart

open PaperII.Quartic (budget)
open MeasureTheory
namespace Actual

theorem precision (k : Model → ℕ) (a₀ : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ ∀ P : ℝ, 2 ≤ P → 8 ≤ P^a ∧
      ∀ m, (P^a)⁻¹ ≤ (P^(k m))⁻¹/2^24 := by
  let t := Finset.univ.sup k
  let a := max a₀ (t+24)
  have ht : t+24 ≤ a := le_max_right _ _
  refine ⟨a,le_max_left _ _,?_⟩
  intro P hp
  have h : 1 ≤ P := by linarith
  refine ⟨(by norm_num : (8:ℝ) ≤ 2^3).trans ((pow_le_pow_left₀
    (by norm_num) hp _).trans (pow_le_pow_right₀ h (by omega))),?_⟩
  intro m
  have hm : k m ≤ t := Finset.le_sup (f:=k) (Finset.mem_univ m)
  rw [div_eq_mul_inv,← mul_inv]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ P^(k m)*P^24 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp _) (by positivity)
    _ ≤ P^a := by rw [← pow_add];exact pow_le_pow_right₀ h (by omega)

theorem direct_bound (hTable : PaperII.LRChart.CorrectTable) (f a₀ e : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ ∀ l ≥ a*60, ∃ s : ℕ,
      ∀ {P H d : ℝ} {Y : Set (CoefficientSpace 11)}, 2 ≤ P → 1 ≤ H →
      0 < d → d ≤ 1 → H ≤ P^e/d →
      (∀ J ∈ Y, ∃ p σ, Data H (P^f) (P^a) J p σ) →
      coefficientMeasure 11 Y ≤ ENNReal.ofReal ((budget P d)^s * H^(-(1139:ℝ))) +
        coefficientMeasure 11 (Remainder Y H (P^f) (P^a) (P^l)) := by
  obtain ⟨k,hk⟩ := sampling hTable
  obtain ⟨a,ha,ha'⟩ := precision k a₀
  obtain ⟨n,hsam⟩ := hk a
  refine ⟨a,ha,?_⟩
  intro l hl
  obtain ⟨s,hs⟩ := ordinary_budget f n (l*10) (l*80000) e
  refine ⟨s,?_⟩
  intro P H d Y hP hH hd hd' hcut hY
  have hp : 1 ≤ P := by linarith
  obtain ⟨hB,he⟩ := ha' P hP
  have hL : (P^a)^60 ≤ P^l := by rw [← pow_mul];exact pow_le_pow_right₀ hp hl
  have b : 1 ≤ P^a := by linarith
  have ht : (P^a)^20 ≤ (P^a)^60 := pow_le_pow_right₀ b (by decide)
  have hl' : P^l ≤ (P^l)^10 := le_self_pow₀ (one_le_pow₀ hp) (by decide)
  have h8 : 8 ≤ (P^l)^10 :=
    (((hB.trans (le_self_pow₀ b (by decide : 60 ≠ 0))).trans hL).trans hl')
  have hK : P^f ≤ P^(f:ℝ) := by rw [Real.rpow_natCast]
  have hc : ((P^l)^10)^40 ≤ (P^l)^80000 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ hp) (by decide)
  refine (measure_mono (decompose hB hL hH hY)).trans ((measure_union_le _ _).trans
    (add_le_add ?_ le_rfl))
  exact hs (ι:=Witness Y H (P^f) (P^a) (P^l)) Witness.labels Witness.u Witness.v Witness.w
    Witness.singleton hP (by positivity) hK h8 (pow_mul P l 10).symm.le hc
    (pow_mul P l 80000).symm.le hd hd' hcut hH (one_le_pow₀ b) ht (ht.trans hL)
    (hL.trans hl') hl' (fun i => i.width_bound hB hH hL 0)
    (fun i => i.width_bound hB hH hL 3) (fun i => i.width_bound hB hH hL 5)
    (fun i => i.frames hsam hP hB hL hH rfl he)

#print axioms precision
#print axioms direct_bound
end Actual
end PaperII.LYChart
end


noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.LVChart

open scoped Classical
namespace PaperII.LYChart

abbrev SwapRule := Set (CoefficientSpace 11) → ℝ → ℝ → ℝ → ℝ → Set (CoefficientSpace 11)

end PaperII.LYChart
end

/-! On an occupied level, the cutoff using the second physical side
implies the logarithmic cutoff using the first. This uses precisely
the assignment appearing in the coefficient image. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.LVChart

open scoped Classical
namespace PaperII.LYChart

variable {P δ d₁ d₂ : ℝ} {κ ρ : Type} {T : Parameters 11} {r a E e : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 11)} {sub : CoefficientSpace 11 → κ → Prop} {j : κ}

theorem level_cutoff (hP : 2 ≤ P) (hd : 0 < d₁) (hle : d₁ ≤ d₂)
    (hcut : ∀ Y l j, receiveBin A q (fun i => input (FollowLabel.diagonalState (ℓ (q i)) Y) (g i)) l j → GlobalChart.length l.2 ≤ P^E/d₂)
    (hy : (rqPart A q ℓ g S sub j e).Nonempty) : (2:ℝ)^e ≤ P^E/d₁ := by
  obtain ⟨_,Y,⟨_,_,l,h₁,h₂⟩,_⟩ := hy
  have hc := hcut Y l j h₁
  change level l.2 = some e at h₂
  rw [GlobalChart.length,h₂] at hc
  exact hc.trans (div_le_div_of_nonneg_left (by positivity) hd hle)

theorem pay_two {P Q H : ℝ} {s t z : ℕ} (hP : 2 ≤ P) (hQ : P ≤ Q) (hH : 1 ≤ H)
    (hs : s ≤ z) (ht : t ≤ z) :
    ENNReal.ofReal (P^s * H^(-(1139:ℝ))) + ENNReal.ofReal (Q^t * H^(-(1139:ℝ))) ≤
      ENNReal.ofReal (Q^(z+1) * H^(-(1139:ℝ))) := by
  have h1 : 1 ≤ Q := by linarith
  have hp := (pow_le_pow_left₀ (by linarith) hQ s).trans (pow_le_pow_right₀ h1 hs)
  have hq := pow_le_pow_right₀ h1 ht
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_succ]
  linarith only [hp,hq,mul_le_mul_of_nonneg_left (hP.trans hQ) (show 0 ≤ Q^z by positivity)]

#print axioms level_cutoff
#print axioms pay_two

end PaperII.LYChart
end
