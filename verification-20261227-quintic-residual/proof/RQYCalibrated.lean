import RQYSpec
import RQYFrames
import RQASharpRealized

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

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
    G/L^4000*2^90*(L^10)^370 ≤ G := by
  have b : 1 ≤ L := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc G]
  have h : (2:ℝ)^90*(L^10)^370 ≤ L^4000 := calc
    _ ≤ L^90*(L^10)^370 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by linarith) 90) (by positivity)
    _ = L^3790 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  exact mul_le_mul_of_nonneg_left h hg.le

#print axioms axis_widen
#print axioms axis_mul
#print axioms axis_inv
#print axioms axis_rate
#print axioms axis_two
#print axioms pay
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

def Calibrated (B L H ε : ℝ) (p : Gp) (σ d₀ : ℝ) (m : Model)
    (q : ℝ) (i : Fin 6) (G : ℝ) : Prop :=
  ∃ s x y z h u v w : ℝ, 0 < s ∧ s*4 ≤ H/2 ∧ 8*s*B^2 ≤ B⁻¹*H ∧
    0 < h ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    AxisBounds (L^10) (m.first h u w) x ∧ AxisBounds (L^10) (m.middle h u w) y ∧
    AxisBounds (L^10) (m.third h v w) z ∧ G/L^4000*2^90*(L^10)^370 ≤ m.gain h u v w ∧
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
end PaperII.RYChart
end
