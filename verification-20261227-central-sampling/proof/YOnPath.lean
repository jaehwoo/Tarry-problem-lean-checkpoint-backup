import YMixed
import YLinear
import YChain
import YSampling
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

def Ordinary : Regime → Prop
  | .mixed | .linear | .chain => True
  | _ => False

def recipe : Regime → Model
  | .mixed => .Me
  | .linear => .Le
  | .chain => .Ce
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
    {P K : ℝ} {J : CoefficientSpace 4} (hP : 2 ≤ P)
    (c : Control B L H U V W p) (hb : B = P^a)
    (hk : ∀ m, B⁻¹ ≤ (P^(k m))⁻¹/2^24)
    (hpath : PathInput H K B p σ J)
    {r : Regime} (ho : Ordinary r) (hr : Allowed (B^20) (B^60) L 1 H U V W 0 r) :
    ∃ h : Tuple ((recipe r).m-1), Window K J h ∧
      Alternative 4 P (gain H U V W 0 r/L^2000) n h ∧ ‖h 0‖ ≤ L^10 ∧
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
end PaperII.YChart

