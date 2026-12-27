import RQYAnchored
import RQYMixed
import DTagScale
import RQYGrouped

/-! II1228–1273. Choose the perturbation margins before the chart
scale, and use the same level-selected tuple for both the original
coordinate windows and the comparison with the sampling determinant. -/
noncomputable section
open PaperII.RChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

theorem sampling (hTable : PaperII.RChart.CorrectTable) : ∃ k : Model → ℕ, ∀ a : ℕ, ∃ n : ℕ, Sampling k a n := by
  obtain ⟨k,hk⟩ := PaperII.RAChart.stable_windows hTable
  refine ⟨k,?_⟩
  intro a
  obtain ⟨n,hn⟩ := PaperII.VChart.moved_gram a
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
  · obtain ⟨x',y',z',hfac⟩ := PaperII.RChart.signed_threshold m
      hh hU hV hW hB hx hy hz hΔ
    have hxyz : ∀ j, (![x,y,z] : Fin 3 → ℝ) j ≠ 0 := by
      intro j
      fin_cases j <;> simp [x',y',z']
    have hnorm := hg.diagonal (inverseAxes x y z) (fun j => inv_ne_zero (hxyz j))
    have hwindow := shifted_window m hε h1 hE hnorm (hrr r hrel) hT
    have hdet := PaperII.RAChart.signed_minor m x' y' z' _ l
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
    {P K : ℝ} {J : CoefficientSpace 5} (hP : 2 ≤ P)
    (c : Control B L H U V W p) (hb : B = P^a)
    (hk : ∀ m, B⁻¹ ≤ (P^(k m))⁻¹/2^24)
    (hpath : PathInput H K B p σ J)
    {r : Regime} (ho : Ordinary r) (hr : Allowed (B^20) (B^60) L 1 H U V W 0 r) :
    ∃ h : Tuple ((recipe r).m-1), PaperI.OriginalNets.Window K J h ∧
      Alternative 5 P (gain H U V W 0 r/L^4000) n h ∧ ‖h 0‖ ≤ L^10 ∧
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
end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)

namespace Actual

def width (H x : ℝ) := 2*max 1 (H*|x|)

def branch (B L H : ℝ) (p : Gp) :=
  select (B^20) (B^60) L 1 H (width H (p 0)) (width H (p 3)) (width H (p 5)) 0

structure Data (H K B : ℝ) (J : CoefficientSpace 5) (p : Gp) (σ : ℝ) : Prop where
  path : PathInput H K B p σ J
  sign : σ*σ = 1
  upper : ∀ i, |p i| ≤ B
  significant : 1 ≤ B*|p 1|
  terminal : |p 5| ≤ 1/4

def Remainder (Y : Set (CoefficientSpace 5)) (H K B L : ℝ) :=
  {J ∈ Y | (∃ p σ, Data H K B J p σ) ∧
    ∀ p σ, Data H K B J p σ → width H (p 0)*width H (p 3) < B^20*H ∧
      L*H ≤ width H (p 3)*width H (p 5)}

structure Witness (Y : Set (CoefficientSpace 5)) (H K B L : ℝ) where
  J : CoefficientSpace 5
  p : Gp
  σ : ℝ
  mem : J ∈ Y
  data : Data H K B J p σ
  ordinary : Ordinary (branch B L H p)

variable {H K B L x y : ℝ} {Y : Set (CoefficientSpace 5)}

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
def singleton : Set (CoefficientSpace 5) := {z.J}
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
end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

namespace Actual

variable {H K B L P : ℝ} {Y : Set (CoefficientSpace 5)}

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
    Frames (additional r) P K n (L^4000) (gain H z.u z.v z.w 0 r) H z.u z.v z.w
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

theorem direct_bound (hTable : PaperII.RChart.CorrectTable) (f a₀ e : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ ∀ l ≥ a*60, ∃ s : ℕ,
      ∀ {P H d : ℝ} {Y : Set (CoefficientSpace 5)}, 2 ≤ P → 1 ≤ H →
      0 < d → d ≤ 1 → H ≤ P^e/d →
      (∀ J ∈ Y, ∃ p σ, Data H (P^f) (P^a) J p σ) →
      coefficientMeasure 5 Y ≤ ENNReal.ofReal ((budget P d)^s * H^(-(73:ℝ))) +
        coefficientMeasure 5 (Remainder Y H (P^f) (P^a) (P^l)) := by
  obtain ⟨k,hk⟩ := sampling hTable
  obtain ⟨a,ha,ha'⟩ := precision k a₀
  obtain ⟨n,hsam⟩ := hk a
  refine ⟨a,ha,?_⟩
  intro l hl
  obtain ⟨s,hs⟩ := ordinary_budget f n (l*10) (l*4000) e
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
  have hc : ((P^l)^10)^40 ≤ (P^l)^4000 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ hp) (by decide)
  refine (measure_mono (decompose hB hL hH hY)).trans ((measure_union_le _ _).trans
    (add_le_add ?_ le_rfl))
  exact hs (ι:=Witness Y H (P^f) (P^a) (P^l)) Witness.labels Witness.u Witness.v Witness.w
    Witness.singleton hP (by positivity) hK h8 (pow_mul P l 10).symm.le hc
    (pow_mul P l 4000).symm.le hd hd' hcut hH (one_le_pow₀ b) ht (ht.trans hL)
    (hL.trans hl') hl' (fun i => i.width_bound hB hH hL 0)
    (fun i => i.width_bound hB hH hL 3) (fun i => i.width_bound hB hH hL 5)
    (fun i => i.frames hsam hP hB hL hH rfl he)

#print axioms precision
#print axioms direct_bound
end Actual
end PaperII.RYChart
end
