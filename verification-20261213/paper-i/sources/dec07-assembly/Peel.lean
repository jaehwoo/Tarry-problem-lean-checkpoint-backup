import ShellDensity
import TerminalRemainder
import PhysicalShellCount

/-! Geometric shells, the true absolute clock, and complementary coordinates. -/
open Set MeasureTheory RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly
open ShellBinary RegularIntrinsicPrimitive

def cap (M : ℝ) := (⌈(1+M)*M⌉₊).log2 + 1

structure Arc (X : Type) [MeasurableSpace X] (M : ℝ) where
  a : X → ℝ
  b : X → ℝ
  v : X × ℝ → ℝ
  hM : 0 ≤ M
  ha : Measurable a
  hb : Measurable b
  hv : Measurable v
  ordered : ∀ x, a x ≤ b x
  width : ∀ x, b x - a x ≤ 2*M
  cont : ∀ x, ContinuousOn (fun s => v (x,s)) (Ioo (a x) (b x))
  nz : ∀ x s, s ∈ Ioo (a x) (b x) → v (x,s) ≠ 0
  bound : ∀ x s, s ∈ Ioo (a x) (b x) → |v (x,s)| ≤ 1+M

def side (d : Bool) : HalfArcEnd := if d then .right else .left

variable {X : Type} [MeasurableSpace X] {M : ℝ}

namespace Arc
variable (A : Arc X M) (d : Bool) (j : ℕ)

def stop : X → ℕ :=
  (first_endpoint_half_arc_stop (side d) M A.hM A.a A.b A.v A.ha A.hb A.hv
    A.ordered A.width A.bound).choose

theorem stop_spec :
    Measurable (A.stop d) ∧ ∀ x, A.stop d x ≤ cap M ∧
      halfArcTail (side d) A.a A.b A.v (A.stop d x) x ≤ 1 ∧
      ∀ n < A.stop d x, 1 < halfArcTail (side d) A.a A.b A.v n x := by
  have h := (first_endpoint_half_arc_stop (side d) M A.hM A.a A.b A.v A.ha A.hb A.hv
    A.ordered A.width A.bound).choose_spec
  exact ⟨h.1,h.2.2⟩

def lo (x : X) := if d then A.b x - halfArcWidth (A.a x) (A.b x) j
  else A.a x + halfArcWidth (A.a x) (A.b x) (j+1)
def hi (x : X) := if d then A.b x - halfArcWidth (A.a x) (A.b x) (j+1)
  else A.a x + halfArcWidth (A.a x) (A.b x) j

def dist (x : X) (s : ℝ) := endpointDistance (side d) (A.a x) (A.b x) s

def geo (x : X) (s : ℝ) :=
  halfArcWidth (A.a x) (A.b x) (j+1) < A.dist d x s ∧
    A.dist d x s ≤ halfArcWidth (A.a x) (A.b x) j

def inHalf (x : X) (s : ℝ) := s ∈ Ioo (A.a x) (A.b x) ∧
  if d then (A.a x + A.b x)/2 < s else s ≤ (A.a x + A.b x)/2

theorem half_dist {x : X} {s : ℝ} (h : A.inHalf d x s) :
    0 ≤ A.dist d x s ∧ A.dist d x s ≤ halfArcWidth (A.a x) (A.b x) 0 := by
  rcases h with ⟨⟨ha,hb⟩,hm⟩
  cases d <;> simp only [dist,side,endpointDistance,halfArcWidth,Bool.false_eq_true,
    if_true,if_false,pow_zero,div_one] at hm ⊢ <;> constructor <;> linarith

theorem endpoints :
    Measurable (A.lo d j) ∧ Measurable (A.hi d j) ∧
    ∀ x, A.a x ≤ A.lo d j x ∧ A.lo d j x ≤ A.hi d j x ∧ A.hi d j x ≤ A.b x ∧
      A.hi d j x - A.lo d j x ≤ M := by
  have hw (m : ℕ) : Measurable fun x => halfArcWidth (A.a x) (A.b x) m :=
    ((A.hb.sub A.ha).div_const 2).div_const _
  refine ⟨?_,?_,?_⟩
  · cases d
    · exact (A.ha.add (hw (j+1)))
    · exact (A.hb.sub (hw j))
  · cases d
    · exact (A.ha.add (hw j))
    · exact (A.hb.sub (hw (j+1)))
  intro x
  have hm := halfArcWidth_antitone (A.ordered x)
  have h1 := hm (Nat.le_succ j)
  have h2 := hm (Nat.zero_le j)
  simp only [halfArcWidth,pow_zero,div_one] at h2
  have h3 : 0 ≤ halfArcWidth (A.a x) (A.b x) (j+1) :=
    div_nonneg (div_nonneg (sub_nonneg.mpr (A.ordered x)) (by norm_num)) (by positivity)
  have h4 : halfArcWidth (A.a x) (A.b x) j ≤ (A.b x - A.a x)/2 := h2
  cases d <;> simp only [lo,hi,side,halfArcLo,halfArcHi,Bool.false_eq_true,if_true,if_false,
    add_zero,sub_zero] <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith [A.width x]

theorem interior {x : X} (hx : A.a x < A.b x) :
    Icc (A.lo d j x) (A.hi d j x) ⊆ Ioo (A.a x) (A.b x) := by
  have hp : 0 < halfArcWidth (A.a x) (A.b x) (j+1) :=
    div_pos (div_pos (sub_pos.mpr hx) (by norm_num)) (by positivity)
  have hw := halfArcWidth_antitone hx.le (Nat.zero_le j)
  rw [show halfArcWidth (A.a x) (A.b x) 0 = (A.b x - A.a x)/2 by simp [halfArcWidth]] at hw
  rintro s ⟨hl,hr⟩
  cases d <;> simp [lo,hi,side,halfArcLo,halfArcHi] at hl hr <;> constructor <;> linarith

theorem geo_iff (x : X) (s : ℝ) :
    A.geo d j x s ↔ if d then s ∈ Ico (A.lo d j x) (A.hi d j x)
      else s ∈ Ioc (A.lo d j x) (A.hi d j x) := by
  cases d <;> simp only [geo,dist,lo,hi,side,endpointDistance,halfArcLo,halfArcHi,
    Bool.false_eq_true,if_true,if_false,add_zero,sub_zero,mem_Ico,mem_Ioc] <;>
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

def mass (x : X) (l u : ℝ) := ∫ s in Ioo l u, |A.v (x,s)|
def len (x : X) := A.mass x (A.lo d j x) (A.hi d j x)
def forward (x : X) (s : ℝ) := A.mass x (A.lo d j x) s
def coord (x : X) (s : ℝ) :=
  if d then A.mass x s (A.hi d j x) else A.forward d j x s

theorem len_meas : Measurable (A.len d j) :=
  measurable_clockTail (fun _ => (A.endpoints d j).1) (fun _ => (A.endpoints d j).2.1) A.hv 0

theorem len_bound (x : X) : 0 ≤ A.len d j x ∧ A.len d j x ≤ (1+M)*M := by
  obtain ⟨hl,hle,hr,hw⟩ := (A.endpoints d j).2.2 x
  have hb := fun s (h : s ∈ Ioo (A.lo d j x) (A.hi d j x)) =>
    A.bound x s (Ioo_subset_Ioo hl hr h)
  refine ⟨integral_nonneg fun _ => abs_nonneg _, ?_⟩
  rw [mul_comm]
  exact (clockTail_le_width (1+M) (fun _ => A.lo d j) (fun _ => A.hi d j)
    A.v 0 x hle (clockTail_integrableOn A.hv _ _ _ x hb) hb).trans
    (mul_le_mul_of_nonneg_right hw (by linarith [A.hM]))

theorem schedule (x : X) :
    (plan ⌊A.len d j x⌋₊).length ≤ cap M ∧
    ∀ e ∈ plan ⌊A.len d j x⌋₊, e < cap M := by
  apply (spec _).2.2
  have h : ⌊A.len d j x⌋₊ ≤ ⌈(1+M)*M⌉₊ := by
    exact_mod_cast (Nat.floor_le (A.len_bound d j x).1).trans
      ((A.len_bound d j x).2.trans (Nat.le_ceil _))
  exact h.trans_lt (Nat.lt_log2_self (n := ⌈(1+M)*M⌉₊))

theorem forward_strict (x : X) :
    StrictMonoOn (A.forward d j x) (Icc (A.lo d j x) (A.hi d j x)) := by
  obtain ⟨hl,_,hr,_⟩ := (A.endpoints d j).2.2 x
  have sub := Ioo_subset_Ioo hl hr
  exact (absolute_clock (fun r => A.v (x,r)) ((A.cont x).mono sub)
    (fun s h => A.nz x s (sub h)) (fun s h => A.bound x s (sub h))).2

theorem add_mass {x : X} {l s u : ℝ} (hal : A.a x ≤ l) (hls : l ≤ s)
    (hsu : s ≤ u) (hub : u ≤ A.b x) :
    A.mass x l s + A.mass x s u = A.mass x l u := by
  obtain ⟨_,_,_,hm,he⟩ := signed_primitive (fun r => A.v (x,r)) (A.cont x) (A.nz x) (A.bound x)
  unfold mass
  rw [← he _ _ hal hls (hsu.trans hub), ← he _ _ (hal.trans hls) hsu hub,
      ← he _ _ hal (hls.trans hsu) hub]
  have h1 : l ∈ Icc (A.a x) (A.b x) := ⟨hal,hls.trans (hsu.trans hub)⟩
  have h2 : s ∈ Icc (A.a x) (A.b x) := ⟨hal.trans hls,hsu.trans hub⟩
  have h3 : u ∈ Icc (A.a x) (A.b x) := ⟨hal.trans (hls.trans hsu),hub⟩
  rcases hm with ⟨_,h⟩ | ⟨_,h⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn h1 h2 hls)),
        abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn h2 h3 hsu)),
        abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn h1 h3 (hls.trans hsu)))]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.antitoneOn h1 h2 hls)),
        abs_of_nonpos (sub_nonpos.mpr (h.antitoneOn h2 h3 hsu)),
        abs_of_nonpos (sub_nonpos.mpr (h.antitoneOn h1 h3 (hls.trans hsu)))]
    ring

theorem coord_eq {x : X} {s : ℝ} (hs : s ∈ Icc (A.lo d j x) (A.hi d j x)) :
    A.coord d j x s = if d then A.len d j x - A.forward d j x s else A.forward d j x s := by
  obtain ⟨hl,_,hr,_⟩ := (A.endpoints d j).2.2 x
  unfold coord
  split
  · exact eq_sub_of_add_eq' (A.add_mass hl hs.1 hs.2 hr)
  · rfl

theorem coord_range {x : X} {s : ℝ} (hs : A.geo d j x s) :
    A.coord d j x s ∈ Ioc 0 (A.len d j x) := by
  rw [A.geo_iff] at hs
  have hm := A.forward_strict d j x
  have hl := (A.endpoints d j).2.2 x |>.2.1
  have hz : A.forward d j x (A.lo d j x) = 0 := by simp [forward,mass]
  have hh : A.forward d j x (A.hi d j x) = A.len d j x := rfl
  have ml := left_mem_Icc.mpr hl
  have mr := right_mem_Icc.mpr hl
  split at hs
  next hd =>
    have m : s ∈ Icc (A.lo d j x) (A.hi d j x) := ⟨hs.1,hs.2.le⟩
    rw [A.coord_eq d j m, if_pos hd, ← hh]
    exact ⟨sub_pos.mpr (hm m mr hs.2),sub_le_self _ (hz ▸ hm.monotoneOn ml m hs.1)⟩
  next hd =>
    have m : s ∈ Icc (A.lo d j x) (A.hi d j x) := ⟨hs.1.le,hs.2⟩
    rw [A.coord_eq d j m, if_neg hd, ← hh, ← hz]
    exact ⟨hm ml m hs.1,hm.monotoneOn m mr hs.2⟩

#print axioms stop_spec
#print axioms schedule
#print axioms add_mass
#print axioms coord_range
end Arc
end PaperI.ShellAssembly
