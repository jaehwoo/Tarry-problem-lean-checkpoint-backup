import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Paper II, Theorem 7.29(ii). Coordinates in this file are those of the original
fixed frame. The relocated point is an ordinary point of E, with bounded
coordinates and slope. No membership of the original origin in E is required.

The geometric input is a collection of contained arcs with cost bounds.
An arc is continuous on [0,1], differentiable on (0,1), with integrable
coframe speed. Finite concatenations permit corners and changes of chart
parameter along a seed. No differentiability at a join is used.
-/
noncomputable section
open Set MeasureTheory
namespace Tarry.PaperII

abbrev Point := ℝ × ℝ

/-- The values of the two rates in the coframe of Paper I. -/
def u (d : Point → ℝ) (p : Point) := fderiv ℝ d p (1, 0)
def v (d : Point → ℝ) (p : Point) := fderiv ℝ d p (d p, 1)

structure Regular (E : Set Point) (d : Point → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  diff : ∀ p ∈ E, DifferentiableAt ℝ d p
  yu : ∀ p ∈ E, |u d p| ≤ C
  zv : ∀ p ∈ E, |v d p| ≤ C

def speed (s a b : ℝ) : ℝ := |a - s * b| + |b|

variable {E : Set Point} {d : Point → ℝ} {C : ℝ}

theorem coframe_identity (d : Point → ℝ) (p : Point) (a b : ℝ) :
    fderiv ℝ d p (a, b) = u d p * (a - d p * b) + v d p * b := by
  have split : ((a,b) : Point) =
      (a - d p * b) • ((1,0) : Point) + b • ((d p,1) : Point) := by
    ext <;> simp [smul_eq_mul]
    ring
  conv => lhs; rw [split, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, u, v]
  ring

theorem Regular.slope_rate (h : Regular E d C) {p : Point} (hp : p ∈ E) (a b : ℝ) :
    |fderiv ℝ d p (a,b)| ≤ C * speed (d p) a b := by
  rw [coframe_identity]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, speed, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (h.yu _ hp) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (h.zv _ hp) (abs_nonneg _))

/-- Integrate an absolute derivative bound up to any intermediate time.
Only the majorant has to be integrable. -/
theorem prefix_bound {f g w : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hw : IntervalIntegrable w volume 0 1) (hn : ∀ t, 0 ≤ w t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |g t| ≤ w t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |f s - f 0| ≤ ∫ t in (0 : ℝ)..1, w t := by
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
  have sub' := Ioo_subset_Ioo (le_refl (0 : ℝ)) hs.2
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hw).mono_set sub
  apply le_trans _ (intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hs.1 hs.2
    (Filter.Eventually.of_forall hn) hw)
  apply abs_le.mpr
  constructor
  · have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := fun t => -g t)
      hs.1 (hc.neg.mono sub)
      (fun t ht => (hd t (sub' ht)).neg.hasDerivWithinAt) hi
      (fun t ht => (neg_le_abs _).trans (hb t (sub' ht)))
    change - f s - - f 0 ≤ _ at h
    linarith
  · exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := g) hs.1
      (hc.mono sub) (fun t ht => (hd t (sub' ht)).hasDerivWithinAt) hi
      (fun t ht => (le_abs_self _).trans (hb t (sub' ht)))

structure Arc (E : Set Point) (d : Point → ℝ) where
  y : ℝ → ℝ
  z : ℝ → ℝ
  dy : ℝ → ℝ
  dz : ℝ → ℝ
  cy : ContinuousOn y (Icc 0 1)
  cz : ContinuousOn z (Icc 0 1)
  hy : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (dy t) t
  hz : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt z (dz t) t
  inside : ∀ t ∈ Icc (0 : ℝ) 1, (y t, z t) ∈ E
  it : IntervalIntegrable (fun t => speed (d (y t,z t)) (dy t) (dz t)) volume 0 1
  iz : IntervalIntegrable (fun t => |dz t|) volume 0 1

namespace Arc
variable (a : Arc E d)

def point (t : ℝ) : Point := (a.y t, a.z t)
def rate (t : ℝ) := speed (d (a.point t)) (a.dy t) (a.dz t)
def len := ∫ t in (0 : ℝ)..1, a.rate t
def vert := ∫ t in (0 : ℝ)..1, |a.dz t|

theorem rate_nonneg (t : ℝ) : 0 ≤ a.rate t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem len_nonneg : 0 ≤ a.len :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one a.rate_nonneg

theorem vert_nonneg : 0 ≤ a.vert :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => abs_nonneg _)

theorem joined : JoinedIn E (a.point 0) (a.point 1) :=
  JoinedIn.ofLine (f := a.point) (a.cy.prodMk a.cz) rfl rfl
    (by rintro _ ⟨t, ht, rfl⟩; exact a.inside t ht)

theorem slope (h : Regular E d C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |d (a.point s) - d (a.point 0)| ≤ C * a.len := by
  let g := fun t => fderiv ℝ d (a.point t) (a.dy t, a.dz t)
  have hc : ContinuousOn (d ∘ a.point) (Icc 0 1) :=
    (show ContinuousOn d E from fun p hp =>
      (h.diff p hp).continuousAt.continuousWithinAt).comp (a.cy.prodMk a.cz)
        (fun t ht => a.inside t ht)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (d ∘ a.point) (g t) t := by
    intro t ht
    have hp : HasDerivAt a.point (a.dy t,a.dz t) t := (a.hy t ht).prodMk (a.hz t ht)
    exact (h.diff _ (a.inside t (mem_Icc_of_Ioo ht))).hasFDerivAt.comp_hasDerivAt t hp
  have hi : IntervalIntegrable a.rate volume 0 1 := a.it
  have hb := prefix_bound hc hd (hi.const_mul C)
    (fun t => mul_nonneg h.nonneg (a.rate_nonneg t))
    (fun t ht => h.slope_rate (a.inside t (mem_Icc_of_Ioo ht)) (a.dy t) (a.dz t)) hs
  rw [intervalIntegral.integral_const_mul] at hb
  exact hb

theorem height : |a.z 1 - a.z 0| ≤ a.vert :=
  prefix_bound a.cz a.hz a.iz (fun _ => abs_nonneg _) (fun _ _ => le_rfl)
    (right_mem_Icc.mpr zero_le_one)

theorem horizontal (h : Regular E d C) :
    |a.y 1 - a.y 0| ≤ a.len + (|d (a.point 0)| + C * a.len) * a.vert := by
  let B := |d (a.point 0)| + C * a.len
  have hn : 0 ≤ B := add_nonneg (abs_nonneg _) (mul_nonneg h.nonneg a.len_nonneg)
  have hi : IntervalIntegrable a.rate volume 0 1 := a.it
  have hb : ∀ t ∈ Ioo (0 : ℝ) 1, |a.dy t| ≤ a.rate t + B * |a.dz t| := by
    intro t ht
    have hd : |d (a.point t)| ≤ B :=
      sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans
        (a.slope h (mem_Icc_of_Ioo ht)))
    have hm := mul_le_mul_of_nonneg_right hd (abs_nonneg (a.dz t))
    have ha := abs_add_le (a.dy t - d (a.point t) * a.dz t) (d (a.point t) * a.dz t)
    rw [sub_add_cancel, abs_mul] at ha
    unfold rate speed
    linarith [abs_nonneg (a.dz t)]
  have hq := prefix_bound a.cy a.hy (hi.add (a.iz.const_mul B))
    (fun t => add_nonneg (a.rate_nonneg t) (mul_nonneg hn (abs_nonneg _))) hb
    (right_mem_Icc.mpr zero_le_one)
  rw [intervalIntegral.integral_add hi (a.iz.const_mul B),
    intervalIntegral.integral_const_mul] at hq
  exact hq
end Arc

/-- A finite piecewise smooth path with exact coframe length and
total vertical variation. All pieces are contained in the same E. -/
inductive Route (E : Set Point) (d : Point → ℝ) : Point → Point → ℝ → ℝ → Prop
  | arc (a : Arc E d) : Route E d (a.point 0) (a.point 1) a.len a.vert
  | join {p q r : Point} {T U Z W : ℝ} :
      Route E d p q T Z → Route E d q r U W → Route E d p r (T+U) (Z+W)

variable {p q r : Point} {T Z U W : ℝ}

theorem Route.joined (h : Route E d p q T Z) : JoinedIn E p q := by
  induction h with
  | arc a => exact a.joined
  | join _ _ ia ib => exact ia.trans ib

theorem Route.costs (h : Route E d p q T Z) : 0 ≤ T ∧ 0 ≤ Z ∧ Z ≤ T := by
  induction h with
  | arc a =>
    refine ⟨a.len_nonneg, a.vert_nonneg, ?_⟩
    apply intervalIntegral.integral_mono_on zero_le_one a.iz a.it
    exact fun t _ => le_add_of_nonneg_left (abs_nonneg _)
  | join _ _ ia ib =>
    exact ⟨add_nonneg ia.1 ib.1, add_nonneg ia.2.1 ib.2.1, add_le_add ia.2.2 ib.2.2⟩

/-- No extra factor per join. This also allows a nonzero initial slope. -/
theorem Route.displacement (h : Route E d p q T Z) (reg : Regular E d C) :
    |d q - d p| ≤ C*T ∧ |q.2 - p.2| ≤ Z ∧ |q.1 - p.1| ≤ T + (|d p| + C*T)*Z := by
  induction h with
  | arc a =>
    exact ⟨a.slope reg (right_mem_Icc.mpr zero_le_one), a.height, a.horizontal reg⟩
  | @join a b c t u z w left right ih ik =>
    have ha := left.costs
    have hb := right.costs
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_add]
      exact (abs_sub_le _ (d b) _).trans ((add_le_add ik.1 ih.1).trans_eq (add_comm _ _))
    · exact (abs_sub_le _ b.2 _).trans ((add_le_add ik.2.1 ih.2.1).trans_eq (add_comm _ _))
    · have hs : |d b| ≤ |d a| + C*t :=
        sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans ih.1)
      have ht : |d b| + C*u ≤ |d a| + C*(t+u) := by linarith
      have hu : |d a| + C*t ≤ |d a| + C*(t+u) := by
        linarith [mul_nonneg reg.nonneg hb.1]
      have h₁ := mul_le_mul_of_nonneg_right ht hb.2.1
      have h₂ := mul_le_mul_of_nonneg_right hu ha.2.1
      apply (abs_sub_le _ b.1 _).trans
      linarith [ik.2.2, ih.2.2]

/-- The length and vertical allowance can be larger than the actual costs. -/
def Via (E : Set Point) (d : Point → ℝ) (p q : Point) (T Z : ℝ) : Prop :=
  ∃ t z, Route E d p q t z ∧ t ≤ T ∧ z ≤ Z

theorem Via.join (a : Via E d p q T Z) (b : Via E d q r U W) :
    Via E d p r (T+U) (Z+W) := by
  obtain ⟨t,z,ha,ht,hz⟩ := a
  obtain ⟨u,w,hb,hu,hw⟩ := b
  exact ⟨_, _, ha.join hb, add_le_add ht hu, add_le_add hz hw⟩

theorem Via.weaken (a : Via E d p q T Z) (ht : T ≤ U) (hz : Z ≤ W) :
    Via E d p q U W := by
  obtain ⟨t,z,h,at',az⟩ := a
  exact ⟨t,z,h,at'.trans ht,az.trans hz⟩

theorem Via.joined (a : Via E d p q T Z) : JoinedIn E p q := by
  obtain ⟨_,_,h,-,-⟩ := a
  exact h.joined

/-- The part of the bounded right comparison seen in the tangential plane. -/
def Relocated (d : Point → ℝ) (p : Point) (C : ℝ) :=
  |p.1| ≤ C ∧ |p.2| ≤ C ∧ |d p| ≤ C

def slopeFactor (C : ℝ) := C + C*C
def planeFactor (C : ℝ) := 2*(2*C + slopeFactor C * C) + slopeFactor C * (2*C)

def Ranges (d : Point → ℝ) (q : Point) (C X Y : ℝ) : Prop :=
  |d q| ≤ slopeFactor C * X ∧ |q.2| ≤ (2*C)*Y ∧
  |q.1| + |q.1 - d q * q.2| ≤ planeFactor C * (X*Y)

/-- X controls length, Y controls vertical variation. They can differ. -/
theorem Via.ranges {X Y : ℝ} (path : Via E d p q (C*X) (C*Y))
    (reg : Regular E d C) (rel : Relocated d p C) (hx : 1 ≤ X) (hy : 1 ≤ Y) :
    Ranges d q C X Y := by
  obtain ⟨t,z,h,ht,hz⟩ := path
  obtain ⟨h₁,h₂,h₃⟩ := h.displacement reg
  have hc := reg.nonneg
  have xx : 0 ≤ X := le_trans zero_le_one hx
  have yy : 0 ≤ Y := le_trans zero_le_one hy
  have cx : C ≤ C*X := le_mul_of_one_le_right hc hx
  have cy : C ≤ C*Y := le_mul_of_one_le_right hc hy
  have s : |d p| + C*t ≤ slopeFactor C * X := by
    unfold slopeFactor
    linarith [rel.2.2, mul_le_mul_of_nonneg_left ht hc]
  have ss : |d q| ≤ slopeFactor C * X := by
    linarith [abs_sub_abs_le_abs_sub (d q) (d p)]
  have zz : |q.2| ≤ (2*C)*Y := by
    linarith [abs_sub_abs_le_abs_sub q.2 p.2, rel.2.1]
  have base : 0 ≤ slopeFactor C * X := (abs_nonneg _).trans ss
  have y : |q.1| ≤ (2*C + slopeFactor C*C) * (X*Y) := by
    have hmul := mul_le_mul s hz h.costs.2.1 base
    have grow := le_mul_of_one_le_right (mul_nonneg hc xx) hy
    linarith [abs_sub_abs_le_abs_sub q.1 p.1, rel.1]
  have prod := mul_le_mul ss zz (abs_nonneg _) base
  have e := abs_sub q.1 (d q * q.2)
  rw [abs_mul] at e
  refine ⟨ss,zz,?_⟩
  unfold planeFactor
  linarith

/-- A horizontal bridge with an explicit interpolation. -/
theorem horizontal_bridge (d : Point → ℝ) {a b z : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (a + t*(b-a), z) ∈ E) :
    Via E d (a,z) (b,z) |b-a| 0 := by
  let g : Arc E d :=
    { y := fun t => a + t*(b-a)
      z := fun _ => z
      dy := fun _ => b-a
      dz := fun _ => 0
      cy := (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      cz := continuousOn_const
      hy := fun t _ => by
        simpa using ((hasDerivAt_id' t).mul_const (b-a)).const_add a
      hz := fun t _ => hasDerivAt_const t z
      inside := h
      it := by simp [speed]
      iz := intervalIntegrable_const }
  have hp : g.point 0 = (a,z) := by simp [Arc.point,g]
  have hq : g.point 1 = (b,z) := by simp [Arc.point,g]
  have path := Route.arc g
  rw [hp,hq] at path
  refine ⟨_,_,path,?_,?_⟩
  · simp [Arc.len, Arc.rate, Arc.point, g, speed, intervalIntegral.integral_const]
  · simp [Arc.vert,g]

/-- A curve with prescribed bounds on the two coframe components. -/
theorem Arc.of_components (a : Arc E d) {A B : ℝ}
    (ht : ∀ t ∈ Ioo (0 : ℝ) 1, |a.dy t - d (a.point t) * a.dz t| ≤ A)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, |a.dz t| ≤ B) :
    Via E d (a.point 0) (a.point 1) (A+B) B := by
  refine ⟨_, _, Route.arc a, ?_, ?_⟩
  · have hi : IntervalIntegrable a.rate volume 0 1 := a.it
    have hw : IntervalIntegrable (fun _ => A+B) volume (0 : ℝ) 1 := intervalIntegrable_const
    apply le_trans (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi hw
      (fun t h => add_le_add (ht t h) (hz t h)))
    simp [intervalIntegral.integral_const]
  · have hw : IntervalIntegrable (fun _ => B) volume (0 : ℝ) 1 := intervalIntegrable_const
    apply le_trans (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one a.iz hw hz)
    simp [intervalIntegral.integral_const]

/-- Null characteristics, in either time direction, have no horizontal cost. -/
theorem Arc.characteristic (a : Arc E d) {B : ℝ}
    (ode : ∀ t ∈ Ioo (0 : ℝ) 1, a.dy t = d (a.point t) * a.dz t)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, |a.dz t| ≤ B) :
    Via E d (a.point 0) (a.point 1) B B := by
  simpa only [zero_add] using a.of_components (A := 0)
    (fun t ht => by rw [ode t ht, sub_self, abs_zero]) hz

/-- Inputs for a single retained piece. The entry may be a horizontal bridge
or the initial projection flow. The seed may include a horizontal segment
in a characteristic rectangle. The final leg may itself be a concatenation. -/
theorem certificate {seed cert : Set Point} {e s f L : ℝ}
    (reg : Regular E d C) (rel : Relocated d p C) (hl : 1 ≤ L)
    (entry : ∃ b ∈ seed, Via E d p b e e)
    (along : ∀ b ∈ seed, ∀ c ∈ seed, Via E d b c s s)
    (sweep : ∀ q ∈ cert, ∃ c ∈ seed, Via E d c q f f)
    (budget : e+s+f ≤ C*L) :
    ∀ q ∈ cert, Via E d p q (C*L) (C*L) ∧ JoinedIn E p q ∧ Ranges d q C L L := by
  obtain ⟨b,hb,first⟩ := entry
  intro q hq
  obtain ⟨c,hc,last⟩ := sweep q hq
  have path := ((first.join (along b hb c hc)).join last).weaken budget budget
  exact ⟨path, path.joined, path.ranges reg rel hl hl⟩

/-! The two applications to ordinary ribbons use a whole open z interval.
The entry point at the same z is chosen before any preparation. -/

structure Midline (E : Set Point) (d : Point → ℝ) (I : Set ℝ)
    (G G' : ℝ → ℝ) (A : ℝ) : Prop where
  interval : Convex ℝ I
  smooth : ∀ z ∈ I, HasDerivAt G (G' z) z
  cont : ContinuousOn G' I
  inside : ∀ z ∈ I, (G z,z) ∈ E
  residual : ∀ z ∈ I, |G' z - d (G z,z)| ≤ A

variable {G G' : ℝ → ℝ} {I : Set ℝ} {A a b z w : ℝ}

theorem Midline.travel (m : Midline E d I G G' A) (reg : Regular E d C)
    (hz : z ∈ I) (hw : w ∈ I) :
    Via E d (G z,z) (G w,w) (A*|w-z| + |w-z|) |w-z| := by
  let k : ℝ → ℝ := fun t => z + t*(w-z)
  have km : MapsTo k (Icc 0 1) I := fun _ ht => m.interval.add_smul_sub_mem hz hw ht
  have kc : ContinuousOn k (Icc 0 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have kd (t : ℝ) : HasDerivAt k (w-z) t := by
    simpa [k] using ((hasDerivAt_id' t).mul_const (w-z)).const_add z
  have gc : ContinuousOn G I := fun x hx => (m.smooth x hx).continuousAt.continuousWithinAt
  have hc := gc.comp kc km
  have dc : ContinuousOn d E := fun x hx => (reg.diff x hx).continuousAt.continuousWithinAt
  have sc := dc.comp (hc.prodMk kc) (fun t ht => m.inside _ (km ht))
  have gi : ContinuousOn (fun t => G' (k t)*(w-z)) (Icc 0 1) :=
    (m.cont.comp kc km).mul continuousOn_const
  have si : ContinuousOn (fun t => speed (d (G (k t), k t)) (G' (k t)*(w-z)) (w-z))
      (Icc 0 1) :=
    (gi.sub (sc.mul continuousOn_const)).abs.add continuousOn_const
  let g : Arc E d :=
    { y := G ∘ k
      z := k
      dy := fun t => G' (k t)*(w-z)
      dz := fun _ => w-z
      cy := hc
      cz := kc
      hy := fun t ht => (m.smooth _ (km (mem_Icc_of_Ioo ht))).comp t (kd t)
      hz := fun t _ => kd t
      inside := fun t ht => m.inside _ (km ht)
      it := si.intervalIntegrable_of_Icc zero_le_one
      iz := intervalIntegrable_const }
  have bp : g.point 0 = (G z,z) := by simp [Arc.point,g,k]
  have bq : g.point 1 = (G w,w) := by simp [Arc.point,g,k]
  rw [← bp, ← bq]
  apply g.of_components
  · intro t ht
    change |G' (k t)*(w-z) - d (G (k t),k t)*(w-z)| ≤ A*|w-z|
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (m.residual _ (km (mem_Icc_of_Ioo ht))) (abs_nonneg _)
  · exact fun _ _ => le_rfl

/-- A horizontal bridge is available from every point of a corridor with
interval sections. In particular it lands in any thinner concentric ribbon
whose projection still contains that point's z coordinate. -/
theorem ribbon_entry {W : ℝ} (m : Midline E d I G G' A)
    {S : Set ℝ} (sectionIn : Convex ℝ S) (hz : z ∈ I) (ha : a ∈ S) (hm : G z ∈ S)
    (contained : ∀ x ∈ S, (x,z) ∈ E)
    (pos : 0 < W) :
    ∃ x, (x,z) ∈ E ∧ |x-G z| < W ∧ Via E d (a,z) (x,z) |G z-a| 0 :=
  ⟨G z, m.inside _ hz, by simpa using pos,
    horizontal_bridge d (fun _ ht => contained _ (sectionIn.add_smul_sub_mem ha hm ht))⟩

/-- Travel from the relocated point to an arbitrary ribbon point.
Only the middle leg contributes vertical variation. -/
theorem Midline.ribbon (m : Midline E d I G G' A) (reg : Regular E d C)
    (hz : z ∈ I) (hw : w ∈ I)
    (first : ∀ t ∈ Icc (0 : ℝ) 1, (a+t*(G z-a),z) ∈ E)
    (last : ∀ t ∈ Icc (0 : ℝ) 1, (G w+t*(b-G w),w) ∈ E) :
    Via E d (a,z) (b,w)
      (|G z-a| + (A*|w-z| + |w-z|) + |b-G w|) |w-z| := by
  simpa only [zero_add,add_zero] using
    (((horizontal_bridge d first).join (m.travel reg hz hw)).join (horizontal_bridge d last))

/-- Common anisotropic bound for the two orientations. -/
theorem Midline.ranges {X H : ℝ} (m : Midline E d I G G' A) (reg : Regular E d C)
    (rel : Relocated d (a,z) C) (hz : z ∈ I) (hw : w ∈ I)
    (first : ∀ t ∈ Icc (0 : ℝ) 1, (a+t*(G z-a),z) ∈ E)
    (last : ∀ t ∈ Icc (0 : ℝ) 1, (G w+t*(b-G w),w) ∈ E)
    (hx : 1 ≤ X) (hh : 1 ≤ H)
    (cost : |G z-a| + (A*|w-z| + |w-z|) + |b-G w| ≤ C*X)
    (height : |w-z| ≤ C*H) :
    Ranges d (b,w) C X H :=
  ((m.ribbon reg hz hw first last).weaken cost height).ranges reg rel hx hh

theorem Regular.enlarge (h : Regular E d C) {D : ℝ} (le : C ≤ D) : Regular E d D :=
  ⟨h.nonneg.trans le, h.diff, fun x hx => (h.yu x hx).trans le,
    fun x hx => (h.zv x hx).trans le⟩

theorem Relocated.enlarge (h : Relocated d p C) {D : ℝ} (le : C ≤ D) : Relocated d p D :=
  ⟨h.1.trans le, h.2.1.trans le, h.2.2.trans le⟩

/-- Theorem 7.29(ii), for any already constructed finite path. -/
theorem Route.endpoint {L : ℝ} (reg : Regular E d C) (rel : Relocated d p C)
    (hl : 1 ≤ L) (h : Route E d p q T Z) (cost : T ≤ C * L) :
    |d q| ≤ slopeFactor C * L ∧ |q.2| ≤ (2*C)*L ∧
    |q.1| + |q.1 - d q * q.2| ≤ planeFactor C * L^2 := by
  have hv : Via E d p q (C*L) (C*L) := ⟨T,Z,h,cost,h.costs.2.2.trans cost⟩
  rw [sq]
  exact hv.ranges reg rel hl hl

/-- The two different powers in the wide and vertically long cases. -/
theorem Midline.scaled {X H : ℝ} (m : Midline E d I G G' A) (reg : Regular E d C)
    (rel : Relocated d (a,z) C) (hz : z ∈ I) (hw : w ∈ I)
    (first : ∀ t ∈ Icc (0 : ℝ) 1, (a+t*(G z-a),z) ∈ E)
    (last : ∀ t ∈ Icc (0 : ℝ) 1, (G w+t*(b-G w),w) ∈ E)
    (hc : 1 ≤ C) (hh : 1 ≤ H) (hx : H ≤ X) (dz : |w-z| ≤ H)
    (b₁ : |G z-a| ≤ C*X) (b₂ : |b-G w| ≤ C*X) (res : A*H ≤ C*X) :
    Ranges d (b,w) (4*C) X H := by
  have step : C ≤ 4*C := by linarith
  have nz : 0 ≤ A := (abs_nonneg _).trans (m.residual _ hz)
  have nc : 0 ≤ H := by linarith
  have ht : |w-z| ≤ C*X := (dz.trans hx).trans (le_mul_of_one_le_left (nc.trans hx) hc)
  have hd := (mul_le_mul_of_nonneg_left dz nz).trans res
  apply m.ranges (reg.enlarge step) (rel.enlarge step) hz hw first last (hh.trans hx) hh
  · linarith
  · exact dz.trans (le_mul_of_one_le_left nc (hc.trans step))

/-- Lemma 7.44(ii). The allowance for the slope is w + h H, even when
the geometric aspect differs from the coordinate aspect. -/
theorem Midline.wide {H W h : ℝ} (m : Midline E d I G G' A) (reg : Regular E d C)
    (rel : Relocated d (a,z) C) (hz : z ∈ I) (hw : w ∈ I)
    (first : ∀ t ∈ Icc (0 : ℝ) 1, (a+t*(G z-a),z) ∈ E)
    (last : ∀ t ∈ Icc (0 : ℝ) 1, (G w+t*(b-G w),w) ∈ E)
    (hc : 1 ≤ C) (hh : 1 ≤ H) (hwid : H ≤ W) (dz : |w-z| ≤ H)
    (b₁ : |G z-a| ≤ C*W) (b₂ : |b-G w| ≤ C*W) (hn : 0 ≤ h) (ha : A ≤ C*h) :
    Ranges d (b,w) (4*C) (W+h*H) H := by
  have ch := reg.nonneg
  have Hn : 0 ≤ H := by linarith
  have low : W ≤ W+h*H := le_add_of_nonneg_right (mul_nonneg hn Hn)
  have high := mul_le_mul_of_nonneg_left low ch
  apply m.scaled reg rel hz hw first last hc hh (hwid.trans low) dz (b₁.trans high) (b₂.trans high)
  have aux := mul_le_mul_of_nonneg_right ha Hn
  linarith [mul_nonneg ch (Hn.trans hwid)]

/-- Proposition 7.39 and Lemma 7.33. The horizontal range is cubic in H. -/
theorem Midline.vertical {H W : ℝ} (m : Midline E d I G G' A) (reg : Regular E d C)
    (rel : Relocated d (a,z) C) (hz : z ∈ I) (hw : w ∈ I)
    (first : ∀ t ∈ Icc (0 : ℝ) 1, (a+t*(G z-a),z) ∈ E)
    (last : ∀ t ∈ Icc (0 : ℝ) 1, (G w+t*(b-G w),w) ∈ E)
    (hc : 1 ≤ C) (hh : 1 ≤ H) (hwid : W ≤ H) (dz : |w-z| ≤ H)
    (b₁ : |G z-a| ≤ C*W) (b₂ : |b-G w| ≤ C*W) (ha : A ≤ C*H) :
    Ranges d (b,w) (4*C) (H^2) H := by
  have Hn : 0 ≤ H := by linarith
  have low : H ≤ H^2 := by rw [sq]; exact le_mul_of_one_le_right Hn hh
  have high := mul_le_mul_of_nonneg_left (hwid.trans low) reg.nonneg
  apply m.scaled reg rel hz hw first last hc hh low dz (b₁.trans high) (b₂.trans high)
  linarith [mul_le_mul_of_nonneg_right ha Hn]

/-- Group law in the last two coordinates, for comparison with Paper I,
line 1466. This checks the shear correction in both y and y-dz. -/
theorem right_comparison (e₀ f₀ d₀ e f d : ℝ) :
    (e₀ + e + d₀*f) - (d₀+d)*(f₀+f) =
    (e₀-d₀*f₀) + (e-d*f) - d*f₀ := by ring

/-- Any point outside the band is excluded as the source of a contained path. -/
theorem excluded_source {p q : Point} (outside : p ∉ E) : ¬JoinedIn E p q :=
  fun h => outside h.source_mem

end Tarry.PaperII
