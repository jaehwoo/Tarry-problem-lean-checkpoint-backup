import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
open Set
noncomputable section
namespace PaperI.TerminalFlow

/-- The coordinates in the group law at I1466, including translations. -/
structure Six where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def sizeLE (g : Six) (r : ℝ) : Prop :=
  |g.a| ≤ r ∧ |g.b| ≤ r ∧ |g.c| ≤ r ∧ |g.d| ≤ r ∧ |g.e| ≤ r ∧ |g.f| ≤ r

def sub (v u : Six) : Six :=
  ⟨v.a-u.a,v.b-u.b,v.c-u.c,v.d-u.d,v.e-u.e,v.f-u.f⟩

/-- Coordinates of g⁻¹h, obtained by solving g r = h. -/
def relative (g h : Six) : Six :=
  let D := h.d-g.d
  let F := h.f-g.f
  let E := h.e-g.e-g.d*F
  ⟨h.a-g.a,h.b-g.b-g.a*D,h.c-g.c-g.a*E-g.b*F,D,E,F⟩

structure Follows (g u : ℝ → Six) (I : Set ℝ) (t : ℝ) : Prop where
  a : HasDerivWithinAt (fun x => (g x).a) (u t).a I t
  b : HasDerivWithinAt (fun x => (g x).b) ((u t).b+(g t).a*(u t).d) I t
  c : HasDerivWithinAt (fun x => (g x).c) ((u t).c+(g t).a*(u t).e+(g t).b*(u t).f) I t
  d : HasDerivWithinAt (fun x => (g x).d) (u t).d I t
  e : HasDerivWithinAt (fun x => (g x).e) ((u t).e+(g t).d*(u t).f) I t
  f : HasDerivWithinAt (fun x => (g x).f) (u t).f I t

private theorem integrate {I : Set ℝ} {T r : ℝ} {f d : ℝ → ℝ}
    (conv : Convex ℝ I) (zero : (0:ℝ)∈I) (span : ∀ t∈I, |t|≤T)
    (init : f 0=0) (hr : 0≤r)
    (der : ∀ t∈I, HasDerivWithinAt f (d t) I t) (bd : ∀ t∈I, |d t|≤r) :
    ∀ t∈I, |f t|≤r*T := by
  intro t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der bd conv zero ht
  simpa [init, Real.norm_eq_abs] using h.trans (mul_le_mul_of_nonneg_left (by simpa using span t ht) hr)

private theorem second_bound {δ A v u D ε B M : ℝ}
    (hδ : |δ|≤ε) (ha : |A|≤B) (hv : |v|≤M) (hu : |u|≤M) (hd : |D|≤B) :
    |δ+A*v-u*D|≤ε+2*M*B := by
  calc
    _ ≤ (|δ|+|A*v|)+|u*D| := (abs_sub _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ (ε+B*M)+M*B := by
      rw [abs_mul,abs_mul]
      exact add_le_add (add_le_add hδ (mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha))) (mul_le_mul hu hd (abs_nonneg _) ((abs_nonneg _).trans hu))
    _ = _ := by ring

/-- I1438. Two genuine affine trajectories with identical initial frame and nearby
body velocities have polynomially close right relative coordinates in either time direction. -/
theorem relative_flow_bound {I : Set ℝ} {T M ε : ℝ} {g h u v : ℝ → Six}
    (conv : Convex ℝ I) (zero : (0:ℝ)∈I) (span : ∀ t∈I, |t|≤T)
    (hM : 0≤M) (he : 0≤ε) (init : h 0=g 0)
    (hg : ∀ t∈I, Follows g u I t) (hh : ∀ t∈I, Follows h v I t)
    (hu : ∀ t∈I,sizeLE (u t) M) (hv : ∀ t∈I,sizeLE (v t) M)
    (diff : ∀ t∈I,sizeLE (sub (v t) (u t)) ε) :
    ∀ t∈I,sizeLE (relative (g t) (h t)) ((ε*T)*(1+4*M*T*(1+2*M*T))) := by
  let R := fun t => relative (g t) (h t)
  let δ := fun t => sub (v t) (u t)
  have hT : 0≤T := by simpa using span 0 zero
  let A := ε*T
  let B := (ε+2*M*A)*T
  have hA : 0≤A := mul_nonneg he hT
  have hB : 0≤B := by dsimp [B]; positivity
  have leAB : A≤B := by exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hT
  have bounds (k : Six → ℝ) (d : ℝ → ℝ) (r : ℝ) (hr : 0≤r)
      (hz : k (R 0)=0) (hd : ∀ t∈I,HasDerivWithinAt (fun x => k (R x)) (d t) I t)
      (hb : ∀ t∈I,|d t|≤r) := integrate conv zero span hz hr hd hb
  have a := bounds Six.a (fun t => (δ t).a) ε he (by simp [R,relative,init])
    (fun t ht => (hh t ht).a.sub (hg t ht).a) (fun t ht => (diff t ht).1)
  have d := bounds Six.d (fun t => (δ t).d) ε he (by simp [R,relative,init])
    (fun t ht => (hh t ht).d.sub (hg t ht).d) (fun t ht => (diff t ht).2.2.2.1)
  have f := bounds Six.f (fun t => (δ t).f) ε he (by simp [R,relative,init])
    (fun t ht => (hh t ht).f.sub (hg t ht).f) (fun t ht => (diff t ht).2.2.2.2.2)
  let b' := fun t => (δ t).b+(R t).a*(v t).d-(u t).a*(R t).d
  let e' := fun t => (δ t).e+(R t).d*(v t).f-(u t).d*(R t).f
  have db (t : ℝ) (ht : t∈I) : HasDerivWithinAt (fun x => (R x).b) (b' t) I t := by
    convert ((hh t ht).b.sub (hg t ht).b).sub ((hg t ht).a.mul ((hh t ht).d.sub (hg t ht).d)) using 1; dsimp [R,relative,b',δ,sub]; ring
  have de (t : ℝ) (ht : t∈I) : HasDerivWithinAt (fun x => (R x).e) (e' t) I t := by
    convert ((hh t ht).e.sub (hg t ht).e).sub ((hg t ht).d.mul ((hh t ht).f.sub (hg t ht).f)) using 1; dsimp [R,relative,e',δ,sub]; ring
  have b := bounds Six.b b' (ε+2*M*A) (by positivity) (by simp [R,relative,init]) db
    (fun t ht => second_bound (diff t ht).2.1 (a t ht) (hv t ht).2.2.2.1 (hu t ht).1 (d t ht))
  have e := bounds Six.e e' (ε+2*M*A) (by positivity) (by simp [R,relative,init]) de
    (fun t ht => second_bound (diff t ht).2.2.2.2.1 (d t ht) (hv t ht).2.2.2.2.2 (hu t ht).2.2.2.1 (f t ht))
  let c' := fun t => (δ t).c+(R t).a*(v t).e-(u t).a*(R t).e+((R t).b*(v t).f-(u t).b*(R t).f)
  have dc (t : ℝ) (ht : t∈I) : HasDerivWithinAt (fun x => (R x).c) (c' t) I t := by
    convert (((hh t ht).c.sub (hg t ht).c).sub ((hg t ht).a.mul (de t ht))).sub ((hg t ht).b.mul ((hh t ht).f.sub (hg t ht).f)) using 1; dsimp [R,relative,c',e',δ,sub]; ring
  have c := bounds Six.c c' (ε+4*M*B) (by positivity) (by simp [R,relative,init]) dc (by
    intro t ht
    have h1 := second_bound (diff t ht).2.2.1 ((a t ht).trans leAB) (hv t ht).2.2.2.2.1 (hu t ht).1 (e t ht)
    have h2 := second_bound (show |(0:ℝ)|≤0 by simp) (b t ht) (hv t ht).2.2.2.2.2 (hu t ht).2.1 ((f t ht).trans leAB)
    simp only [abs_zero,zero_add] at h2
    exact (abs_add _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  have eq : (ε+4*M*B)*T=(ε*T)*(1+4*M*T*(1+2*M*T)) := by dsimp [A,B]; ring
  have leBC : B≤(ε+4*M*B)*T := by
    apply mul_le_mul_of_nonneg_right _ hT
    nlinarith only [mul_le_mul_of_nonneg_left leAB hM,mul_nonneg hM hB]
  intro t ht
  rw [←eq]
  exact ⟨(a t ht).trans (leAB.trans leBC),(b t ht).trans leBC,c t ht,(d t ht).trans (leAB.trans leBC),(e t ht).trans leBC,(f t ht).trans (leAB.trans leBC)⟩

theorem terminal_budget {T M ε c : ℝ} (hT : 1≤T) (hM : 0≤M) (he : 0≤ε)
    (hsmall : ε≤c/T^4) :
    (ε*T)*(1+4*M*T*(1+2*M*T)) ≤ c*(1+4*M*(1+2*M))/T := by
  have ht : 0<T := by linarith
  have inner : 1+2*M*T≤(1+2*M)*T := by nlinarith only [hT]
  have ht2 : 1≤T*T := one_le_mul_of_one_le_of_one_le hT hT
  have outer : 1+4*M*T*(1+2*M*T)≤(1+4*M*(1+2*M))*(T*T) := by
    calc
      _ ≤ T*T+(4*M*T)*((1+2*M)*T) := add_le_add ht2 (mul_le_mul_of_nonneg_left inner (by positivity))
      _ = _ := by ring
  apply (le_div_iff₀ ht).mpr
  have hpow := (le_div_iff₀ (pow_pos ht 4)).mp hsmall
  calc
    _ ≤ ((ε*T)*((1+4*M*(1+2*M))*(T*T)))*T := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left outer (by positivity)) ht.le
    _ = (ε*T^4)*(1+4*M*(1+2*M)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

end PaperI.TerminalFlow
