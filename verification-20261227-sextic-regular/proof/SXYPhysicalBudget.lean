import SXAYExtract
import SXYSRoster
import SXAUnion
import SXACentralSlice
import QuarticLog
import DTagScale

/-! I1608–1614. The ordinary e coordinate has the dγ correction. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SYChart

def System (g : ℝ → Gp) (a b d f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
    (originalUpperBodyVelocity (g t) ![a t,b t,0,d t,y,f t]) (Set.Icc (0:ℝ) 4) t

variable {g : ℝ → Gp} {a b d f : ℝ → ℝ} {y : ℝ}

def primitiveRate (g : ℝ → Gp) (a b d f : ℝ → ℝ) (y t : ℝ) : Gp :=
  ![a t,b t+g t 0*d t,g t 0*y+g t 1*f t,d t,y+g t 3*f t,f t]

theorem primitive_system (hg : System g a b d f y) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    HasDerivWithinAt g (primitiveRate g a b d f y t) (Set.Icc (0:ℝ) 4) t := by
  have he : primitiveRate g a b d f y t =
      originalUpperBodyVelocity (g t) ![a t,b t,0,d t,y,f t] := by
    ext i
    fin_cases i <;> simp [primitiveRate, originalUpperBodyVelocity]
  rw [he]
  exact hg t ht

theorem original_eq {z l g x : Gp} {τ₀ τ : ℝ} (hl : l = move z τ₀)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l g) (shearFrame (-τ))) :
    originalUpperRelativeFrame z x =
      ![g 0+τ₀-τ,g 1+τ₀*g 3,g 2+τ₀*g 4,g 3,g 4,g 5] := by
  rw [hx,hl,move_eq]
  ext i
  fin_cases i <;> simp [originalUpperRelativeFrame,originalUpperAffineComp,
    originalUpperAffineInv,shearFrame] <;> ring

theorem primitive_bound (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {p q : ℝ → ℝ} (hp : p 0 = 0) (hd : ∀ t, HasDerivAt p (q t) t)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - q t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - p t| ≤ 4*R := by
  let F := fun t => g t j - p t
  let v := fun t => primitiveRate g a b d f y t j - q t
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt F (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (primitive_system hg t ht) j).sub
      (hd t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ R :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : F 0 = 0 := by simp [F,h0,hp]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

theorem rate_bound_zero (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  simpa only [sub_zero] using primitive_bound h0 hg j (p:=fun _ => 0) (q:=fun _ => 0)
    rfl (fun t => hasDerivAt_const t (0:ℝ)) hR (by simpa only [sub_zero] using hv)

theorem rate_bound_one (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - 1| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t| ≤ 4*R :=
  primitive_bound h0 hg j (p:=fun t => t) (q:=fun _ => 1) rfl hasDerivAt_id' hR hv

theorem rate_bound_linear (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - t| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^2/2| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
  norm_num

theorem rate_bound_quadratic (h0 : g 0 = 0) (hg : System g a b d f y) (j : Fin 6)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |primitiveRate g a b d f y t j - t^2/2| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - t^3/6| ≤ 4*R := by
  apply primitive_bound h0 hg j (q:=fun t => t^2/2) (by norm_num) _ hR hv
  intro t
  convert ((hasDerivAt_id' t).pow 3).div_const 6 using 1
  norm_num
  ring


#print axioms primitive_system
#print axioms original_eq
#print axioms primitive_bound
#print axioms rate_bound_zero
#print axioms rate_bound_one
#print axioms rate_bound_linear
#print axioms rate_bound_quadratic
end PaperII.SYChart
end

/-! I1631–1635. Rows are homogeneous affine rows. For any starting row
the map at time t is right multiplication by S(r₀) P G(t) P S(-r(t)),
with P the exchange of x,y. The two diagonal entries have opposite signs. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.SYChart.Swap

abbrev Row := Fin 4 → ℝ

def through (x v : Row) (g : Gp) : Prop :=
  v 0 = x 0 ∧ v 1 = x 0*g 0 + x 1 ∧
  v 2 = x 0*g 1 + x 1*g 3 + x 2 ∧ v 3 = x 0*g 2 + x 1*g 4 + x 2*g 5 + x 3

def exchange (x : Row) : Row := ![x 1,x 0,x 2,x 3]
def shear (r : ℝ) (x : Row) : Row := ![x 0,x 1-r*x 0,x 2,x 3]

def image (u v z c r : ℝ) (g : Gp) : Row :=
  ![u+v*g 0,v+r*(u+v*g 0),z+u*g 3+v*g 1,c+z*g 5+u*g 4+v*g 2]

def full (r₀ r : ℝ) (g : Gp) (x : Row) :=
  image (x 0) (x 1-r₀*x 0) (x 2) (x 3) r g

theorem exchange_eq (r₀ r : ℝ) (x y : Row) (g : Gp)
    (h : through (exchange (shear r₀ x)) y g) :
    full r₀ r g x = shear (-r) (exchange y) := by
  obtain ⟨a,b,c,d⟩ := h
  simp [exchange,shear] at a b c d
  ext j
  fin_cases j <;> simp [full,image,shear,exchange,a,b,c,d] <;> ring_nf; simp

theorem initial (r : ℝ) (x : Row) : full r r 0 x = x := by
  ext j
  fin_cases j <;> simp [full,image]

def field (p q u d f y : ℝ) (x : Row) : Row :=
  ![-p*x 0+u*x 1,q*x 0+p*x 1,d*x 1,y*x 0 + f*x 2]

variable {g : ℝ → Gp} {a b d f r : ℝ → ℝ} {w t : ℝ}

theorem swapped_field (h : System g a b d f w)
    (ht : t ∈ Icc (0:ℝ) 4) {r' : ℝ}
    (hr : HasDerivWithinAt r r' (Icc (0:ℝ) 4) t)
    (hd : d t = r t * b t) (x : Row) (r₀ : ℝ) :
    let y := fun s => full r₀ (r s) (g s) x
    HasDerivWithinAt y
      (field (r t*a t) (r'-(r t)^2*a t) (a t) (b t) (f t) w (y t))
      (Icc (0:ℝ) 4) t := by
  intro y
  let u := x 0
  let v := x 1-r₀*x 0
  let z := x 2
  let c := x 3
  have hh := hasDerivWithinAt_pi.mp (primitive_system h t ht)
  have dx := ((hh 0).const_mul v).const_add u
  have dy := (hr.mul dx).const_add v
  have dz := (((hh 3).const_mul u).const_add z).add ((hh 1).const_mul v)
  have dc := ((((hh 5).const_mul z).const_add c).add ((hh 4).const_mul u)).add ((hh 2).const_mul v)
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · convert dx using 1
    simp [field,y,full,image,primitiveRate,u,v]
    ring
  · convert dy using 1
    simp [field,y,full,image,primitiveRate,u,v]
    ring
  · convert dz using 1
    simp [field,y,full,image,primitiveRate,u,v,hd]
    ring
  · convert dc using 1
    simp [field,y,full,image,primitiveRate,u,v,z]
    ring

#print axioms exchange_eq
#print axioms initial
#print axioms swapped_field
end PaperII.SYChart.Swap
end

/-! The numerator loses all dependence on τ and τ′. This equality
must precede the relative comparison, including when it vanishes. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def numerator (u v : Gp) : ℝ :=
  v 3*u 1-u 3*v 1-u 3*u 3*u 0

def betaPrime (u v : Gp) : ℝ :=
  v 1 - (v 2*u 3+u 2*v 3)

def slope (u v : Gp) : ℝ :=
  (v 3 * yRate u v 1 - u 3 * betaPrime u v)/(yRate u v 1)^2

theorem quotient_identity (u v : Gp) (hb : yRate u v 1 ≠ 0) :
    (slope u v - (u 3/yRate u v 1)^2 * yRate u v 0) / yRate u v 1 =
      numerator u v/(yRate u v 1)^3 := by
  have he : v 3 * yRate u v 1 - u 3 * betaPrime u v - u 3^2*yRate u v 0 =
      numerator u v := by
    simp [yRate,numerator,betaPrime]
    ring
  unfold slope
  rw [← he]
  field_simp
  ring_nf
  simp

theorem slope_deriv (S : ScaledSlot A j h t x z I σ δ f ψ)
    (y : ℝ) (hy : y ∈ Icc 0 4)
    (hb : gaugeRate A j h x (ψ (δ*y)) 1 ≠ 0) :
    let u := slotRate A j h x (ψ (δ*y))
    let v := firstRate A j h x (ψ (δ*y))
    let w := fun a => gaugeRate A j h x (ψ (δ*a))
    HasDerivWithinAt (fun a => w a 3 / w a 1) (σ*δ*slope u v) (Icc 0 4) y := by
  intro u v w
  have hs (i : Fin 6) :
      HasDerivWithinAt (fun a => slotRate A j h x (ψ (δ*a)) i)
        (σ*δ*v i) (Icc (0:ℝ) 4) y := S.observed_step y hy (.inl i) 0
  have hd : HasDerivWithinAt (fun a => w a 1) (σ*δ*betaPrime u v) (Icc 0 4) y := by
    convert (hs 1).sub ((hs 2).mul (hs 3)) using 1
    unfold betaPrime u
    ring
  have he : HasDerivWithinAt (fun a => w a 3) (σ*δ*v 3) (Icc 0 4) y := hs 3
  convert he.div hd hb using 1
  change _ = (σ*δ*v 3*yRate u v 1-u 3*(σ*δ*betaPrime u v))/(yRate u v 1)^2
  unfold slope
  ring

theorem y_system (S : ScaledSlot A j h t x z I σ δ f ψ) (hb : b.1.index = 4) :
    let w := fun a => gaugeRate A j h x (ψ (δ*a))
    let g := yPath A j h x f ψ δ
    System g (fun a => σ*δ*w a 0) (fun a => σ*δ*w a 1)
      (fun a => σ*δ*w a 3) (fun a => σ*δ*w a 5) (σ*δ) := by
  intro w g a ha
  have he : ![σ*δ*w a 0,σ*δ*w a 1,0,σ*δ*w a 3,σ*δ,σ*δ*w a 5] = (σ*δ) • w a := by
    ext i
    fin_cases i <;> simp [w,gaugeRate,yRate]
  rw [he]
  exact scaled_body S hb a ha

#print axioms quotient_identity
#print axioms slope_deriv
#print axioms y_system
end PaperII.SYChart.Swap
end


/-! I1611–1614. Both the based triangular path and the corresponding
relative path in the original frame obey the same six widths. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SYChart

structure Inside (H U V W L : ℝ) (x : Gp) : Prop where
  a : |x 0| ≤ L*U
  b : |x 1| ≤ L*(H+U*V)
  c : |x 2| ≤ L*(H*(U+W)+U*V*W)
  d : |x 3| ≤ L*V
  e : |x 4| ≤ L*(H+V*W)
  f : |x 5| ≤ L*W

variable {H U V W B : ℝ}

theorem physical_box {g : ℝ → Gp} {a b d f : ℝ → ℝ} {y : ℝ}
    (hz : g 0 = 0) (hg : System g a b d f y) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (hy : |y| ≤ H)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |a t| ≤ 2*U ∧ |b t| ≤ 2*B*H ∧ |d t| ≤ 2*V ∧ |f t| ≤ 2*W)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    Inside H U V W (512*B) (g t) := by
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have h := zero_lt_one.trans_le hH
  have hA := rate_bound_zero hz hg 0 (R:=2*U) (by positivity) (fun s hs => (hb s hs).1)
  have hD := rate_bound_zero hz hg 3 (R:=2*V) (by positivity) (fun s hs => (hb s hs).2.2.1)
  have hF := rate_bound_zero hz hg 5 (R:=2*W) (by positivity) (fun s hs => (hb s hs).2.2.2)
  have hX := rate_bound_zero hz hg 1 (R:=2*B*H+4*(2*U)*(2*V)) (by positivity) (by
    intro s hs
    change |b s+g s 0*d s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb s hs).2.1 (mul_le_mul (hA s hs)
      (hb s hs).2.2.1 (abs_nonneg _) (by positivity)))
  have hY := rate_bound_zero hz hg 4 (R:=H+4*(2*V)*(2*W)) (by positivity) (by
    intro s hs
    change |y+g s 3*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hy (mul_le_mul (hD s hs)
      (hb s hs).2.2.2 (abs_nonneg _) (by positivity)))
  have hZ := rate_bound_zero hz hg 2
    (R:=4*(2*U)*H+4*(2*B*H+4*(2*U)*(2*V))*(2*W)) (by positivity) (by
    intro s hs
    change |g s 0*y+g s 1*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hA s hs) hy (abs_nonneg _) (by positivity))
      (mul_le_mul (hX s hs) (hb s hs).2.2.2 (abs_nonneg _) (by positivity)))
  have small {Z : ℝ} (hZ : 0 < Z) : 4*(2*Z) ≤ 512*B*Z := by
    linarith only [mul_le_mul_of_nonneg_right hB hZ.le,hZ]
  refine ⟨(hA t ht).trans (small u),(hX t ht).trans ?_,(hZ t ht).trans ?_,
    (hD t ht).trans (small v),(hY t ht).trans ?_,(hF t ht).trans (small w)⟩
  · linarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg u.le v.le),
      mul_pos u v,show 0 < B*H by positivity]
  · linarith only [mul_le_mul_of_nonneg_right hB (show 0 ≤ H*U by positivity),
      mul_le_mul_of_nonneg_right hB (show 0 ≤ U*V*W by positivity),
      show 0 < B*H*W by positivity,mul_pos h u]
  · linarith only [mul_le_mul_of_nonneg_right hB h.le,
      mul_le_mul_of_nonneg_right hB (mul_nonneg v.le w.le),h,mul_pos v w]

theorem original_box {g z l x : Gp} {τ₀ τ : ℝ}
    (hB : 1 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hg : Inside H U V W B g) (h₀ : |τ₀| ≤ B) (hτ : |τ| ≤ B)
    (hl : l = move z τ₀)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l g) (shearFrame (-τ))) :
    Inside H U V W (4*B^2) (originalUpperRelativeFrame z x) := by
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have h := zero_lt_one.trans_le hH
  have hB' : B ≤ B^2 := by nlinarith
  have hB'' : B ≤ 4*B^2 := by linarith
  have extra {c d R S : ℝ} (hs : 0 ≤ S) (hsr : S ≤ R) (hc : |c| ≤ B*R) (hd : |d| ≤ B*S) :
      |c+τ₀*d| ≤ 4*B^2*R := by
    have hR := hs.trans hsr
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hp := mul_le_mul h₀ hd (abs_nonneg d) (by positivity)
    linarith only [hp,hc,mul_le_mul_of_nonneg_left hsr (sq_nonneg B),
      mul_le_mul_of_nonneg_right hB' hR,mul_nonneg (sq_nonneg B) hR]
  rw [original_eq hl hx]
  refine ⟨?_,extra v.le ?_ hg.b hg.d,extra (by positivity) ?_ hg.c hg.e,
    hg.d.trans (mul_le_mul_of_nonneg_right hB'' v.le),
    hg.e.trans (mul_le_mul_of_nonneg_right hB'' (by positivity)),
    hg.f.trans (mul_le_mul_of_nonneg_right hB'' w.le)⟩
  · exact (abs_sub (g 0+τ₀) τ).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hg.a h₀)) hτ).trans (by
        linarith only [mul_le_mul_of_nonneg_right hB' u.le,
          mul_le_mul_of_nonneg_left hu (show 0 ≤ B by positivity),hB]))
  · linarith only [mul_le_mul_of_nonneg_right hu v.le,h]
  · linarith only [mul_le_mul_of_nonneg_right hu h.le,
      mul_le_mul_of_nonneg_right hu (mul_nonneg v.le w.le),mul_pos h w]

#print axioms physical_box
#print axioms original_box
end PaperII.SYChart
end

/-! Real widths already include any fixed conditioning factors.
The second shear and middle translation require coupled rounding. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.SYChart

variable {A R S D E F : ℝ}

def Rect (A R S D E F : ℝ) (x : Gp) :=
  |x 0| ≤ A ∧ |x 1| ≤ R ∧ |x 2| ≤ S ∧ |x 3| ≤ D ∧ |x 4| ≤ E ∧ |x 5| ≤ F

theorem correction {s t u r a : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ a) (hu : |u| ≤ 1) (ha : a ≤ r) :
    |s-t*u| ≤ 2*r := by
  have h : |t*u| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (ht.trans ha)
  exact (abs_sub _ _).trans (by linarith only [hs,h])

theorem fine_error {u t r : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ r) (hu : |u| ≤ r⁻¹) :
    |u| ≤ 1 ∧ |-(t*u)| ≤ 1 := by
  have h : 0 < r := by linarith
  rw [abs_neg,abs_mul]
  exact ⟨hu.trans (inv_le_one_of_one_le₀ hr),
    (mul_le_mul ht hu (abs_nonneg _) h.le).trans_eq (mul_inv_cancel₀ h.ne')⟩

theorem round_last {x : Gp} {a b d e f : ℝ}
    (h : Rect A R S D E F x)
    (har : A ≤ R) (hrs : R ≤ S)
    (ma : |a| ≤ A) (mb : |b| ≤ 2*R)
    (df : |x 5-f| ≤ 1) (de : |x 4-d*(x 5-f)-e| ≤ 1) :
    |x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)| ≤ 4*S := by
  have hraw := correction h.2.2.1 ma de (har.trans hrs)
  simpa only [show (4:ℝ) = 2*2 by norm_num, mul_assoc] using
    correction hraw mb df (mul_le_mul_of_nonneg_left hrs (by norm_num : (0:ℝ) ≤ 2))

theorem rounded {x : Gp} {a b c d e f : ℝ} (N : Finset Gp)
    (hn : ![a,b,c,d,e,f] ∈ N)
    (da : |x 0-a| ≤ 1) (db : |x 1-a*(x 3-d)-b| ≤ 1)
    (dc : |x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)-c| ≤ 1)
    (dd : |x 3-d| ≤ 1) (de : |x 4-d*(x 5-f)-e| ≤ 1) (df : |x 5-f| ≤ 1) :
    Near N x := by
  refine ⟨_,hn,![x 0-a,x 1-a*(x 3-d)-b,x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)-c,
    x 3-d,x 4-d*(x 5-f)-e,x 5-f],?_,?_⟩
  · funext i
    fin_cases i <;> simp [originalUpperAffineComp]; ring
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [da,db,dc,dd,de,df]

#print axioms correction
#print axioms fine_error
#print axioms round_last
#print axioms rounded
end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.SYChart

variable {A R S D E F : ℝ}

theorem mesh_b (hA : 1 ≤ A) (hR : 1 ≤ R) (hS : 1 ≤ S) (hD : 1 ≤ D)
    (hE : 1 ≤ E) (hF : 1 ≤ F) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E) (q : ℝ) :
    ∃ N : Finset Gp, (N.card : ℝ) ≤ 1944 * (A*S*D*E*F*A) ∧
      (∀ g ∈ N, g 1 = q) ∧ ∀ x, Rect A R S D E F x → x 1 = q → Near N x := by
  obtain ⟨Sa,na,ra⟩ := axis (M:=A) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nc,rc⟩ := axis (M:=4*S) (by positivity) one_pos (by linarith)
  obtain ⟨Sd,nd,rd⟩ := axis (M:=D) (by positivity) (inv_pos.mpr (by positivity : 0 < A)) ((inv_le_one_of_one_le₀ hA).trans hD)
  obtain ⟨Se,ne,re⟩ := axis (M:=2*E) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nf,rf⟩ := axis (M:=F) (by positivity) one_pos (by linarith)
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,q,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
  refine ⟨(Sa ×ˢ Sc ×ˢ Sd ×ˢ Se ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul na (mul_le_mul nc (mul_le_mul nd (mul_le_mul ne nf (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [div_inv_eq_mul]
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x hx rfl
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',ha',da,ma⟩ := ra _ a
  obtain ⟨d',hd',dd,md⟩ := rd _ d
  obtain ⟨f',hf',df,_⟩ := rf _ f
  obtain ⟨dd',db'⟩ := fine_error hA ma dd
  have db : |x 1-a'*(x 3-d')-x 1| ≤ 1 := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact db'
  have mb := b.trans (show R ≤ 2*R by linarith)
  obtain ⟨e',he',de,_⟩ := re _ (correction e md df hde)
  obtain ⟨c',hc',dc,_⟩ := rc _ (round_last (x:=x) ⟨a,b,c,d,e,f⟩ har hrs ma mb df de)
  refine rounded (a:=a') (b:=x 1) (c:=c') (d:=d') (e:=e') (f:=f')
    _ ?_ da db dc dd' de df
  change g (a',c',d',e',f') ∈ _
  exact Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hc',hd',he',hf'⟩)

#print axioms mesh_b
end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.SYChart

variable {A R S D E F : ℝ}

theorem mesh_d (hA : 1 ≤ A) (hR : 1 ≤ R) (hS : 1 ≤ S) (_hD : 1 ≤ D)
    (hE : 1 ≤ E) (hF : 1 ≤ F) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E) (q : ℝ) :
    ∃ N : Finset Gp, (N.card : ℝ) ≤ 3888 * (A*R*S*E*F) ∧
      (∀ g ∈ N, g 3 = q) ∧ ∀ x, Rect A R S D E F x → x 3 = q → Near N x := by
  obtain ⟨Sa,na,ra⟩ := axis (M:=A) (by positivity) one_pos (by linarith)
  obtain ⟨Sb,nb,rb⟩ := axis (M:=2*R) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nc,rc⟩ := axis (M:=4*S) (by positivity) one_pos (by linarith)
  obtain ⟨Se,ne,re⟩ := axis (M:=2*E) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nf,rf⟩ := axis (M:=F) (by positivity) one_pos (by linarith)
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,z.2.1,z.2.2.1,q,z.2.2.2.1,z.2.2.2.2]
  refine ⟨(Sa ×ˢ Sb ×ˢ Sc ×ˢ Se ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul na (mul_le_mul nb (mul_le_mul nc (mul_le_mul ne nf (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x hx rfl
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',ha',da,ma⟩ := ra _ a
  have dd : |x 3-x 3| ≤ 1 := by simp
  obtain ⟨f',hf',df,_⟩ := rf _ f
  obtain ⟨b',hb',db,mb⟩ := rb _ (correction b ma dd har)
  obtain ⟨e',he',de,_⟩ := re _ (correction e d df hde)
  obtain ⟨c',hc',dc,_⟩ := rc _ (round_last (x:=x) ⟨a,b,c,d,e,f⟩ har hrs ma mb df de)
  refine rounded (a:=a') (b:=b') (c:=c') (d:=x 3) (e:=e') (f:=f')
    _ ?_ da db dc dd de df
  change g (a',b',c',e',f') ∈ _
  exact Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hb',hc',he',hf'⟩)

#print axioms mesh_d
end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.SYChart

variable {A R S D E F : ℝ}

theorem mesh_e (hA : 1 ≤ A) (hR : 1 ≤ R) (hS : 1 ≤ S) (hD : 1 ≤ D)
    (_hE : 1 ≤ E) (hF : 1 ≤ F) (har : A ≤ R) (hrs : R ≤ S) (q : ℝ) :
    ∃ N : Finset Gp, (N.card : ℝ) ≤ 1944 * (A*R*S*D*F*D) ∧
      (∀ g ∈ N, g 4 = q) ∧ ∀ x, Rect A R S D E F x → x 4 = q → Near N x := by
  obtain ⟨Sa,na,ra⟩ := axis (M:=A) (by positivity) one_pos (by linarith)
  obtain ⟨Sb,nb,rb⟩ := axis (M:=2*R) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nc,rc⟩ := axis (M:=4*S) (by positivity) one_pos (by linarith)
  obtain ⟨Sd,nd,rd⟩ := axis (M:=D) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nf,rf⟩ := axis (M:=F) (by positivity) (inv_pos.mpr (by positivity : 0 < D)) ((inv_le_one_of_one_le₀ hD).trans hF)
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,q,z.2.2.2.2]
  refine ⟨(Sa ×ˢ Sb ×ˢ Sc ×ˢ Sd ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul na (mul_le_mul nb (mul_le_mul nc (mul_le_mul nd nf (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [div_inv_eq_mul]
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x hx rfl
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',ha',da,ma⟩ := ra _ a
  obtain ⟨d',hd',dd,md⟩ := rd _ d
  obtain ⟨f',hf',df,_⟩ := rf _ f
  obtain ⟨b',hb',db,mb⟩ := rb _ (correction b ma dd har)
  obtain ⟨df',de'⟩ := fine_error hD md df
  have de : |x 4-d'*(x 5-f')-x 4| ≤ 1 := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact de'
  obtain ⟨c',hc',dc,_⟩ := rc _ (round_last (x:=x) ⟨a,b,c,d,e,f⟩ har hrs ma mb df' de)
  refine rounded (a:=a') (b:=b') (c:=c') (d:=d') (e:=x 4) (f:=f')
    _ ?_ da db dc dd de df'
  change g (a',b',c',d',f') ∈ _
  exact Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hb',hc',hd',hf'⟩)

#print axioms mesh_e
end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

def cutAxis : Regime → Fin 6
  | .mixed => 4
  | .linear | .chain => 3
  | .swapMixed | .swapCubic => 1

def Frames (m : ℕ) (P K β C G H U V W B : ℝ) (j : Fin 6) (Y : Set (CoefficientSpace 6)) :=
  ∃ levels : Fin m → ℝ, ∀ J ∈ Y, ∃ h : Tuple m,
    Window K J h ∧ Alternative 6 P (G/C) β h ∧ ‖h 0‖ ≤ B ∧
      ∀ i, Inside H U V W B (h i.succ) ∧ |h i.succ j - levels i| ≤ 1

def fullCost (H U V W : ℝ) : Regime → ℝ
  | .mixed => U*(H+U*V)*(H*(U+W)+U*V*W)*V*W*V
  | .linear | .chain => U*(H+U*V)*(H*(U+W)+U*V*W)*(H+V*W)*W
  | .swapMixed | .swapCubic => U*(H*(U+W)+U*V*W)*V*(H+V*W)*W*U

def Approx (S : Finset Gp) (x : Gp) :=
  ∃ g ∈ S, ∃ u : Gp, x = originalUpperAffineComp g u ∧ ‖u‖ ≤ 4

end PaperII.SYChart
end


noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

open PaperII.Quartic (lg budget lg_one budget_ge)

theorem log_bound (n e : ℕ) :
    ∃ b : ℕ, ∀ {P H d B L : ℝ}, 2 ≤ P → 0 < d → d ≤ 1 →
      1 ≤ H → H ≤ P^e/d → 1 ≤ B → B ≤ P^n → 1 ≤ L → L ≤ B →
      0 ≤ logFactor B L H ∧ logFactor B L H ≤ (budget P d)^b := by
  let D := 4*(n:ℝ)+e+2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (D / Real.log 2 + 1) (by norm_num : (1:ℝ) < 2)
  refine ⟨b+1,?_⟩
  intro P H d B L hP hd hd' hh hH hB hb' hL hl
  have hp : 0 < P := by linarith
  have hp' := Real.log_nonneg (by linarith : 1 ≤ P)
  have hdi := Real.log_nonneg ((one_le_inv₀ hd).mpr hd')
  have hg := lg_one hP hd hd'
  have h1 : 0 < lg P d := zero_lt_one.trans_le hg
  have hbp := hP.trans (budget_ge hP hd hd')
  have hl' : 1+L ≤ P*B := by
    linarith only [mul_le_mul_of_nonneg_right hP (zero_le_one.trans hB),hl,hB]
  have hlogB := Real.log_le_log (by positivity) hb'
  have hlogH := Real.log_le_log (by positivity) hH
  have hlogL := Real.log_le_log (by positivity) hl'
  rw [Real.log_pow] at hlogB
  rw [div_eq_mul_inv,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlogH
  rw [Real.log_mul (by positivity) (by positivity)] at hlogL
  have hlog : 3*Real.log B+Real.log H+Real.log (1+L) ≤ D*lg P d := by
    unfold D lg
    linarith only [hlogB,hlogH,hlogL, hp',hdi,
      show 0 ≤ (n:ℝ)*Real.log d⁻¹ by positivity,
      show 0 ≤ (e:ℝ)*Real.log d⁻¹ by positivity,
      Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) n]
  constructor
  · unfold logFactor
    have hb0 := Real.log_nonneg hB
    have hh0 := Real.log_nonneg hh
    have hl0 := Real.log_nonneg (show 1 ≤ 1+L by linarith)
    positivity
  calc
    _ ≤ D*lg P d / Real.log 2 + lg P d := add_le_add
      (div_le_div_of_nonneg_right hlog h₂.le) hg
    _ = (D / Real.log 2+1)*lg P d := by ring
    _ ≤ (budget P d)^b*budget P d := mul_le_mul
      (hb.le.trans (pow_le_pow_left₀ (by norm_num) hbp _))
      (le_mul_of_one_le_left h1.le (by linarith)) h1.le (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ _ _).symm

#print axioms log_bound

end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

variable {H U V W B L A Z T t : ℝ}

private theorem inflated {x y : ℝ} (hB : 8 ≤ B)
    (hy : 0 ≤ y) (hx : x ≤ B*y) : y+x ≤ B^2*y := by
  have h : 1+B ≤ B^2 := by nlinarith
  linarith only [hx,mul_le_mul_of_nonneg_right h hy]

private theorem inflated3 {x y z : ℝ} (hB : 8 ≤ B)
    (hy : 0 ≤ y) (hx : x ≤ B*y) (hz : z ≤ B*y) : x+y+z ≤ B^2*y := by
  have h : B+1+B ≤ B^2 := by nlinarith
  linarith only [hx,hz,mul_le_mul_of_nonneg_right h hy]

private theorem mixed_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) :
    fullCost H U V W .mixed ≤ B^8 * sliceCost H U V W .mixed := by
  let M := max U W
  have hb : 1 ≤ B := by linarith
  have hm : 1 ≤ M := hu.trans (le_max_left _ _)
  have hR := inflated hB (by positivity) h₁
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*M) := by
    have hU : U ≤ M := le_max_left _ _
    have hW : W ≤ M := le_max_right _ _
    have hx : U*V*W ≤ B*H*M := mul_le_mul h₁ hW (by positivity) (by positivity)
    have h : 2+B ≤ B^2 := by nlinarith
    linarith only [hx,mul_le_mul_of_nonneg_left (add_le_add hU hW) (show 0 ≤ H by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ H*M by positivity)]
  calc
    _ ≤ U*(B^2*H)*(B^2*(H*M))*V*W*V := by
      simp only [fullCost]
      gcongr
    _ = B^4 * sliceCost H U V W .mixed := by simp only [sliceCost,M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide))
      (by simp only [sliceCost]; positivity)

private theorem chain_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : H ≤ V*W) :
    fullCost H U V W .chain ≤ B^8 * sliceCost H U V W .chain := by
  have hb : 1 ≤ B := by linarith
  have hR : H+U*V ≤ 2*(U*V) := by linarith only [h₁]
  have hS : H*(U+W)+U*V*W ≤ 3*(U*V*W) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ W),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ U)]
  have hE : H+V*W ≤ 2*(V*W) := by linarith only [h₂]
  calc
    _ ≤ U*(2*(U*V))*(3*(U*V*W))*(2*(V*W))*W := by simp only [fullCost]; gcongr
    _ = 12 * sliceCost H U V W .chain := by simp only [sliceCost]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((by norm_num : (12:ℝ) ≤ 8^8).trans (pow_le_pow_left₀ (by norm_num) hB _))
      (by simp only [sliceCost]; positivity)

private theorem linear_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : V*W ≤ B*H) :
    fullCost H U V W .linear ≤ B^8 * sliceCost H U V W .linear := by
  have hb : 1 ≤ B := by linarith
  have hR : H+U*V ≤ 2*(U*V) := by linarith only [h₁]
  have hE := inflated hB (by positivity) h₂
  have hF : W ≤ B*(H/V) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact h₂
  have hu' : U*V*W ≤ B*(H*U) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U by positivity)]
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*U) := by
    rw [mul_add,add_comm (H*U)]
    exact inflated3 hB (by positivity)
      ((mul_le_mul_of_nonneg_right h₁ (show 0 ≤ W by positivity)).trans hu') hu'
  calc
    _ ≤ U*(2*(U*V))*(B^2*(H*U))*(B^2*H)*(B*(H/V)) := by simp only [fullCost]; gcongr
    _ = 2*B^5 * sliceCost H U V W .linear := by simp only [sliceCost];ring
    _ ≤ _ := by
      have h : 2 ≤ B^3 := (by linarith : 2 ≤ B).trans (le_self_pow₀ hb (by decide))
      have h' : 2*B^5 ≤ B^8 := by
        rw [show 8 = 3+5 by decide,pow_add]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      exact mul_le_mul_of_nonneg_right h' (by simp only [sliceCost]; positivity)

private theorem swap_full (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) (h₂ : H ≤ V*W) :
    fullCost H U V W .swapMixed ≤ B^8 * sliceCost H U V W .swapMixed := by
  have hb : 1 ≤ B := by linarith
  have hE : H+V*W ≤ 2*(V*W) := by linarith only [h₂]
  have hw' : U*V*W ≤ B*(H*W) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ W by positivity)]
  have hS : H*(U+W)+U*V*W ≤ B^2*(H*W) := by
    rw [mul_add]
    apply inflated3 hB (by positivity) _ hw'
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U by positivity),hw']
  calc
    _ ≤ U*(B^2*(H*W))*V*(2*(V*W))*W*U := by simp only [fullCost]; gcongr
    _ = 2*B^2 * sliceCost H U V W .swapMixed := by simp only [sliceCost];ring
    _ ≤ _ := by
      have h : 2 ≤ B^6 := (by linarith : 2 ≤ B).trans (le_self_pow₀ hb (by decide))
      have h' : 2*B^2 ≤ B^8 := by
        rw [show 8 = 6+2 by decide,pow_add]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      exact mul_le_mul_of_nonneg_right h' (by simp only [sliceCost]; positivity)

theorem full_le (hB : 8 ≤ B) (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hL : 1 ≤ L) (ha : L ≤ A) (hz : L ≤ Z) (ha' : A ≤ B) (_hz' : Z ≤ B)
    {r : Regime} (hr : Allowed L A Z T H U V W t r) :
    fullCost H U V W r ≤ B^8 * sliceCost H U V W r := by
  have h1 := (le_mul_of_one_le_left (show 0 ≤ H by positivity) hL)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ H by positivity)
  have h3 := mul_le_mul_of_nonneg_right hz (show 0 ≤ H by positivity)
  have h4 := mul_le_mul_of_nonneg_right ha' (show 0 ≤ H by positivity)
  have h6 := h2.trans h4
  cases r <;> simp only [Allowed] at hr
  · exact mixed_full hB hh hu hv hw (hr.1.trans h4)
  · exact linear_full hB hh hu hv hw (h1.trans (h2.trans hr.1)) (hr.2.le.trans h6)
  · exact chain_full hB hh hu hv hw (h1.trans hr.1) (h1.trans hr.2)
  · exact swap_full hB hh hu hv hw (hr.2.1.le.trans h6) (h1.trans (h3.trans hr.1))
  · exact swap_full hB hh hu hv hw (hr.2.1.le.trans h6) (h1.trans (h3.trans hr.1))

#print axioms inflated
#print axioms inflated3
#print axioms mixed_full
#print axioms linear_full
#print axioms chain_full
#print axioms swap_full
#print axioms full_le

end PaperII.SYChart
end

/-! Allow a unit level discrepancy. Translate on the right to the
exact slice before rounding, retaining the induced error in b or c. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

variable {A R S D E F q : ℝ} {x : Gp}

theorem shift_level {j : Fin 6}
    (ha : 1 ≤ A) (hd : 1 ≤ D) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E)
    (hj : j = 1 ∨ j = 3 ∨ j = 4) (h : Rect A R S D E F x)
    (he : |x j-q| ≤ 1) :
    ∃ y u : Gp, Rect (2*A) (2*R) (2*S) (2*D) (2*E) (2*F) y ∧
      y j = q ∧ x = originalUpperAffineComp y u ∧ ‖u‖ ≤ 1 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have grow {s r : ℝ} (h : |s| ≤ r) := h.trans (le_mul_of_one_le_left
    ((abs_nonneg _).trans h) (by norm_num : (1:ℝ) ≤ 2))
  have level {s r : ℝ} (h : |s| ≤ r) (hr : 1 ≤ r) (h' : |s-q| ≤ 1) : |q| ≤ 2*r := by
    rw [show q = s-(s-q) by ring]
    exact (abs_sub _ _).trans (by linarith only [h,h',hr])
  rcases hj with rfl|rfl|rfl
  · refine ⟨![x 0,q,x 2,x 3,x 4,x 5],![0,x 1-q,0,0,0,0],
      ⟨grow a,level b (ha.trans har) he,grow c,grow d,grow e,grow f⟩,rfl,?_,?_⟩
    · ext i
      fin_cases i <;> simp [originalUpperAffineComp]
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs,he]
  · refine ⟨![x 0,x 1-x 0*(x 3-q),x 2,q,x 4,x 5],![0,0,0,x 3-q,0,0],
      ⟨grow a,correction b a he har,grow c,level d hd he,grow e,grow f⟩,rfl,?_,?_⟩
    · ext i
      fin_cases i <;> simp [originalUpperAffineComp]
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs,he]
  · refine ⟨![x 0,x 1,x 2-x 0*(x 4-q),x 3,q,x 5],![0,0,0,0,x 4-q,0],
      ⟨grow a,grow b,correction c a he (har.trans hrs),grow d,level e (hd.trans hde) he,grow f⟩,
      rfl,?_,?_⟩
    · ext i
      fin_cases i <;> simp [originalUpperAffineComp]
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs,he]

theorem thicken {j : Fin 6} {N : Finset Gp}
    (ha : 1 ≤ A) (hd : 1 ≤ D) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E)
    (hj : j = 1 ∨ j = 3 ∨ j = 4)
    (hn : ∀ y, Rect (2*A) (2*R) (2*S) (2*D) (2*E) (2*F) y → y j = q → Near N y)
    (h : Rect A R S D E F x) (he : |x j-q| ≤ 1) : Approx N x := by
  obtain ⟨y,u,hy,hq,hxu,hu⟩ := shift_level ha hd har hrs hde hj h he
  obtain ⟨g,hg,v,hvy,hv⟩ := hn y hy hq
  refine ⟨g,hg,originalUpperAffineComp v u,?_,(prod_bound hv hu).trans (by norm_num)⟩
  rw [hxu,hvy,originalUpperAffineComp_assoc]

#print axioms shift_level
#print axioms thicken

end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

variable {H U V W B : ℝ}

def CommonNet (r : Regime) (q cost : ℝ) (H U V W B : ℝ) :=
  ∃ N : Finset Gp, (N.card : ℝ) ≤ cost ∧
    ∀ x, Inside H U V W B x → |x (cutAxis r)-q| ≤ 1 → Approx N x

theorem full_cover (r : Regime) (q : ℝ)
    (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (hb : 1 ≤ B) :
    CommonNet r q (3888*(2*B)^6*fullCost H U V W r) H U V W B := by
  let A := B*U
  let R := B*(H+U*V)
  let S := B*(H*(U+W)+U*V*W)
  let D := B*V
  let E := B*(H+V*W)
  let F := B*W
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hb hu
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hb hv
  have hf : 1 ≤ F := one_le_mul_of_one_le_of_one_le hb hw
  have har : A ≤ R := mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (by positivity) hv).trans (le_add_of_nonneg_left (by positivity))) (by positivity)
  have hrs : R ≤ S := mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right (by positivity) (by linarith))
    (le_mul_of_one_le_right (by positivity) hw)) (by positivity)
  have hde : D ≤ E := mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (by positivity) hw).trans (le_add_of_nonneg_left (by positivity))) (by positivity)
  have to_rect {x : Gp} (h : Inside H U V W B x) : Rect A R S D E F x :=
    ⟨h.a,h.b,h.c,h.d,h.e,h.f⟩
  have ha' : 1 ≤ 2*A := by linarith
  have hr' : 1 ≤ 2*R := by linarith
  have hs' : 1 ≤ 2*S := by linarith
  have hd' : 1 ≤ 2*D := by linarith
  have he' : 1 ≤ 2*E := by linarith
  have hf' : 1 ≤ 2*F := by linarith
  have scale {s t : ℝ} (h : s ≤ t) := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have thick {j : Fin 6} {N : Finset Gp} (hj : j = 1 ∨ j = 3 ∨ j = 4)
      (hn : ∀ y, Rect (2*A) (2*R) (2*S) (2*D) (2*E) (2*F) y → y j = q → Near N y)
      (x : Gp) (h : Inside H U V W B x) (hx : |x j-q| ≤ 1) : Approx N x :=
    thicken ha hd har hrs hde hj hn (to_rect h) hx
  have hM : CommonNet .mixed q (3888*(2*B)^6*fullCost H U V W .mixed) H U V W B := by
    obtain ⟨N,hN,_,hn⟩ := mesh_e ha' hr' hs' hd' he' hf' (scale har) (scale hrs) q
    refine ⟨N,hN.trans ?_,thick (j:=4) (by simp) hn⟩
    calc
      _ = 1944*(2*B)^6*fullCost H U V W .mixed := by simp only [A,R,S,D,F,fullCost];ring
      _ ≤ _ := by simp only [fullCost]; gcongr;norm_num
  have hL : CommonNet .linear q (3888*(2*B)^6*fullCost H U V W .linear) H U V W B := by
    obtain ⟨N,hN,_,hn⟩ := mesh_d ha' hr' hs' hd' he' hf' (scale har) (scale hrs) (scale hde) q
    refine ⟨N,hN.trans ?_,thick (j:=3) (by simp) hn⟩
    calc
      _ = 3888*(2*B)^5*fullCost H U V W .linear := by simp only [A,R,S,E,F,fullCost];ring
      _ ≤ _ := by
        have hh' : 1 ≤ 2*B := by linarith
        simp only [fullCost]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hh' (by decide)) (by positivity)) (by positivity)
  have hS : CommonNet .swapMixed q (3888*(2*B)^6*fullCost H U V W .swapMixed) H U V W B := by
    obtain ⟨N,hN,_,hn⟩ := mesh_b ha' hr' hs' hd' he' hf' (scale har) (scale hrs) (scale hde) q
    refine ⟨N,hN.trans ?_,thick (j:=1) (by simp) hn⟩
    calc
      _ = 1944*(2*B)^6*fullCost H U V W .swapMixed := by simp only [A,S,D,E,F,fullCost];ring
      _ ≤ _ := by simp only [fullCost]; gcongr; norm_num
  cases r
  · exact hM
  · exact hL
  · exact hL
  · exact hS
  · exact hS

#print axioms full_cover

end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

variable {P K C H U V W B L A Z T t β : ℝ}

theorem net_loss (hB : 8 ≤ B) (hc : B^40 ≤ C) :
    3888*(2*B)^6*B^8 ≤ C := by
  have hb : 1 ≤ B := by linarith
  calc
    _ = (3888*2^6)*B^14 := by ring
    _ ≤ B^6*B^14 := mul_le_mul_of_nonneg_right
      ((by norm_num : (3888:ℝ)*2^6 ≤ 8^6).trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ hb (by decide : 6+14 ≤ 40)).trans hc

theorem frame_cover {G z : ℝ} {m : ℕ} {Y : Set (CoefficientSpace 6)}
    (hB : 8 ≤ B) (hb : B ≤ P^z) (hC : B^40 ≤ C) (hG : 0 < G)
    (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hL : 1 ≤ L) (ha : L ≤ A) (hz : L ≤ Z) (ha' : A ≤ B) (hz' : Z ≤ B)
    {r : Regime} (hr : Allowed L A Z T H U V W t r)
    (hf : Frames m P K β C G H U V W B (cutAxis r) Y) :
    SFChart.SampleCover m P K z β C G (sliceCost H U V W r) 1 Y := by
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ C := (one_le_pow₀ h1).trans hC
  have hN : 0 ≤ sliceCost H U V W r := by cases r <;> simp only [sliceCost] <;> positivity
  obtain ⟨levels,hl⟩ := hf
  choose S hs hs' using fun i => full_cover r (levels i) hh hu hv hw h1
  refine ⟨hG,hN,zero_le_one,{0},⌊C*sliceCost H U V W r⌋₊,fun _ => S,
    ?_,Nat.floor_le (by positivity),?_,?_⟩
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using h2
  · intro _ i
    apply Nat.le_floor
    refine (hs i).trans ?_
    calc
      _ ≤ 3888*(2*B)^6 * (B^8 * sliceCost H U V W r) := mul_le_mul_of_nonneg_left
        (full_le hB hh hu hv hw hL ha hz ha' hz' hr) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (net_loss hB hC) hN
  intro J hJ
  obtain ⟨h,hwin,halt,h0,hbox⟩ := hl J hJ
  refine ⟨0,Finset.mem_singleton_self _,h,hwin,⟨h0.trans hb,?_⟩,halt⟩
  intro i
  obtain ⟨a,b⟩ := hbox i
  obtain ⟨g,hg,u,hgu,hu'⟩ := hs' i _ a b
  exact ⟨g,hg,u,hgu,hu'.trans ((by linarith : 4 ≤ B).trans hb)⟩

theorem price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {P K C H U V W B L A Z T t : ℝ} {Y : Set (CoefficientSpace 6)} (r : Regime),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C →
    1 ≤ H → 1 ≤ U → 1 ≤ V → 1 ≤ W → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B →
    1 ≤ T → Allowed L A Z T H U V W t r →
    Frames (additional r) P K β C (gain H U V W t r) H U V W B (cutAxis r) Y →
    coefficientMeasure 6 Y ≤ ENNReal.ofReal
      (P^E*C^6 * ((gain H U V W t r)⁻¹ * (sliceCost H U V W r)^additional r)) := by
  obtain ⟨E,hE,he⟩ := SAChart.common_law f n β
  refine ⟨E,hE,?_⟩
  intro P K C H U V W B L A Z T t Y r hP hK hk hB hb hC hh hu hv hw hL ha hz ha' hz' hT hr hf
  have ht : B ≤ P^(n:ℝ) := by rw [Real.rpow_natCast]; exact hb
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ C := (one_le_pow₀ h1).trans hC
  have hG : 0 < gain H U V W t r := by
    cases r <;> simp only [gain] <;> try positivity
    have ht' := pos_of_mul_pos_left (zero_lt_one.trans (lt_of_le_of_lt hT hr.2.2)) (show 0 ≤ W by positivity)
    positivity
  have h := frame_cover hB ht hC hG hh hu hv hw hL ha hz ha' hz' hr hf
  have hm : additional r = 2 ∨ additional r = 3 := by cases r <;> simp [additional]
  simpa only [mul_one] using SFChart.sample_volume (by omega) (he _ hm) hP hK hk h2 h

#print axioms net_loss
#print axioms frame_cover
#print axioms price

end PaperII.SYChart
end


noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart


theorem grouped_price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {σ : Type} [Fintype σ],
    ∀ {ι : Type} {P K C H B L A Z T : ℝ}
    (r : ι → σ) (U V W t : ι → ℝ) (Y : ι → Set (CoefficientSpace 6)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B → 1 ≤ T →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, U i*V i < L*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H)) →
    (∀ i, let q := select L A Z T H (U i) (V i) (W i) (t i)
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) (t i) q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z T H r U V W t) (tag L A Z T H r U V W t i))) →
    coefficientMeasure 6 (⋃ i, Y i) ≤ ENNReal.ofReal
      ((Fintype.card σ : ℝ) * (5 * (logFactor B L H)^4) *
        (P^E*C^6 * ((max A Z)^9 * (H^148)⁻¹))) := by
  obtain ⟨E,hE,he⟩ := price f β n
  refine ⟨E,hE,?_⟩
  intro σ _ ι P K C H B L A Z T r U V W t Y hP hK hk hB hb hC hh hL ha hz ha' hz' hT hu hv hw ht hf
  apply slice_volume r U V W t Y hh hL ha hz hT (by linarith : 1 ≤ B) (by positivity : 0 ≤ P^E*C^6)
    hu hv hw ht
  intro i
  exact he _ hP hK hk hB hb hC hh (hu i).1 (hv i).1 (hw i).1
    hL ha hz ha' hz' hT (select_allowed hh ha hz T _ _ _ _) (hf i)

#print axioms grouped_price

end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

open PaperII.Quartic (lg budget lg_one budget_ge)

theorem physical_loss (E N : ℝ) (n c e : ℕ) :
    ∃ s : ℕ, ∀ {P H d B L A Z C : ℝ}, 2 ≤ P → 0 < d → d ≤ 1 →
      1 ≤ H → H ≤ P^e/d → 1 ≤ B → B ≤ P^n → 1 ≤ L → L ≤ A → A ≤ B →
      Z ≤ B → 0 ≤ C → C ≤ P^c →
      N * (5 * (logFactor B L H)^4) *
        (P^E*C^6 * ((max A Z)^9 * (H^148)⁻¹)) ≤
      (budget P d)^s * H^(-(148:ℝ)) := by
  obtain ⟨b,hb⟩ := log_bound n e
  obtain ⟨x,hx⟩ := pow_unbounded_of_one_lt (N*5) (by norm_num : (1:ℝ) < 2)
  obtain ⟨y,hy⟩ := exists_nat_ge E
  refine ⟨(x+b*4)+(y+c*6+n*9),?_⟩
  intro P H d B L A Z C hP hd hd' hh hH hB hb' hL ha ha' hz' hC hc
  have hp : 1 ≤ P := by linarith
  have hq := budget_ge hP hd hd'
  have hQ := hp.trans hq
  have hx' := hx.le.trans (pow_le_pow_left₀ (by norm_num) (hP.trans hq) _)
  have hy' := (Real.rpow_le_rpow_of_exponent_le hp hy).trans
    ((Real.rpow_natCast P y).le.trans (pow_le_pow_left₀ (by linarith) hq _))
  have hc' := hc.trans (pow_le_pow_left₀ (by linarith) hq _)
  have hz := (max_le ha' hz').trans (hb'.trans (pow_le_pow_left₀ (by linarith) hq _))
  have hA : 0 ≤ max A Z := zero_le_one.trans (hL.trans (ha.trans (le_max_left _ _)))
  obtain ⟨h0,hle⟩ := hb hP hd hd' hh hH hB hb' hL (ha.trans ha')
  rw [← mul_assoc N,Real.rpow_neg (by linarith),show H^(148:ℝ) = H^(148:ℕ) by norm_cast]
  calc
    _ ≤ (budget P d)^x * ((budget P d)^b)^4 *
        ((budget P d)^y * ((budget P d)^c)^6 * (((budget P d)^n)^9 * (H^148)⁻¹)) := by gcongr
    _ = _ := by rw [pow_add,pow_add,pow_add,pow_add,pow_mul (budget P d) b,pow_mul (budget P d) c,pow_mul (budget P d) n];ring

#print axioms physical_loss

end PaperII.SYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open scoped Classical ENNReal
namespace PaperII.SYChart

open PaperII.Quartic (budget)

theorem grouped_budget (σ : Type) [Fintype σ] (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ,
    ∀ {ι : Type} {P K C H B L A Z T d : ℝ}
    (r : ι → σ) (U V W t : ι → ℝ) (Y : ι → Set (CoefficientSpace 6)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C → C ≤ P^c →
    0 < d → d ≤ 1 → H ≤ P^e/d →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B → 1 ≤ T →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, U i*V i < L*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H)) →
    (∀ i, let q := select L A Z T H (U i) (V i) (W i) (t i)
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) (t i) q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z T H r U V W t) (tag L A Z T H r U V W t i))) →
    coefficientMeasure 6 (⋃ i, Y i) ≤ ENNReal.ofReal ((budget P d)^s * H^(-(148:ℝ))) := by
  obtain ⟨E,_,h⟩ := grouped_price f β n
  obtain ⟨s,hs⟩ := physical_loss E (↑(Fintype.card σ)) n c e
  refine ⟨s,?_⟩
  intro ι P K C H B L A Z T d r U V W t Y hP hK hk hB hb hC hc hd hd' hH hh hL ha hz ha' hz' hT hu hv hw ht hf
  have hp := h r U V W t Y hP hK hk hB hb hC hh hL ha hz ha' hz' hT hu hv hw ht hf
  exact hp.trans (ENNReal.ofReal_le_ofReal (hs hP hd hd' hh hH (by linarith) hb hL ha ha' hz'
    ((pow_nonneg (by linarith) _).trans hC) hc))

theorem ordinary_budget (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ,
    ∀ {ι : Type} {P K C H B L A Z d : ℝ}
    (r : ι → Bool × Bool) (U V W : ι → ℝ) (Y : ι → Set (CoefficientSpace 6)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C → C ≤ P^c →
    0 < d → d ≤ 1 → H ≤ P^e/d →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, let q := select L A Z 1 H (U i) (V i) (W i) 0
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) 0 q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z 1 H r U V W (fun _ => 0)) (tag L A Z 1 H r U V W (fun _ => 0) i))) →
    coefficientMeasure 6 (⋃ i, Y i) ≤ ENNReal.ofReal ((budget P d)^s * H^(-(148:ℝ))) := by
  obtain ⟨s,h⟩ := grouped_budget (Bool × Bool) f β n c e
  refine ⟨s,?_⟩
  intro ι P K C H B L A Z d r U V W Y hP hK hk hB hb hC hc hd hd' hH hh hL ha hz ha' hz' hu hv hw hf
  refine h r U V W (fun _ => 0) Y hP hK hk hB hb hC hc hd hd' hH hh hL ha hz ha' hz' (le_refl 1)
    hu hv hw ?_ hf
  intro i _ _
  have h1 := (hu i).1
  have h2 := (hv i).1
  positivity

#print axioms grouped_budget
#print axioms ordinary_budget

end PaperII.SYChart
end


/-! II1368–1405. The full cubic and mixed branches use the same
lower determinant price for the last summation. Keep the choice of
branch among the two signs so that the levels remain common. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.SYChart.Swap

def PhysicalSamples (P K β D H R V W M : ℝ) (J : CoefficientSpace 6) (level : ℝ) : Prop :=
  ∃ h : Tuple 3, Window K J h ∧ Alternative 6 P (H^173*W^9/D) β h ∧ h 0 = 0 ∧
    ∀ i : Fin 3, Inside H R V W M (h i.succ) ∧
      |h i.succ 1-level*((i.val:ℝ)+1)| ≤ 1/2

variable {P K β D H R V W M B C level R' V' W' : ℝ} {J : CoefficientSpace 6}

theorem lower_price {p q : ℝ} {h : Tuple 3} (hp : p ≤ q) (hh : Alternative 6 P q β h) :
    Alternative 6 P p β h := by
  rcases hh with ⟨r,hr⟩|⟨h',⟨r,hr⟩,hc⟩
  · exact Or.inl ⟨r,hp.trans hr⟩
  · exact Or.inr ⟨h',⟨r,hp.trans hr⟩,hc⟩

theorem doubled {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : index (2*u) = index (2*v)) : u ≤ 2*v ∧ 2*v ≤ 4*u := by
  have hx : 1 ≤ 2*u := by linarith
  have hy : 1 ≤ 2*v := by linarith
  exact ⟨by linarith only [twice hx hy he],by linarith only [twice hy hx he.symm]⟩

theorem PhysicalSamples.retarget (hs : PhysicalSamples P K β D H R V W M J level)
    (hD : 0 < D) (hC : 4^9*D ≤ C) (hH : 1 ≤ H) (hM : 0 ≤ M) (hB : M ≤ B)
    (hR : 1 ≤ R) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hR' : 1 ≤ R') (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (hr : index (2*R) = index (2*R')) (hv : index (2*V) = index (2*V'))
    (hw : index (2*W) = index (2*W')) :
    PhysicalSamples P K β C H (2*R') (2*V') (2*W') B J level := by
  obtain ⟨h,hwin,halt,h0,hbox⟩ := hs
  have hu := (doubled hR hR' hr).1
  have hh := (doubled hV hV' hv).1
  obtain ⟨hz,hw'⟩ := doubled hW hW' hw
  refine ⟨h,hwin,lower_price ?_ halt,h0,?_⟩
  · have hc : 0 < C := lt_of_lt_of_le (by positivity) hC
    rw [div_le_div_iff₀ hc hD]
    calc
      _ ≤ H^173*(4*W)^9*D := by gcongr
      _ = H^173*W^9*(4^9*D) := by ring
      _ ≤ _ := by gcongr
  have hb : 0 ≤ B := hM.trans hB
  intro i
  obtain ⟨⟨a,b,c,d,e,f⟩,he⟩ := hbox i
  exact ⟨⟨a.trans (by gcongr),b.trans (by gcongr),c.trans (by gcongr),
    d.trans (by gcongr),e.trans (by gcongr),f.trans (by gcongr)⟩,he⟩

#print axioms lower_price
#print axioms doubled
#print axioms PhysicalSamples.retarget

end PaperII.SYChart.Swap
end

/-! The selector here prices both branches by the mixed lower bound.
The actual model is retained in the auxiliary tag for the level. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.SYChart.Swap

variable {P K β D H R V W M B C : ℝ}

theorem doubled_width (hB : 8 ≤ B) (hH : 1 ≤ H) (h : 1 ≤ R ∧ R ≤ B*H) :
    1 ≤ 2*R ∧ 2*R ≤ B^100*H := by
  have hp : 1 ≤ B := by linarith
  have hb : 2*B ≤ B^2 := by nlinarith
  exact ⟨by linarith [h.1],calc
    _ ≤ 2*(B*H) := mul_le_mul_of_nonneg_left h.2 (by norm_num)
    _ = 2*B*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (pow_le_pow_right₀ hp (by norm_num)))
      (by positivity)⟩

theorem doubled_select (hB : 8 ≤ B) (hH : 1 ≤ H) (hrv : R*V ≤ B*H)
    (hvw : B^9 ≤ V*W/H) :
    select (B^2) (B^2) (B^2) 1 H (2*R) (2*V) (2*W) 0 = .swapMixed := by
  have hp : 1 ≤ B := by linarith
  have hlt : 2*R*(2*V) < B^2*H := by
    have hh : 4*B < B^2 := by nlinarith
    linarith only [hrv,mul_lt_mul_of_pos_right hh (by positivity : 0 < H)]
  have hle : B^2*H ≤ 2*V*(2*W) := by
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp
      (by norm_num : 2 ≤ (9:ℕ))) (by positivity : 0 ≤ H)
    linarith only [hu,(le_div_iff₀ (by positivity : 0 < H)).mp hvw,
      show 0 ≤ B^2*H by positivity]
  simp [select,not_le.mpr hlt,hle]

theorem physical_frames {ι : Type} (J : ι → CoefficientSpace 6)
    (r : ι → Bool × Bool) (R V W : ι → ℝ) (levels : Bool × Bool → ℝ)
    (hB : 8 ≤ B) (hH : 1 ≤ H) (hD : 0 < D) (hC : 4^9*D ≤ C)
    (hM : 0 ≤ M) (hm : M ≤ B^100)
    (hu : ∀ i, 1 ≤ R i) (hv : ∀ i, 1 ≤ V i) (hw : ∀ i, 1 ≤ W i)
    (hrv : ∀ i, R i*V i ≤ B*H) (hvw : ∀ i, B^9 ≤ V i*W i/H)
    (hs : ∀ i, PhysicalSamples P K β D H (R i) (V i) (W i) M (J i) (levels (r i))) (i : ι) :
    let U := fun i => 2*R i
    let V' := fun i => 2*V i
    let W' := fun i => 2*W i
    let q := select (B^2) (B^2) (B^2) 1 H (U i) (V' i) (W' i) 0
    let f := tag (B^2) (B^2) (B^2) 1 H r U V' W' (fun _ => 0)
    Frames (additional q) P K β C (gain H (U i) (V' i) (W' i) 0 q)
      H (U i) (V' i) (W' i) (B^100) (cutAxis q)
      (group (fun j => {J j}) f (f i)) := by
  intro U V' W' q f
  have hq : q = .swapMixed := doubled_select hB hH (hrv i) (hvw i)
  rw [hq]
  refine ⟨fun j => levels (r i)*((j.val:ℝ)+1),?_⟩
  rintro phase ⟨k,he,hk⟩
  change phase = J k at hk
  subst phase
  have hr : r k = r i := congrArg Prod.fst he
  have keyeq := congrArg Prod.snd he
  have h1 : index (2*R k) = index (2*R i) := congrArg (fun v => v.2.1) keyeq
  have h2 : index (2*V k) = index (2*V i) := congrArg (fun v => v.2.2.1) keyeq
  have h3 : index (2*W k) = index (2*W i) := congrArg (fun v => v.2.2.2.1) keyeq
  obtain ⟨h,hwin,halt,hzero,hbox⟩ := (hs k).retarget hD hC hH hM hm
    (hu k) (hv k) (hw k) (hu i) (hv i) (hw i) h1 h2 h3
  refine ⟨h,hwin,halt,?_,?_⟩
  · rw [hzero,norm_zero];positivity
  intro j
  rw [hr] at hbox
  exact ⟨(hbox j).1,(hbox j).2.trans (by norm_num)⟩

#print axioms doubled_width
#print axioms doubled_select
#print axioms physical_frames

end PaperII.SYChart.Swap
end

/-! The same two signs and the three dyadic widths fix the four
samples' common level windows. Sum over the occupied groups. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SAChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.SYChart.Swap

theorem physical_budget (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ, ∀ {P K B D H M d : ℝ} (levels : Bool × Bool → ℝ)
      (Y : Set (CoefficientSpace 6)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → 0 < D → D ≤ P^c →
    0 ≤ M → M ≤ B^100 → 0 < d → d ≤ 1 → H ≤ P^e/d → 1 ≤ H →
    (∀ J ∈ Y, ∃ R V W, (1 ≤ R ∧ R ≤ B*H) ∧ (1 ≤ V ∧ V ≤ B*H) ∧
      (1 ≤ W ∧ W ≤ B*H) ∧ R*V ≤ B*H ∧ B^9 ≤ V*W/H ∧
      ∃ signs, PhysicalSamples P K β D H R V W M J (levels signs)) →
    coefficientMeasure 6 Y ≤ ENNReal.ofReal ((PaperII.Quartic.budget P d)^s * H^(-(148:ℝ))) := by
  let u := n*100
  let v := u*40+c+18
  obtain ⟨s,hs⟩ := ordinary_budget f β u v e
  refine ⟨s,?_⟩
  intro P K B D H M d levels Y hP hK hk hB hb hD hd hM hm hd₀ hd₁ hmax hH hw
  have hbp : 1 ≤ B := by linarith
  have hpp : 1 ≤ P := by linarith
  have h8 : 8 ≤ B^100 := hB.trans (le_self_pow₀ hbp (by norm_num))
  have h100 : B^100 ≤ P^u := by
    rw [show u = n*100 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by linarith) hb _
  have hC : (B^100)^40 ≤ P^v := by
    refine (pow_le_pow_left₀ (by positivity) h100 _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hpp (by unfold v; omega)
  have hC' : 4^9*D ≤ P^v := by
    calc
      _ ≤ P^18*P^c := mul_le_mul
        ((by norm_num : (4:ℝ)^9 ≤ 2^18).trans (pow_le_pow_left₀ (by norm_num) hP _))
        hd hD.le (by positivity)
      _ ≤ _ := by rw [← pow_add];exact pow_le_pow_right₀ hpp (by unfold v;omega)
  choose R V W h using fun i : ↥Y => hw i.1 i.2
  choose signs hz using fun i => (h i).2.2.2.2.2
  have hR := fun i => (h i).1
  have hV := fun i => (h i).2.1
  have hW := fun i => (h i).2.2.1
  have hL : 1 ≤ B^2 := one_le_pow₀ hbp
  have hA : B^2 ≤ B^100 := pow_le_pow_right₀ hbp (by norm_num)
  have hsub : Y ⊆ ⋃ i : ↥Y, ({i.val} : Set (CoefficientSpace 6)) :=
    fun J hJ => Set.mem_iUnion.mpr ⟨⟨J,hJ⟩,rfl⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  exact hs signs (fun i => 2*R i) (fun i => 2*V i) (fun i => 2*W i) (fun i => {i.val})
    hP hK hk h8 h100 hC le_rfl hd₀ hd₁ hmax hH hL le_rfl le_rfl hA hA
    (fun i => doubled_width hB hH (hR i)) (fun i => doubled_width hB hH (hV i))
    (fun i => doubled_width hB hH (hW i))
    (physical_frames Subtype.val signs R V W levels hB hH hD hC' hM hm
      (fun i => (hR i).1) (fun i => (hV i).1) (fun i => (hW i).1)
      (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2.1) hz)

#print axioms physical_budget

end PaperII.SYChart.Swap
end
