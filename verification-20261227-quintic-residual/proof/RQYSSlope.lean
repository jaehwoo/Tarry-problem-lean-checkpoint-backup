import RQAYBody
import RQYSRoster

/-! I1608–1614. The ordinary e coordinate has the dγ correction. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.RYChart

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
end PaperII.RYChart
end

/-! I1631–1635. Rows are homogeneous affine rows. For any starting row
the map at time t is right multiplication by S(r₀) P G(t) P S(-r(t)),
with P the exchange of x,y. The two diagonal entries have opposite signs. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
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
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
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
end PaperII.RYChart.Swap
end
