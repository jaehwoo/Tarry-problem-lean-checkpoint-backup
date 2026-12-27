import AYPrimitive

/-! I1631–1635. Rows are homogeneous affine rows. For any starting row
the map at time t is right multiplication by S(r₀) P G(t) P S(-r(t)),
with P the exchange of x,y. The two diagonal entries have opposite signs. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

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
end PaperII.YChart.Swap

