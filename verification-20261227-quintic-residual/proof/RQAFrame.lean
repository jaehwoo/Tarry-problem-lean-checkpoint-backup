import DMotion
import RQASlot
import RQFBody
import RQTFrame

/-! I1585–1588. Move by the inverse frame and base at the correction. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (left_deriv)
namespace PaperII.RAChart

def shearFrame (β τ : ℝ) : Gp := ![0,0,0,-β,-τ,0]

def move (x : Gp) (β τ : ℝ) := originalUpperAffineComp x (shearFrame β τ)

def based (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :=
  originalUpperRelativeFrame (move (x 0) (β 0) (τ 0)) (move (x t) (β t) (τ t))

theorem change_bound {β τ B : ℝ} (ht : |β| ≤ B) (he : |τ| ≤ B) :
    ‖shearFrame β τ‖ ≤ B := by
  have hp := (abs_nonneg _).trans ht
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  fin_cases i <;> simp [shearFrame,Real.norm_eq_abs,ht,he,hp]

theorem move_eq (x : Gp) (β τ : ℝ) :
    move x β τ = ![x 0, x 1-x 0*β, x 2-x 0*τ, x 3-β, x 4-τ, x 5] := by
  ext i
  fin_cases i <;> simp [move,shearFrame,originalUpperAffineComp,sub_eq_add_neg]

theorem based_zero (x : ℝ → Gp) (β τ : ℝ → ℝ) : based x β τ 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem recover (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (move (x 0) (β 0) (τ 0)) (based x β τ t))
      (shearFrame (-β t) (-τ t)) = x t := by
  rw [based,relative_comp,move_eq]
  ext i
  fin_cases i <;> simp [shearFrame,originalUpperAffineComp]

theorem level_eq (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :
    based x β τ t 0 = x t 0 - x 0 0 := by
  have h := congrFun (recover x β τ t) 0
  change x 0 0 + 0 + based x β τ t 0 + 0 = x t 0 at h
  linarith only [h]

theorem move_deriv {x : ℝ → Gp} {β τ : ℝ → ℝ} {v : Gp} {dβ dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt β dβ I t) (he : HasDerivWithinAt τ dτ I t)
    (hβ : v 1 = β t * v 0) (hτ : v 2 = τ t * v 0) :
    HasDerivWithinAt (fun y => move (x y) (β y) (τ y))
      (originalUpperBodyVelocity (move (x t) (β t) (τ t))
        ![v 0,0,0,v 3 - dβ,v 4 + β t*v 5 - dτ,v 5]) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [move_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact h 0
  · change HasDerivWithinAt (fun s => x s 1 - x s 0 * β s)
      (0 + x t 0 * (v 3-dβ)) I t
    convert (h 1).sub ((h 0).mul ht) using 1
    change _ = v 1 + x t 0 * v 3 - (v 0 * β t + x t 0 * dβ)
    rw [hβ]; ring
  · change HasDerivWithinAt (fun s => x s 2 - x s 0 * τ s)
      (0 + x t 0*(v 4 + β t*v 5 - dτ) + (x t 1 - x t 0*β t)*v 5) I t
    convert (h 2).sub ((h 0).mul he) using 1
    change _ = v 2 + x t 0 * v 4 + x t 1 * v 5 - (v 0 * τ t + x t 0 * dτ)
    rw [hτ]; ring
  · exact (h 3).sub ht
  · change HasDerivWithinAt (fun s => x s 4 - τ s)
      (v 4 + β t*v 5 - dτ + (x t 3 - β t)*v 5) I t
    convert (h 4).sub he using 1
    change _ = v 4 + x t 3 * v 5 - dτ
    ring
  · exact h 5

theorem based_deriv {x : ℝ → Gp} {β τ : ℝ → ℝ} {v : Gp} {dβ dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt β dβ I t) (he : HasDerivWithinAt τ dτ I t)
    (hβ : v 1 = β t * v 0) (hτ : v 2 = τ t * v 0) :
    HasDerivWithinAt (based x β τ)
      (originalUpperBodyVelocity (based x β τ t)
        ![v 0,0,0,v 3 - dβ,v 4 + β t*v 5 - dτ,v 5]) I t :=
  left_deriv (originalUpperAffineInv (move (x 0) (β 0) (τ 0))) (move_deriv hx ht he hβ hτ)

#print axioms change_bound
#print axioms move_eq
#print axioms based_zero
#print axioms recover
#print axioms level_eq
#print axioms move_deriv
#print axioms based_deriv
end PaperII.RAChart
end

/-! I1585–1589 and II1228–1273. The signed a-clock has speed σδ. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RAChart

variable {K M : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
    {σ δ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem normal_clock (hb : b.1.index = 0) (s : ℝ)
    (hs : s ∈ Ioo ((A.T j i).left t x) ((A.T j i).right t x)) :
    slotRate A j i x s 0 = 1 := by
  obtain ⟨_,han,hvel⟩ := (A.F j).actual_germ i (A.T j i) t x s hs
  rw [bodyRate_eq _ _ _ _ han.differentiableAt.hasDerivAt] at hvel
  have hv : originalAffineBodyCoordinates (sheetPath A j i x s) (deriv (sheetPath A j i x) s)
      b.1.index = ((A.F j).arc i (A.T j i) t).v (x,s) := hvel
  rw [hb] at hv
  rw [slotRate,sheet_rate A j i t x s hs,hv,div_self (((A.F j).arc i (A.T j i) t).nz x s hs)]

def aRate (u du : Gp) : Gp := ![1,0,0,u 3 - du 1,u 4 + u 1*u 5 - du 2,u 5]

def aPath (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 5)
    (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) :=
  based (fun y => f (δ*y)) (fun y => slotRate A j i x (ψ (δ*y)) 1)
    (fun y => slotRate A j i x (ψ (δ*y)) 2)

theorem scaled_body (h : ScaledSlot A j i t x z I σ δ f ψ) (hb : b.1.index = 0)
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    let s := ψ (δ*y)
    let g := aPath A j i x f ψ δ
    HasDerivWithinAt g (originalUpperBodyVelocity (g y)
      ((σ*δ) • aRate (slotRate A j i x s) (firstRate A j i x s))) (Icc 0 4) y := by
  intro s g
  let u := slotRate A j i x s
  let du := firstRate A j i x s
  let v : Gp := fun l => σ*δ * u l
  have hu : u 0 = 1 := normal_clock hb _ (h.gap (h.member y hy))
  have hv (l : Fin 6) : v l = u l * v 0 := by simp only [v,hu,mul_one]; ring
  have hs (l : Fin 6) : HasDerivWithinAt (fun a => slotRate A j i x (ψ (δ*a)) l)
      (σ*δ*du l) (Icc 0 4) y := h.observed_step y hy (.inl l) 0
  have hx : HasDerivWithinAt (fun a => f (δ*a)) (originalUpperBodyVelocity (f (δ*y)) v)
      (Icc 0 4) y := h.body y hy
  have hd := based_deriv hx (hs 1) (hs 2) (hv 1) (hv 2)
  have he : ![v 0,0,0,v 3-σ*δ*du 1,v 4+u 1*v 5-σ*δ*du 2,v 5] =
      (σ*δ) • aRate u du := by
    ext l
    fin_cases l <;> simp [v,hu,aRate] <;> ring
  change HasDerivWithinAt g (originalUpperBodyVelocity (g y) ((σ*δ) • aRate u du)) (Icc 0 4) y
  rw [← he]
  exact hd

theorem aPath_level {J : CoefficientSpace 5} {H : ℝ}
    (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 5)
    (h : ATrace K H J σ f) (hδ : 0 < δ) (hl : δ*4 ≤ H/2)
    (ψ : ℝ → ℝ) (y : ℝ) (hy : y ∈ Icc 0 4) :
    aPath A j i x f ψ δ y 0 = σ*δ*y := by
  have hH : 0 ≤ H := by linarith
  have hm : δ*y ∈ Icc 0 (H/2) :=
    ⟨mul_nonneg hδ.le hy.1,(mul_le_mul_of_nonneg_left hy.2 hδ.le).trans hl⟩
  rw [aPath,level_eq,h.level _ hm,mul_zero,h.u_level hH,sub_zero,mul_assoc]

#print axioms normal_clock
#print axioms scaled_body
#print axioms aPath_level
end PaperII.RAChart
end

/-! The three varying body rates in the order D, Ty, Tz. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
namespace PaperII.RAChart

structure RefRates where
  d : ℝ
  e : ℝ
  f : ℝ

def RefRates.u (p : RefRates) (H : ℝ) := H * |p.d|
def RefRates.w (p : RefRates) (H : ℝ) := H * |p.f|
def RefRates.U (p : RefRates) (H : ℝ) := max 1 (p.u H)
def RefRates.W (p : RefRates) (H : ℝ) := max 1 (p.w H)
def Valid (B : ℝ) (p : RefRates) :=
  |p.d| ≤ B ∧ |p.e| ≤ B ∧ |p.f| ≤ B ∧ 1 ≤ B * |p.e|

def Portion (p : RefRates) (f : ℝ → Gp) (s w B ε : ℝ) : Prop :=
  ∃ (g : ℝ → Gp) (d e a : ℝ → ℝ) (l : Gp),
    g 0 = 0 ∧ ‖l‖ ≤ B ∧
    ∀ t ∈ Set.Icc (0:ℝ) 4,
      HasDerivWithinAt g (originalUpperBodyVelocity (g t) ![w,0,0,w*d t,w*e t,w*a t])
        (Set.Icc (0:ℝ) 4) t ∧
      Rel ε (d t) p.d ∧ Rel ε (e t) p.e ∧ Rel ε (a t) p.f ∧
      g t 0 = w*t ∧ ∃ u : Gp, ‖u‖ ≤ B ∧
        f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u

def PathInput (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 5) : Prop :=
  ∃ f : ℝ → Gp, ATrace K H J σ f ∧
    ∀ s : ℝ, 0 < s → s*4 ≤ H/2 → 8*s*B^2 ≤ B⁻¹*H →
      Portion p f s (σ*s) B B⁻¹
end PaperII.RAChart
end
