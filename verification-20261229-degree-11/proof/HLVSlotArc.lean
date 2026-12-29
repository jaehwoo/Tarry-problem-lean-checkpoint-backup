import HLVSlotTrace
import DSlotClock

/-! The d-coordinate in the original label agrees with the signed clock.
A single choice of correction and prepared gap gives every window. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop

namespace PaperII.LVChart

variable {r B : ℕ} {K M U : ℝ} {b : Five 11} (F : Family b K M r B U)
    (i : F.Target) (x : Base 11) (j : Fin 6) (h : Fin ((F.A i).F j).C.count)
    (t : Fin (((F.A i).T j h).n+1))

theorem d_clock_deriv (hb : b.1.index = 3) :
    let arc := ((F.A i).F j).arc h ((F.A i).T j h) t
    ∀ s ∈ Ioo (arc.a x) (arc.b x),
      HasDerivAt (fun y => path ((F.A i).F j) h x y 3) (arc.v (x,s)) s := by
  intro arc s hs
  let C := (F.A i).F j
  let T := (F.A i).T j h
  let g := path C h x
  have hd := (diff_path C h T t x hs).hasDerivAt
  have hv : arc.v (x,s) = originalAffineBodyCoordinates (g s) (deriv g s) b.1.index :=
    bodyClock_on_arc b.1 (sheetValue C.C h) _
      (show (x,s) ∈ arcDomain (T.left t) (T.right t) from hs)
  rw [hv,hb]
  exact hasDerivAt_pi.mp hd 3

theorem trace_of_sampled (z u : Gp) (e m : ℕ) (p w : ℝ) (hb : b.1.index = 3)
    (hu : u 3 = 0) (hc : GlobalChart.Sampled F i x z j h t e m u p w)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z α| ≤ 2*K) :
    let I := Icc 0 (((2:ℝ)^e)/2)
    let J := originalUpperCoefficientPullback ((augmentedStateCoordinates 11).symm x).1 z
    ∃ (σ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ), DTrace K ((2:ℝ)^e) J σ f ∧ f 0 = u ∧
      ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
      ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
        f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧ f y 3 = σ*y := by
  intro I J
  let A := F.A i
  let arc := (A.F j).arc h (A.T j h) t
  let g := path (A.F j) h x
  let a := originalUpperAffineComp z u j
  have ha : originalUpperAffineComp z u = g a := hc.2.1
  have hgap := hc.2.2.2.2.1.gap
  obtain ⟨σ,ψ,hσ,hψ0,hord,hψ⟩ := PaperII.DChart.signed_half_slot arc x (fun y => g y 3)
    (d_clock_deriv F i x j h t hb) hc.2.2.1 hgap hc.2.2.2.1
  let f := fun y => originalUpperRelativeFrame z (g (ψ y))
  have h0 : f 0 = u := by
    unfold f
    rw [hψ0,← ha,initial]
  have hlevel (y : ℝ) (hy : y ∈ I) : f y 3 = σ*y := by
    have h1 : z 3 + f y 3 = g (ψ y) 3 := congrFun (relative_comp z (g (ψ y))) 3
    have h2 : z 3 + u 3 = g a 3 := congrFun ha 3
    have h3 : g (ψ y) 3 - g a 3 = σ*y := (hψ y hy).2
    linarith only [h1,h2,h3,hu]
  refine ⟨σ,f,ψ,⟨hσ,h0 ▸ hc.1,hlevel,hf,?_⟩,h0,hψ0,hord,?_⟩
  · intro y hy α
    have hwin := slot_window A j h t x (fun _ : Fin (0+1) => ψ y)
      (fun _ => hgap (hψ y hy).1)
    exact relative_window z _ _ hwin 0 α
  · exact fun y hy => ⟨(hψ y hy).1,rfl,hlevel y hy⟩

#print axioms d_clock_deriv
#print axioms trace_of_sampled
end PaperII.LVChart
