import PaperILean.OriginalWideMixedAxes
import PaperILean.OriginalWideSeedReadout

namespace PaperI.WideRibbon

open PaperI.CollarNet PaperI.Preparation
noncomputable section

theorem shear_comp_add (e g : ℝ → ℝ) : shear e ∘ shear g = shear (fun t => e t + g t) := by
  funext x
  apply Prod.ext
  · change x.1 + g x.2 + e x.2 = x.1 + (e x.2 + g x.2)
    ring
  · rfl

private theorem shear_smooth {n : ℕ} {e : ℝ → ℝ} (he : ContDiffAt ℝ n e 0) :
    ContDiffAt ℝ n (shear e) 0 :=
  (contDiffAt_fst.add (he.comp 0 contDiffAt_snd)).prodMk contDiffAt_snd

/-- A fixed external polynomial and the shifted original seed give the same
literal Taylor row as soon as they agree through its longitudinal order. -/
theorem mixedJet_shear_seed_congr {N i j : ℕ} {e g : ℝ → ℝ} {f : Plane → ℝ}
    (he : ContDiffAt ℝ N e 0) (hg : ContDiffAt ℝ N g 0) (he₀ : e 0=0) (hg₀ : g 0=0)
    (hf : ContDiffAt ℝ N f 0) (hij : i+j ≤ N)
    (h : ∀ b ≤ j, iteratedDeriv b e 0 = iteratedDeriv b g 0) :
    mixedJet (f ∘ shear e) i j 0 = mixedJet (f ∘ shear g) i j 0 := by
  have hfe : ContDiffAt ℝ N f (shear e 0) := by simpa [shear,he₀] using hf
  have hfg : ContDiffAt ℝ N f (shear g 0) := by simpa [shear,hg₀] using hf
  have hE := (hfe.comp 0 (shear_smooth he)).of_le (coe_order_le hij)
  have hG := (hfg.comp 0 (shear_smooth hg)).of_le (coe_order_le hij)
  rw [mixedJet_eq_axisJet _ i j hE, mixedJet_eq_axisJet _ i j hG]
  apply axisJet_shear_seed_congr he hg he₀ hg₀ hf hij
  simpa only [(mixedAxisWord_counts i j).2] using h

end
end PaperI.WideRibbon
