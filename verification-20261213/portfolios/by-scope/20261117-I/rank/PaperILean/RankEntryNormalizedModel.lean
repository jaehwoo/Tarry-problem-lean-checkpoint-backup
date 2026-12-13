import PaperILean.RankEntryModelShift
import PaperILean.OriginalClassifiedDegreeCaps
import PaperILean.OriginalModelBoxAdmissibility

/-! A separately centered representative is still exactly a classified
rank-four model, in the original nonconstant coefficient convention. -/

namespace PaperI.RankEntryNormalizedModel

open RankEntryModelShift

def ExactClassifiedPhase {k : ℕ} (F : CoefficientSpace k) : Prop :=
  ∃ (f : Polynomial ℝ) (r s t v w γ l m K : ℝ), 2 ≤ f.natDegree ∧ r*γ=0 ∧ r*v-s^2≠0 ∧
    (γ=0 → f.natDegree≤k/2) ∧ (γ≠0 → r=0 ∧ s≠0 ∧ f.natDegree≤k/3) ∧
    ∀ x : PhysicalSpace, phase F x =
      f.eval (originalClassifiedInvariant r s t v w γ x) + l*(x 1-γ/2*(x 2)^2)+m*x 2+K

theorem separately_centered_exact_model {k : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (S : AugmentedState k) (hs : AugmentedTranslationStopped P S) (hR : (augmentedOrbitMatrix k S).rank=4)
    (u a b : ℝ) : ExactClassifiedPhase (originalUpperCoefficientPullback S.1 (normalFrame u a b)) := by
  obtain ⟨_,hdeg,r,s,t,v,w,γ,l,m,hγ,hdet,hcub,hquad,hcubdeg,hF⟩ :=
    original_stopped_rank_four_degree_classification hP S hs hR
  let f := originalPureXPolynomial S.1
  let f' := f.comp (Polynomial.X+Polynomial.C u)
  let g := normalFrame u a b
  have hdeg' : f'.natDegree = f.natDegree := by
    rw [Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one]
  obtain ⟨_,hdet',hf⟩ := original_model_after_normalization (phase S.1) f.eval r s t v w γ l m 0 u a b
    (fun x => by simpa using hF x) hγ (by simpa [pow_two] using hdet)
  let K := -phase S.1 (originalUpperAffineEval g 0)
  refine ⟨f',r,s,t-a,v-a*γ,w-b,γ,l,m,K,?_,hγ,?_,?_,?_,?_⟩
  · rwa [hdeg']
  · simpa [pow_two] using hdet'
  · intro hz
    simpa [hdeg'] using hquad hz
  · intro hz
    exact ⟨(hcub hz).1,(hcub hz).2,hdeg' ▸ hcubdeg hz⟩
  · intro x
    rw [originalUpperCoefficientPullback_phase, hf]
    have he : f'.eval (originalClassifiedInvariant r s (t-a) (v-a*γ) (w-b) γ x) =
      f.eval (originalClassifiedInvariant r s (t-a) (v-a*γ) (w-b) γ x+u) := by
      simp [f',Polynomial.eval_comp]
    rw [he]
    have hzero : (![g 2,g 4,g 5] : PhysicalSpace) = originalUpperAffineEval g 0 := by
      ext i
      fin_cases i <;> simp [g,normalFrame,originalUpperAffineEval]
    rw [hzero]
    dsimp [K]
    ring

end PaperI.RankEntryNormalizedModel
