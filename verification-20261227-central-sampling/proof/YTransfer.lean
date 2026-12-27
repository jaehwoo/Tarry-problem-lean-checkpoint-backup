import YSelection
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap

attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
attribute [local irreducible] loss
abbrev Index := MonomialIndex 4
abbrev Op := CoefficientSpace 4 →ₗ[ℝ] CoefficientSpace 4
def upperOp (p : Gp) : Op :=
  affineCoefficientMap 4 ![p 2,p 4,p 5] (originalUpperLinearMatrix p)

variable {m : ℕ}

abbrev Operator (ι : Type) := (ι → ℝ) →ₗ[ℝ] (ι → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def takeRows (p : Fin m → (Operator ι)) (r : ι → Fin m × ι) : (Operator ι) :=
  LinearMap.pi fun i => (LinearMap.proj (r i).2).comp (p (r i).1)

theorem general_minor (h : Fin m → Operator ι) (L : (Operator ι)) (R : Fin m → (Operator ι))
    (r : ι → Fin m × ι) {B : ℝ} (hL : |LinearMap.det L| = 1)
    (hR : ∀ t i k, |LinearMap.toMatrix' (R t) i k| ≤ B) :
    ∃ s : ι → Fin m × ι,
      |LinearMap.det (takeRows (fun t => (R t).comp ((h t).comp L)) r)| ≤
        loss ι B * |LinearMap.det (takeRows h s)| := by
  let E t := (h t).comp L
  let W i := LinearMap.toMatrix' (R (r i).1) (r i).2
  let A i := LinearMap.toMatrix' (E (r i).1)
  let M := LinearMap.toMatrix' (takeRows (fun t => (R t).comp (E t)) r)
  have he (i j : ι) : M i j = ∑ k, W i k * A i k j := by
    have eq : M i j = LinearMap.toMatrix' ((R (r i).1).comp (E (r i).1)) (r i).2 j := by
      simp only [M,LinearMap.toMatrix'_apply]
      rfl
    rw [eq,LinearMap.toMatrix'_comp,Matrix.mul_apply]
  obtain ⟨s,hs⟩ := selection M A W (fun i k => hR (r i).1 (r i).2 k) he
  let rows := fun i => ((r i).1,s i)
  have eq : (Matrix.of fun i j => A i (s i) j) =
      LinearMap.toMatrix' ((takeRows h rows).comp L) := by
    ext i j
    simp only [Matrix.of_apply,A,LinearMap.toMatrix'_apply]
    rfl
  refine ⟨rows,?_⟩
  have hw : |(Matrix.of fun i j => A i (s i) j).det| = |LinearMap.det (takeRows h rows)| := by
    rw [eq,LinearMap.det_toMatrix',LinearMap.det_comp,abs_mul,hL,mul_one]
  have heq : |M.det| = |LinearMap.det (takeRows (fun t => (R t).comp (E t)) r)| :=
    by unfold M; rw [LinearMap.det_toMatrix']
  rw [← heq,← hw]
  exact hs

theorem factor_minor (h : Fin m → Gp) (L : Op) (R : Fin m → Op)
    (r : Index → Fin m × Index) {B : ℝ} (hL : |LinearMap.det L| = 1)
    (hR : ∀ t i k, |LinearMap.toMatrix' (R t) i k| ≤ B) :
    ∃ s : Index → Fin m × Index,
      |LinearMap.det (takeRows (fun t => (R t).comp ((upperOp (h t)).comp L)) r)| ≤
        loss Index B * |LinearMap.det (sampleMinor 4 m h s)| :=

  general_minor (fun i => upperOp (h i)) L R r hL hR

#print axioms general_minor
#print axioms factor_minor
end PaperII.YChart.Swap
