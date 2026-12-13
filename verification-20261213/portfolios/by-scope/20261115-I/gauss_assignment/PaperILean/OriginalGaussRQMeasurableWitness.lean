import PaperILean.OriginalGaussRQAssignmentWindow

noncomputable section
namespace PaperI
open Set Metric MeasureTheory FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
universe u

theorem gauss_measurable_witness {Ω : Type u} [MeasurableSpace Ω] {k n : ℕ}
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (p : Ω → GaussCutPhaseParam k → ℝ) (hp : Measurable p)
    (a w : Ω → OriginalGaussPlane) (ha : Measurable a) (hw : Measurable w) :
    Measurable (fun ω => let F := gaussCutPhasePolynomial (p ω)
      let g := originalGaussLiftFrame (n := n) F (a ω) (w ω)
      Sum.elim (p ω) (Sum.elim (Sum.elim (originalUpperCoefficientPullback F g) g) (Sum.elim (a ω) (w ω)))) := by
  have hSum {α β : Type} (x : Ω → α → ℝ) (y : Ω → β → ℝ) (hx : Measurable x) (hy : Measurable y) :
      Measurable (fun ω => Sum.elim (x ω) (y ω)) := by
    apply measurable_pi_lambda
    rintro (i|i)
    · exact (measurable_pi_apply i).comp hx
    · exact (measurable_pi_apply i).comp hy
  let F (ω : Ω) := gaussCutPhasePolynomial (p ω)
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply _).comp hp
  let lift (ω : Ω) := Sum.elim (Sum.elim (F ω) (a ω)) (w ω)
  have hlift : Measurable lift := hSum (fun ω => Sum.elim (F ω) (a ω)) w (hSum F a hF ha) hw
  let g (ω : Ω) := originalGaussLiftFrame (n := n) (F ω) (a ω) (w ω)
  have hg : Measurable g := by
    have H := published_measurable_selected_function hQE hHardt univ _ (originalGauss_joint_lift_frame_definable k n)
    have hLift' : Measurable (fun ω => (⟨lift ω,mem_univ _⟩ : (univ : Set (OriginalGaussLiftCoordinates k → ℝ)))) :=
      hlift.subtype_mk
    exact H.comp hLift' 
  let J (ω : Ω) := originalUpperCoefficientPullback (F ω) (g ω)
  have hJ : Measurable J := by
    obtain ⟨Q,hQ⟩ := originalGauss_joint_coefficient_pullback_polynomial k
    have hFG : Measurable (fun ω => Sum.elim (F ω) (g ω)) := hSum F g hF hg
    apply measurable_pi_lambda
    intro i
    have he : (fun ω => J ω i) = (fun ω => MvPolynomial.eval (Sum.elim (F ω) (g ω)) (Q i)) := by
      funext ω
      exact (hQ (F ω) (g ω) i).symm
    rw [he]
    exact (MvPolynomial.continuous_eval (Q i)).measurable.comp hFG
  have hjg := hSum J g hJ hg
  have haw := hSum a w ha hw
  exact hSum p _ hp (hSum _ _ hjg haw)

end PaperI
