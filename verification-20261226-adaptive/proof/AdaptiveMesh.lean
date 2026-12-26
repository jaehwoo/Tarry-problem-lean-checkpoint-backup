import AdaptiveCatalogue

/-! The coefficient-independent family of II580–584. The same fine orientation
data are used for every bin. Uniformity in the parameter C₀ allows the
substitution C₀ K for the cubic regularizer. -/
noncomputable section
open PaperI
namespace PaperII.Adaptive

def Grid.Covers {θ l u : ℝ} {X : Set PhysicalSpace} (g : Grid θ l u X)
    (U : Set PhysicalSpace) (R lam : ℝ) (h : 0 < lam) : Prop :=
  ∀ P : CoefficientSpace 3, coefficientEuclideanNorm P ≤ 2*R →
    ∀ x ∈ U, ∀ n ∈ bins l u, CoarseAffineFrameCovered g.L θ g.hL g.nets
      (Grid.pitch (θ := θ) (u := u) n) (g.pitch_pos n) X g.hX (minimizingFrame P x lam h) x

def Grid.Orientation {θ l u : ℝ} {X : Set PhysicalSpace} (g : Grid θ l u X)
    (A : ℝ) : Prop :=
  ∀ d : CoarseShapeIndex g.L g.hL, FineShapeOrientationData A g.L 1 θ d.val g.hL (g.nets d)

theorem make_grid :
    ∃ A : ℝ, 0 < A ∧ ∀ U : Set PhysicalSpace, Bornology.IsBounded U →
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ (X : Set PhysicalSpace), Bornology.IsBounded X →
      (∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X) →
    ∀ (CX C₀ R θ l u lam : ℝ) (hlam : 0 < lam), 2 ≤ CX → 2 ≤ C₀ → 2 ≤ R →
      lam = sourceRegularization CX C₀ R → 0 < θ → θ < 1/10 → 0 < u → u ≤ 1 →
    ∃ g : Grid θ l u X, g.L = a/R ∧ g.Orientation A ∧ g.Covers U R lam hlam := by
  obtain ⟨A,hA,hor⟩ := coarseShapeOrientationFamily_exists
  refine ⟨A,hA,?_⟩
  intro U hU
  obtain ⟨a,ha,ha',hs⟩ := source_minimizing_coarse_assignment 3 U hU
  refine ⟨a,ha,ha',?_⟩
  intro X hX hex CX C₀ R θ l u lam hlam hCX hC₀ hR hreg hθ hθ' hu hu'
  subst lam
  have hL : 0 < a/R := div_pos ha (by linarith)
  obtain ⟨N,hN⟩ := hor (a/R) θ hL hθ hθ'
  let g : Grid θ l u X := ⟨a/R,hL,hθ,hu,hX,N⟩
  refine ⟨g,rfl,hN,?_⟩
  intro P hP x hx n hn
  let B := minimizingFrame P x (sourceRegularization CX C₀ R) hlam
  obtain ⟨d,hd,e,h01,h12,he,hret,hshell⟩ := hs a ha le_rfl CX C₀ R hCX hC₀ hR P hP x hx B
    (minimizingFrame_is_minimum P x _ _)
  let d' : CoarseShapeIndex (a/R) hL := ⟨d,hd⟩
  have pd : ∀ i, 0 < d i := fun i => ((coarseDyadicShapes_admissible _ _ d hd).2.2 i).1
  have hstep : Real.sqrt 3 * Grid.pitch (θ := θ) (u := u) n * 1 / 2 ≤ 1 := by
    have h2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have h3 : scale u n ≤ 1 :=
      (div_le_self hu.le (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2))).trans hu'
    have hp : Grid.pitch (θ := θ) (u := u) n ≤ 1 :=
      (mul_le_of_le_one_right (by positivity : 0 ≤ (1/2:ℝ)*θ) h3).trans (by linarith)
    rw [mul_one,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul h2 hp (g.pitch_pos n).le (by norm_num)).trans_eq (by norm_num)
  apply (coarseAffineFrameCovered_iff _ _ _ _ _ _ _ _ _ _).mpr
  exact ⟨d',fineAffineCatalogue_coverage A _ 1 θ d _ (N d') (hN d') hθ hθ' pd _
    1 (g.pitch_pos n) U X hX hex hstep B e he h01 h12 hret hshell x hx⟩

#print axioms make_grid
