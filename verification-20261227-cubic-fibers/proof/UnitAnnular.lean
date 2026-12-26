import UnitTail
import MeshMass

/-! II716. The resolution chosen at each scale works on the entire
unit class. The derivative order follows from the two strict decay
inequalities and is chosen before the scale and amplitude. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.CubicLocalComparison
open MeasureTheory Filter
open scoped Classical
namespace PaperII.CubicSum

theorem unit_annular_of_incidence (U X : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (hX : Bornology.IsBounded X)
    (he : ∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio)
    (p A B : ℝ) (hp : 18 < p) :
    ∃ (β : ℝ) (N : ℕ) (O Z₀ : ℝ) (D : ℝ) (C : ℕ → ℝ),
    0 < β ∧ β < 2/3 ∧ β*((A+28)/p) < alpha p/4 ∧ 19/p + alpha p/2 < β*N/12 ∧
    0 < O ∧ 0 < Z₀ ∧ 0 < D ∧
    ∀ᶠ R : ℝ in atTop,
    let K := R^β
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    ∃ (hL : 0 < L) (g : Grid (precision c₁ L K) (bottom b L) (topRadius b L η) X),
    g.Orientation O ∧
    ∀ a : Amplitude, tsupport a.val ⊆ U → CN a.val N 1 →
      Resolution g U a.val C R L hL η b ∧
      ∀ I : ℝ, 0 ≤ I →
      (∀ above : Bool, ∀ d ∈ coarseDyadicShapes g.L g.hL,
        let F := g.family.filter (fun i => i.2.1.val = d)
        let M := incidence g U a.val L hL K b above d
        Integrable (fun P => M P ^ p) (shell R) ∧
        (∫ P, M P ^ p ∂shell R) ≤ (I * K^A * Real.log (CX*R)^B) *
          PaperII.DifferentialWeight.Z F (g.label bump) a.val 1) →
      let Z := (I * (64:ℝ)^p * massLoss O C₀ c₁ p a.val)^(1/p)
      eLpNorm (fun P : Phase => amplitudeIntegral a.val P) (ENNReal.ofReal p) (shell R) ≤
        ENNReal.ofReal ((D + Z₀ * Z) * R^(-(alpha p/2))) := by
  obtain ⟨β,N,hβ,hβ',hA,hN,hevent⟩ := absorb_both CX p ((A+28)/p) ((B+18)/p) hx hp
  obtain ⟨K₁,O,_,C,T,h₁,hO,_,_,_,hT,hg⟩ := unit_resolution U X hU hX he CX C₀ hx hc
    b c₁ hb hb' hc₁ hc₁' N
  obtain ⟨J,K₂,hJ,_,hs⟩ := small_linear p hp X hX CX C₀ hx hc
  let v := (4 ^ (19:ℕ) : ℝ)^(1/p)
  have hv : 0 < v := by unfold v; positivity
  refine ⟨β,N,O,2*J,v*T,C,hβ,hβ',hA,hN,hO,by positivity,
    mul_pos hv hT,?_⟩
  filter_upwards [eventually_ge_atTop 2,hevent,
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (max K₁ K₂))] with R hR ht hK
  intro K L η
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hK
  have hk : 1 ≤ K := h₁.trans hk₁
  obtain ⟨hL,g,_,_,_,hbins,_,hor,hr⟩ := hg R K hR hk₁
  have hθ : precision c₁ L K ≤ 1 := by
    have h := parameter_bounds CX C₀ R K b c₁ hx hc hR hk hb
      (hb'.trans (by norm_num [radiusCap])) hc₁
    exact h.2.2.2.2.1.trans (hc₁'.trans (by norm_num [coreRatio]))
  refine ⟨hL,g,hor,?_⟩
  intro a hau hd
  obtain ⟨hres,htail⟩ := hr a hau hd
  refine ⟨hres,?_⟩
  intro I hI hi Z
  let G := grouped g U a.val L hL K b
  let F : Phase → ℂ := amplitudeIntegral a.val
  let S := coarseDyadicShapes g.L g.hL
  let E := (K ^ ((1:ℝ)/12) / Real.log (CX * R)) ^ (-(N : ℤ))
  let Y := R^(-(alpha p/2))
  have hy : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hlog : 0 < Real.log (CX*R) := zero_lt_one.trans_le (log_lower hx hR)
  have hkp : 0 < K := zero_lt_one.trans_le hk
  have hE : 0 < E := by unfold E; positivity
  let Y₀ := Real.log (CX*R)
  let D := massLoss O C₀ c₁ p a.val
  let I₀ := I * K^A * Y₀^B
  let B₀ := D * K^(28:ℝ) * Y₀^(18:ℝ)
  let H := I₀ * (64:ℝ)^p * B₀
  have hd : 0 ≤ D := massLoss_nonneg hO.le hc hc₁ p a.val
  have hY : 0 < Y₀ := hlog
  have hI₀ : 0 ≤ I₀ := by unfold I₀; positivity
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hZ : 0 ≤ Z := Real.rpow_nonneg (by change 0 ≤ I * (64:ℝ)^p * D; positivity) _
  have hH : 0 ≤ H := by unfold H; positivity
  have hpow : H^(1/p) ≤ Z*K^((A+28)/p)*Real.log (CX*R)^((B+18)/p) :=
    (scaled_moment_root p A B K Y₀ I D hkp hY hI hd).le
  have hm : ∀ above : Bool, ∀ d ∈ S,
      Integrable (fun P => ‖G above d P‖^p) (shell R) ∧ moment p R (G above d) ≤ H * W p d := by
    intro above d hd'
    obtain ⟨hint,hmom⟩ := hi above d hd'
    refine shape_integral g hθ U a.val a.property L hL K b R C hres above d hd' p hp
      I₀ B₀ hI₀ (grouped_measurable g U a.val L hL K b R hk C hres above d).aemeasurable
      hint hmom ?_
    have hside := (coarseDyadicShapes_admissible g.L g.hL d hd').2.2
    have hw : 0 ≤ W p d := mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (hside 0).1.le _) (Real.rpow_nonneg (hside 1).1.le _))
      (Real.rpow_nonneg (hside 2).1.le _)
    exact (actual_resource g hθ O hO.le hor a.val a.property p d hd').trans
      (mul_le_mul_of_nonneg_right
        (scaled_mass CX C₀ R K b c₁ O hk hO.le a.val p g.hθ hbins) hw)
  have herr (P) (hP : P ∈ coefficientAnnulus 3 R) :
      ‖F P - ∑ d ∈ S, (G true d P + G false d P)‖ ≤ T * E := by
    have h := htail P hP.2 (fun i => i.2.1)
    dsimp only [S,G]
    rw [← grouped_eq g U a.val L hL K b P]
    exact h
  have hsum (i : Bool) : ∑ d ∈ S, moment p R (G i d) ^ (1/p) ≤ J*Z*Y := by
    have h := hs R β H hR hβ hβ' hH hk₂ hL _ _ _ _ g hθ U a.val C hres i (hm i)
    have heq : -(p-18)/(3*p) = -alpha p := by unfold alpha; ring
    rw [heq] at h
    refine h.trans ?_
    calc
      _ ≤ J * (Z*K^((A+28)/p)*Real.log (CX*R)^((B+18)/p)) * R^(-alpha p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hJ.le)
          (Real.rpow_nonneg (by linarith : 0 ≤ R) _)
      _ = J*Z*(K^((A+28)/p)*Real.log (CX*R)^((B+18)/p)*R^(-alpha p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.1 (mul_nonneg hJ.le hZ)
  have h := annular_triangle p R (J*Z*Y) (T*E) (by linarith) hR
    (by positivity) (mul_pos (hT) hE).le S G F (fun i d hd => (hm i d hd).1) hsum herr
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = v*T * (R^(19/p)*E) + 2*J*Z*Y := by unfold v; ring
    _ ≤ v*T * Y + 2*J*Z*Y := add_le_add
      (mul_le_mul_of_nonneg_left ht.2 (mul_pos hv (hT)).le) le_rfl
    _ = _ := by change _ = (v*T + 2*J*Z)*Y; ring

#print axioms unit_annular_of_incidence
end PaperII.CubicSum
