import AnnularNorm

/-! Paper II II668–714 for the actual grouped amplitudes. The missing
input is the per-shape integral bound, not an estimate on the tail.
Only the scale cutoff and amplitude constant depend on the chosen losses. -/
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.CubicLocalComparison
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace PaperII.CubicSum

theorem annular_of_shape_moments (U X : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (hX : Bornology.IsBounded X)
    (he : ∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio)
    (p A B : ℝ) (hp : 18 < p) :
    ∃ (β : ℝ) (N : ℕ) (Z₀ : ℝ) (D : Amplitude → ℝ) (C : ℕ → ℝ),
    0 < β ∧ β < 2/3 ∧ β*A < alpha p/4 ∧ 19/p + alpha p/2 < β*N/12 ∧
    0 < Z₀ ∧ (∀ a, 0 < D a) ∧
    ∀ᶠ R : ℝ in atTop,
    let K := R^β
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    ∃ (hL : 0 < L) (g : Grid (precision c₁ L K) (bottom b L) (topRadius b L η) X),
    ∀ a : Amplitude, tsupport a.val ⊆ U →
      Resolution g U a.val C R L hL η b ∧
      ∀ H Z : ℝ, 0 ≤ H → 0 ≤ Z →
      H^(1/p) ≤ Z * K^A * Real.log (CX*R)^B →
      (∀ above : Bool, ∀ d ∈ coarseDyadicShapes g.L g.hL,
        let G := grouped g U a.val L hL K b above d
        Integrable (fun P => ‖G P‖^p) (shell R) ∧ moment p R G ≤ H * W p d) →
      eLpNorm (fun P : Phase => amplitudeIntegral a.val P) (ENNReal.ofReal p) (shell R) ≤
        ENNReal.ofReal ((D a + Z₀ * Z) * R^(-(alpha p/2))) := by
  obtain ⟨β,N,hβ,hβ',hA,hN,hevent⟩ := absorb_both CX p A B hx hp
  obtain ⟨K₁,_,_,C,T,h₁,_,_,_,_,hT,hg⟩ := resolved_linear_tail U X hU hX he CX C₀ hx hc
    b c₁ hb hb' hc₁ hc₁'
  obtain ⟨J,K₂,hJ,_,hs⟩ := small_linear p hp X hX CX C₀ hx hc
  let v := (4 ^ (19:ℕ) : ℝ)^(1/p)
  have hv : 0 < v := by unfold v; positivity
  refine ⟨β,N,2*J,fun a => v*T a N,C,hβ,hβ',hA,hN,by positivity,
    (fun a => mul_pos hv (hT a N)),?_⟩
  filter_upwards [eventually_ge_atTop 2,hevent,
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (max K₁ K₂))] with R hR ht hK
  intro K L η
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hK
  have hk : 1 ≤ K := h₁.trans hk₁
  obtain ⟨hL,g,_,_,_,_,_,_,hr⟩ := hg R K hR hk₁
  have hθ : precision c₁ L K ≤ 1 := by
    have h := parameter_bounds CX C₀ R K b c₁ hx hc hR hk hb
      (hb'.trans (by norm_num [radiusCap])) hc₁
    exact h.2.2.2.2.1.trans (hc₁'.trans (by norm_num [coreRatio]))
  refine ⟨hL,g,?_⟩
  intro a hau
  obtain ⟨hres,htail⟩ := hr a hau
  refine ⟨hres,?_⟩
  intro H Z hH hZ hpow hm
  let G := grouped g U a.val L hL K b
  let F : Phase → ℂ := amplitudeIntegral a.val
  let S := coarseDyadicShapes g.L g.hL
  let E := (K ^ ((1:ℝ)/12) / Real.log (CX * R)) ^ (-(N : ℤ))
  let Y := R^(-(alpha p/2))
  have hy : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hlog : 0 < Real.log (CX*R) := zero_lt_one.trans_le (log_lower hx hR)
  have hkp : 0 < K := zero_lt_one.trans_le hk
  have hE : 0 < E := by unfold E; positivity
  have herr (P) (hP : P ∈ coefficientAnnulus 3 R) :
      ‖F P - ∑ d ∈ S, (G true d P + G false d P)‖ ≤ T a N * E := by
    have h := htail P hP.2 (fun i => i.2.1) N
    dsimp only [S,G]
    rw [← grouped_eq g U a.val L hL K b P]
    exact h
  have hsum (i : Bool) : ∑ d ∈ S, moment p R (G i d) ^ (1/p) ≤ J*Z*Y := by
    have h := hs R β H hR hβ hβ' hH hk₂ hL _ _ _ _ g hθ U a.val C hres i (hm i)
    have heq : -(p-18)/(3*p) = -alpha p := by unfold alpha; ring
    rw [heq] at h
    refine h.trans ?_
    calc
      _ ≤ J * (Z*K^A*Real.log (CX*R)^B) * R^(-alpha p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hJ.le)
          (Real.rpow_nonneg (by linarith : 0 ≤ R) _)
      _ = J*Z*(K^A*Real.log (CX*R)^B*R^(-alpha p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.1 (mul_nonneg hJ.le hZ)
  have h := annular_triangle p R (J*Z*Y) (T a N*E) (by linarith) hR
    (by positivity) (mul_pos (hT a N) hE).le S G F (fun i d hd => (hm i d hd).1) hsum herr
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = v*T a N * (R^(19/p)*E) + 2*J*Z*Y := by unfold v; ring
    _ ≤ v*T a N * Y + 2*J*Z*Y := add_le_add
      (mul_le_mul_of_nonneg_left ht.2 (mul_pos hv (hT a N)).le) le_rfl
    _ = _ := by change _ = (v*T a N + 2*J*Z)*Y; ring

#print axioms annular_of_shape_moments
end PaperII.CubicSum
