import AnnularWeighted
import PaperILean.CoarseWeightedMass

/-! Paper II, II608–622. The first moment at the actual lattice pitch
θ ρ / 2 precedes the orientation sum. No smallness of the weights or
exclusion of empty fibers is needed. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.DifferentialWeight MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

def latticeConstant (a : PhysicalSpace → ℂ) : ℝ :=
  1 * (∫ x, ‖a x‖ ∂physicalMeasure) * latticeBumpOverlapConstant (1/2) 2

def massConstant (A : ℝ) (a : PhysicalSpace → ℂ) (p : ℝ) : ℝ :=
  8192 * A * latticeConstant a * (64 : ℝ)^|p-16|

theorem latticeConstant_nonneg (a : PhysicalSpace → ℂ) : 0 ≤ latticeConstant a :=
  mul_nonneg (mul_nonneg zero_le_one (integral_nonneg (fun x => norm_nonneg (a x))))
    (latticeBumpOverlapConstant_pos _ _ (by norm_num) (by norm_num)).le

theorem massConstant_nonneg (A : ℝ) (hA : 0 ≤ A) (a : PhysicalSpace → ℂ) (p : ℝ) :
    0 ≤ massConstant A a p :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (latticeConstant_nonneg a))
    (Real.rpow_nonneg (by norm_num) _)

def binResource (g : Grid θ l u X) (a : PhysicalSpace → ℂ) (p : ℝ)
    (n : ℕ) (d : CoarseShapeIndex g.L g.hL) :=
  ∑ i ∈ fineAffineCatalogue g.L 1 θ d.val g.hL (g.nets d)
      (Grid.pitch (θ := θ) (u := u) n) (g.pitch_pos n) X g.hX,
    (g.label bump ⟨n,d,i⟩).weight a 1 * (g.label bump ⟨n,d,i⟩).B.val.det ^ (p-15)

theorem binResource_le (g : Grid θ l u X) (hθ : θ ≤ 1)
    (A : ℝ) (hA : 0 ≤ A) (hor : g.Orientation A)
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (p : ℝ) (n : ℕ) (d : CoarseShapeIndex g.L g.hL) :
    binResource g a p n d ≤ massConstant A a p / θ^9 * W p d.val := by
  let ρ := scale u n
  let γ := Grid.pitch (θ := θ) (u := u) n
  have hd : ∀ i, 0 < d.val i :=
    fun i => ((coarseDyadicShapes_admissible g.L g.hL d.val d.property).2.2 i).1
  let f := fun j : AffineIndex (FineShapeIndex g.L 1 θ d.val) =>
    (g.label bump ⟨n,d,j⟩).weight a 1 * (g.label bump ⟨n,d,j⟩).B.val.det ^ (p-15)
  have hf : ∀ i, ∀ O ∈ g.nets d i,
      ∑ z ∈ finiteCenterIndices γ (g.pitch_pos n)
        (rotatedPositiveFrame (fineShapeFrame g.L 1 θ d.val g.hL i) O) X g.hX,
        f ⟨i,O,z⟩ ≤ latticeConstant a/θ^3 *
          |(rotatedPositiveFrame (fineShapeFrame g.L 1 θ d.val g.hL i) O).val.det|^(p-16) := by
    intro i O _
    let B := rotatedPositiveFrame (fineShapeFrame g.L 1 θ d.val g.hL i) O
    let s := finiteCenterIndices γ (g.pitch_pos n) B X g.hX
    have hb := lattice_mass_sum_le 1 zero_le_one a ha bump
      (fixedPhysicalBump_contDiff 1 2 (by norm_num) (by norm_num)).continuous 2 (by norm_num)
      (fixedPhysicalBump_tsupport_subset 1 2 (by norm_num) (by norm_num))
      (fun x => ⟨fixedPhysicalBump_nonneg 1 2 (by norm_num) (by norm_num) x,
        fixedPhysicalBump_le_one 1 2 (by norm_num) (by norm_num) x⟩)
      (1/2) θ ρ (by norm_num) g.hθ hθ (scale_pos g.hu n) B s
    change (∑ z ∈ s, affineMassWeight 1 a bump (frameLatticePoint γ B z) ρ B *
        B.val.det ^ (p-15)) ≤ latticeConstant a/θ^3 * |B.val.det|^(p-16)
    rw [← Finset.sum_mul, ← abs_of_pos B.property]
    refine (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (abs_nonneg _) (p-15))).trans_eq ?_
    rw [abs_abs, show p-16 = p-15-1 by ring, Real.rpow_sub_one (abs_pos.mpr B.property.ne').ne']
    unfold latticeConstant
    ring
  have ht := fineAffineCatalogue_sum_le_of_fiber_bounds A g.L 1 θ d.val g.hL hA
    (g.nets d) (hor d) g.hθ hθ hd γ (g.pitch_pos n) X g.hX f (latticeConstant a)
    (p-16) (latticeConstant_nonneg a) hf
  refine ht.trans_eq ?_
  rw [show p-16-2 = p-18 by ring, show p-16+2 = p-14 by ring]
  unfold massConstant W
  ring

theorem resource_split (g : Grid θ l u X)
    (a : PhysicalSpace → ℂ) (p : ℝ) (d : Fin 3 → ℝ)
    (hd : d ∈ coarseDyadicShapes g.L g.hL) :
    resource g a p d = ∑ n ∈ bins l u, binResource g a p n ⟨d,hd⟩ := by
  simp only [resource, Finset.sum_filter, Grid.family, coarseAffineCatalogue, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single_of_mem (⟨d,hd⟩ : CoarseShapeIndex g.L g.hL) (Finset.mem_univ _)]
  · simp only [if_true, binResource]
  · intro b _ hb
    have hne : b.val ≠ d := fun he => hb (Subtype.ext he)
    exact Finset.sum_eq_zero (fun i _ => if_neg hne)

theorem actual_resource (g : Grid θ l u X) (hθ : θ ≤ 1)
    (A : ℝ) (hA : 0 ≤ A) (hor : g.Orientation A)
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (p : ℝ) (d : Fin 3 → ℝ) (hd : d ∈ coarseDyadicShapes g.L g.hL) :
    resource g a p d ≤ massConstant A a p * (bins l u).card * (θ^9)⁻¹ * W p d := by
  rw [resource_split g a p d hd]
  refine (Finset.sum_le_sum (fun n (_ : n ∈ bins l u) =>
    binResource_le g hθ A hA hor a ha p n ⟨d,hd⟩)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms latticeConstant_nonneg
#print axioms massConstant_nonneg
#print axioms binResource_le
#print axioms resource_split
#print axioms actual_resource

end PaperII.CubicSum
end

/-! II610–619 and II683. Expose the scale losses from the actual
mesh before the choice of β. The bound T ≤ c K is used only after
the exact factor T θ⁻⁹ has been proved. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.CubicLocalComparison
open MeasureTheory Filter
open scoped Classical
namespace PaperII.CubicSum

def binLoss : ℝ := (Real.log (1+20) + 1) / Real.log 2 + 1

def massLoss (O C₀ c₁ p : ℝ) (a : PhysicalSpace → ℂ) : ℝ :=
  massConstant O a p * binLoss * (C₀/c₁)^9

theorem binLoss_pos : 0 < binLoss := by
  have h : 0 ≤ Real.log (1+20) := Real.log_nonneg (by norm_num)
  have h' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binLoss
  positivity

theorem massLoss_nonneg {O C₀ c₁ : ℝ} (ho : 0 ≤ O) (hc : 2 ≤ C₀)
    (hc₁ : 0 < c₁) (p : ℝ) (a : PhysicalSpace → ℂ) :
    0 ≤ massLoss O C₀ c₁ p a :=
  mul_nonneg (mul_nonneg (massConstant_nonneg _ ho a p) binLoss_pos.le)
    (pow_nonneg (div_nonneg (by linarith) hc₁.le) _)

theorem binLoss_bound {K : ℝ} (hk : 1 ≤ K) :
    (Real.log (1+20) + Real.log K / 3) / Real.log 2 + 1 ≤ binLoss * K := by
  have hp : 0 < K := by linarith
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 ≤ Real.log (1+20) := Real.log_nonneg (by norm_num)
  have ha : Real.log (1+20) + Real.log K / 3 ≤ (Real.log (1+20) + 1)*K := by
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right hn hk)
      (by linarith [Real.log_le_sub_one_of_pos hp])
  unfold binLoss
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right ha h.le) hk

theorem precision_ninth (CX C₀ R K c₁ : ℝ) :
    ((precision c₁ (cubicRegularization CX C₀ R K) K)^9)⁻¹ =
      (C₀/c₁)^9 * K^27 * Real.log (CX*R)^18 := by
  simp only [precision, cubicRegularization, sourceLogScale, div_eq_mul_inv,
    ← inv_pow, mul_inv_rev, inv_inv]
  ring

theorem scaled_mass (CX C₀ R K b c₁ O : ℝ) (hk : 1 ≤ K) (ho : 0 ≤ O)
    (a : PhysicalSpace → ℂ) (p : ℝ) :
    let L := cubicRegularization CX C₀ R K
    let T := (bins (bottom b L) (topRadius b L (cubicThreshold K))).card
    0 < precision c₁ L K →
    (T : ℝ) ≤ (Real.log (1+20) + Real.log K / 3) / Real.log 2 + 1 →
    massConstant O a p * T * ((precision c₁ L K)^9)⁻¹ ≤
      massLoss O C₀ c₁ p a * K ^ (28:ℝ) * Real.log (CX*R) ^ (18:ℝ) := by
  intro L T hθ hT
  have hθ9 : 0 ≤ ((precision c₁ L K)^9)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hT.trans (binLoss_bound hk)) (massConstant_nonneg O ho a p))
    hθ9).trans_eq ?_
  · dsimp only [L]
    rw [precision_ninth, show (28:ℝ) = ((28:ℕ):ℝ) by norm_num,
      show (18:ℝ) = ((18:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    unfold massLoss
    ring


theorem scaled_moment_root (p A B K Y I D : ℝ)
    (hk : 0 < K) (hy : 0 < Y) (hi : 0 ≤ I) (hd : 0 ≤ D) :
    ((I * K^A * Y^B) * (64:ℝ)^p * (D * K^(28:ℝ) * Y^(18:ℝ))) ^ (1/p) =
      (I * (64:ℝ)^p * D) ^ (1/p) * K^((A+28)/p) * Y^((B+18)/p) := by
  have h : I * K^A * Y^B * (64:ℝ)^p * (D * K^(28:ℝ) * Y^(18:ℝ)) =
      I * (64:ℝ)^p * D * K^(A+28) * Y^(B+18) := by
    rw [Real.rpow_add hk, Real.rpow_add hy]
    ring
  rw [h, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hk.le, ← Real.rpow_mul hy.le,
    show (A+28)*(1/p) = (A+28)/p by ring, show (B+18)*(1/p) = (B+18)/p by ring]

/-- II639 to II714. An incidence bound with coefficients I and K^A L_R^B
on this very grid gives the annular norm estimate. The orientation constant
and both losses precede the radius, amplitude and shape. -/
theorem annular_of_incidence (U X : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (hX : Bornology.IsBounded X)
    (he : ∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio)
    (p A B : ℝ) (hp : 18 < p) :
    ∃ (β : ℝ) (N : ℕ) (O Z₀ : ℝ) (D : Amplitude → ℝ) (C : ℕ → ℝ),
    0 < β ∧ β < 2/3 ∧ β*((A+28)/p) < alpha p/4 ∧ 19/p + alpha p/2 < β*N/12 ∧
    0 < O ∧ 0 < Z₀ ∧ (∀ a, 0 < D a) ∧
    ∀ᶠ R : ℝ in atTop,
    let K := R^β
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    ∃ (hL : 0 < L) (g : Grid (precision c₁ L K) (bottom b L) (topRadius b L η) X),
    g.Orientation O ∧
    ∀ a : Amplitude, tsupport a.val ⊆ U →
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
        ENNReal.ofReal ((D a + Z₀ * Z) * R^(-(alpha p/2))) := by
  obtain ⟨β,N,hβ,hβ',hA,hN,hevent⟩ := absorb_both CX p ((A+28)/p) ((B+18)/p) hx hp
  obtain ⟨K₁,O,_,C,T,h₁,hO,_,_,_,hT,hg⟩ := resolved_linear_tail U X hU hX he CX C₀ hx hc
    b c₁ hb hb' hc₁ hc₁'
  obtain ⟨J,K₂,hJ,_,hs⟩ := small_linear p hp X hX CX C₀ hx hc
  let v := (4 ^ (19:ℕ) : ℝ)^(1/p)
  have hv : 0 < v := by unfold v; positivity
  refine ⟨β,N,O,2*J,fun a => v*T a N,C,hβ,hβ',hA,hN,hO,by positivity,
    (fun a => mul_pos hv (hT a N)),?_⟩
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
  intro a hau
  obtain ⟨hres,htail⟩ := hr a hau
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
      _ ≤ J * (Z*K^((A+28)/p)*Real.log (CX*R)^((B+18)/p)) * R^(-alpha p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hJ.le)
          (Real.rpow_nonneg (by linarith : 0 ≤ R) _)
      _ = J*Z*(K^((A+28)/p)*Real.log (CX*R)^((B+18)/p)*R^(-alpha p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.1 (mul_nonneg hJ.le hZ)
  have h := annular_triangle p R (J*Z*Y) (T a N*E) (by linarith) hR
    (by positivity) (mul_pos (hT a N) hE).le S G F (fun i d hd => (hm i d hd).1) hsum herr
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = v*T a N * (R^(19/p)*E) + 2*J*Z*Y := by unfold v; ring
    _ ≤ v*T a N * Y + 2*J*Z*Y := add_le_add
      (mul_le_mul_of_nonneg_left ht.2 (mul_pos hv (hT a N)).le) le_rfl
    _ = _ := by change _ = (v*T a N + 2*J*Z)*Y; ring

#print axioms binLoss_pos
#print axioms massLoss_nonneg
#print axioms binLoss_bound
#print axioms precision_ninth
#print axioms scaled_mass
#print axioms scaled_moment_root
#print axioms annular_of_incidence
end PaperII.CubicSum
