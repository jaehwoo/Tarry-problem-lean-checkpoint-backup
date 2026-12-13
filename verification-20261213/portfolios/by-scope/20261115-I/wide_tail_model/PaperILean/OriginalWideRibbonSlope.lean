import PaperILean.OriginalWideRibbonPowers
import PaperILean.FiniteSlopesHomogenization

/-! The ordinary homogeneous determinant in I2170 and I2424–2427. The
identity retains the singular sheared slope, including both signs of B
and the zero-curvature case. -/

noncomputable section
namespace PaperI.WideRibbon
open Polynomial FiniteSlopes
open scoped BigOperators Polynomial

def homogeneousDeterminant (g : ℝ[X]) (order : ℕ) (A B C : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (order/2+1), g.coeff j * (A*C)^j * B^(order-2*j)

theorem homogeneousDeterminant_regular (g : ℝ[X]) {order : ℕ}
    (hOrder : g.natDegree ≤ order/2) (A B C : ℝ) (hB : B≠0) :
    homogeneousDeterminant g order A B C = B^order * g.eval (A*C/B^2) := by
  unfold homogeneousDeterminant
  rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
  have hSub : Finset.range (g.natDegree+1) ⊆ Finset.range (order/2+1) :=
    Finset.range_mono (Nat.succ_le_succ hOrder)
  rw [← Finset.sum_subset hSub (by
    intro j hj hj'
    have hd : g.natDegree<j := by simpa only [Finset.mem_range,Nat.lt_succ_iff,not_le] using hj'
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd])]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hN : order=order-2*j+2*j := by omega
  have hPow : B^order=B^(order-2*j)*B^(2*j) := by rw [← pow_add,← hN]
  rw [div_pow,← pow_mul,hPow]
  field_simp
  ring

theorem homogeneousDeterminant_shear (g : ℝ[X]) {order : ℕ}
    (hOrder : g.natDegree ≤ order/2) (r B E : ℝ) (hB : B≠0) :
    homogeneousDeterminant g order (r/2) (B+r*E) (B*E+(r/2)*E^2) =
      B^order * (slopePolynomial g (order-2*g.natDegree)).eval (r*E/B) := by
  let μ := order-2*g.natDegree
  have hord : 2*g.natDegree+μ=order := by dsimp [μ]; omega
  let f := fun E : ℝ => homogeneousDeterminant g order (r/2) (B+r*E) (B*E+(r/2)*E^2)
  let h := fun E : ℝ => B^order * (slopePolynomial g μ).eval (r*E/B)
  have onRegular (E' : ℝ) (hreg : B+r*E'≠0) : f E'=h E' := by
    dsimp only [f,h]
    let s := r*E'/B
    have hmix : B+r*E'=B*(s+1) := by dsimp [s]; field_simp; ring
    have hs : s≠-1 := by
      intro hs
      rw [hmix,hs] at hreg
      exact hreg (by ring)
    have hs1 : s+1≠0 := by intro he; apply hs; linarith
    have hrho : (r/2)*(B*E'+r/2*E'^2)/(B+r*E')^2 = slopeRatio s := by
      have hnum : (r/2)*(B*E'+r/2*E'^2)=B^2*(s*(s+2)/4) := by
        dsimp [s]
        field_simp
        ring
      rw [slopeRatio,hmix,hnum,mul_pow,add_comm 1 s]
      field_simp
      ring
    rw [homogeneousDeterminant_regular g hOrder _ _ _ hreg,hrho,eval_slopePolynomial _ _ _ hs,hord,hmix,mul_pow]
    ring
  change f E=h E
  by_cases hr : r=0
  · exact onRegular E (by simpa [hr] using hB)
  have hF : Continuous f := by dsimp [f,homogeneousDeterminant]; fun_prop
  have hH : Continuous h := by
    dsimp [h]
    exact continuous_const.mul ((slopePolynomial g μ).continuous.comp (by fun_prop))
  apply congrFun (Continuous.ext_on (dense_compl_singleton (-B/r)) hF hH ?_) E
  intro E' hE'
  apply onRegular
  intro hbad
  apply hE'
  change E'= -B/r
  apply (eq_div_iff hr).mpr
  linarith

private theorem polynomial_mul_root_bound (p : ℝ[X]) (hp : p≠0) (s : ℝ) :
    p.rootMultiplicity s≤p.natDegree := by
  have hb := Polynomial.natDegree_le_of_dvd (p.pow_rootMultiplicity_dvd s) hp
  rwa [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hb

/-- The exact ordinary determinant on the selected perturbed slope in the
general-degree branch, with loss H to the power t_D. -/
private theorem general_degree_slope_selection_positive (g : ℝ[X]) {order : ℕ}
    (hOrder : g.natDegree≤order/2) (h0 : g.eval 0≠0) (hPositive : 1≤order) :
    ∃ N : ℕ, ∀ P C A a : ℝ, 2≤P → 0≤C → 0≤A → 0<a → a≤1 → P^(-A)≤a →
      ∃ T : Finset ℝ, (∀ t∈T, t∈Set.Icc 0 a) ∧ T.card≤order+2 ∧
        ∀ w H r B e : ℝ, H≤w → 1≤H → |r|+|B|≤P^C → P^(-C)≤|B| → |e|≤P^C*w →
          ∃ t∈T, |t*w/H| * H/w≤a ∧
          P^(-((N:ℝ)+(A+C)*order+C*order))*H^(-(order:ℤ))≤
            |homogeneousDeterminant g order (r/2) (B+r*(e+t*w/H))
              (B*(e+t*w/H)+(r/2)*(e+t*w/H)^2)| := by
  let μ := order-2*g.natDegree
  let p := slopePolynomial g μ
  have hOrderEq : 2*g.natDegree+μ=order := by dsimp [μ]; omega
  have hp0 : p.eval 0≠0 := by dsimp [p]; rwa [eval_slopePolynomial_zero]
  have hp : p≠0 := fun h => hp0 (by simp [h])
  have hpdeg : p.natDegree≤order := (natDegree_slopePolynomial_le g μ).trans_eq hOrderEq
  obtain ⟨N,hs⟩ := finiteSlopes_sampling_reduction (homogeneousDeterminant g order) p order order
    hp0 hPositive (fun s _ => (polynomial_mul_root_bound p hp s).trans hpdeg)
    (homogeneousDeterminant_shear g hOrder)
  refine ⟨N,?_⟩
  intro P C A a hP hC hA ha hOne hsmall
  obtain ⟨T,hI,hCard,hBound⟩ := hs P C A a hP hC hA ha hOne hsmall
  exact ⟨T,hI,hCard.le.trans (Nat.add_le_add_right hpdeg 2),hBound⟩

theorem general_degree_slope_selection (g : ℝ[X]) {order : ℕ}
    (hOrder : g.natDegree≤order/2) (h0 : g.eval 0≠0) :
    ∃ N : ℕ, ∀ P C A a : ℝ, 2≤P → 0≤C → 0≤A → 0<a → a≤1 → P^(-A)≤a →
      ∃ T : Finset ℝ, (∀ t∈T, t∈Set.Icc 0 a) ∧ T.card≤order+2 ∧
        ∀ w H r B e : ℝ, H≤w → 1≤H → |r|+|B|≤P^C → P^(-C)≤|B| → |e|≤P^C*w →
          ∃ t∈T, |t*w/H| * H/w≤a ∧
          P^(-((N:ℝ)+(A+C)*order+C*order))*H^(-(order:ℤ))≤
            |homogeneousDeterminant g order (r/2) (B+r*(e+t*w/H))
              (B*(e+t*w/H)+(r/2)*(e+t*w/H)^2)| := by
  rcases Nat.eq_zero_or_pos order with rfl | hp
  · have hCpos : 0 < |g.coeff 0| := abs_pos.mpr (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using h0)
    obtain ⟨N,hN⟩ := exists_nat_ge (|g.coeff 0|)⁻¹
    refine ⟨N,?_⟩
    intro P C A a hP _ _ ha _ _
    have hPpos : 0<P := by linarith
    have hTwoN : (N:ℝ)≤(2:ℝ)^N := by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
    have hN' : (|g.coeff 0|)⁻¹ ≤ P^(N:ℝ) := by
      rw [Real.rpow_natCast]
      exact hN.trans (hTwoN.trans (pow_le_pow_left₀ (by norm_num) hP N))
    have hLower : P^(-(N:ℝ)) ≤ |g.coeff 0| := by
      rw [Real.rpow_neg hPpos.le]
      exact (inv_le_comm₀ (Real.rpow_pos_of_pos hPpos _) hCpos).mpr hN'
    refine ⟨{0},?_,by simp,?_⟩
    · intro t ht
      have he : t=0 := Finset.mem_singleton.mp ht
      subst t
      exact ⟨le_rfl,ha.le⟩
    · intro w H r B e _ _ _ _ _
      refine ⟨0,by simp,?_,?_⟩
      · simpa using ha.le
      · simpa [homogeneousDeterminant] using hLower
  · exact general_degree_slope_selection_positive g hOrder h0 hp

end PaperI.WideRibbon
