import PaperILean.Nov17GaussReferenceBasis
import PaperILean.Nov17GaussMatchedDiagonalQuadratic

noncomputable section
namespace PaperI.GaussAtlas

open Set StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped BigOperators

private theorem tangentAxis_norm_le (i : Fin 2) : ‖(Pi.single i 1 : Tangent)‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  simp only [Pi.single_apply]
  split <;> norm_num

private theorem apply_axis_bound (A : Tangent →L[ℝ] Tangent) (i j : Fin 2) :
    |A (Pi.single i 1) j|≤‖A‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ j).trans ((A.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_left (tangentAxis_norm_le i) (norm_nonneg A)))

private theorem dataOfLinear_norm_le (N : ℕ) (hN : 1≤N)
    (ψ G : Tangent →L[ℝ] Tangent) {B : ℝ} (hB : 0≤B)
    (hp : ‖ψ‖≤B) (hg : ‖G‖≤B) : ‖dataOfLinear N hN ψ G‖≤2*B := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    unfold dataOfLinear
    simp only
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin 2, B := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact (apply_axis_bound ψ j i.1).trans hp
        · simpa using hB
      _ = _ := by simp [Fin.sum_univ_two,two_mul]
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact ((apply_axis_bound G i.2 i.1).trans hg).trans (by linarith)

private theorem affineSeedNormZeroMixed {r B R : ℝ} (G : Tangent ≃L[ℝ] Tangent)
    (hR : 1≤R) (hB : 0≤B) (hr : |r|≤R) (hG : ‖(G : Tangent →L[ℝ] Tangent)‖≤B) :
    ‖affineGaussSeedLinear r 0 G‖≤R*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [affineGaussSeedLinear_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hc (i : Fin 2) : |G u i|≤B*‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (((G:Tangent →L[ℝ] Tangent).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
  fin_cases j
  · change |r*G u 0+0*G u 1|≤_
    rw [zero_mul,add_zero,abs_mul]
    exact (mul_le_mul hr (hc 0) (abs_nonneg _) (by linarith)).trans_eq (by ring)
  · change |G u 1|≤_
    exact (hc 1).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB hR) (norm_nonneg _))

/-- One degree-controlled power supplies every matched physical model
direction, Hessian, reference coefficient and atlas datum envelope. -/
theorem matched_stopped_reference_power (k b : ℕ) (hk : 1≤k) :
    ∃ h : ℕ, b≤h ∧ ∀ (P : ℝ), 2≤P →
      let H := P^h
      let B := P^(2*b+1)
      1≤H ∧ 1≤B ∧ 2*B≤H ∧
      ∀ (dir : Fin 4) (s r d : ℝ) (hr : r≠0),
        |s|≤P^b → |r|≤P^b → |r⁻¹|≤P^b → |d|≤P^b → (P^b)⁻¹≤|r*d| →
        let G := matchedGaussStripReference dir s r 0 hr
        let d₀ := affineModelData (2*k) (by omega) r 0 G
        ∃ A B' C : ℝ,
          (∀ u : Tangent, physicalQuadratic r 0 d (G u)=
            MvPolynomial.eval u (quadraticGraph A B' C)) ∧
          |A|≤H ∧ |B'|≤H ∧ |C|≤H ∧ H⁻¹≤|4*A*C-B'^2| ∧
          (∀ i : FullIndex k, ‖referenceBasis k G i‖≤H) ∧
          ‖(G : Tangent →L[ℝ] Tangent)‖≤B ∧
          ‖(G.symm : Tangent →L[ℝ] Tangent)‖≤B ∧ ‖d₀‖+1≤H := by
  obtain ⟨C,hC,e,hBasis⟩ := referenceBasis_polynomial_envelope k
  obtain ⟨a,ha'⟩ := exists_nat_gt C
  have hx (n : ℕ) : (n:ℝ)≤(2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n)]
  have ha := ha'.trans_le (hx a)
  let h := a+(2*b+1)*e+3*b+4
  refine ⟨h,by dsimp [h]; omega,?_⟩
  intro P hP H B
  have hP1 : 1≤P := by linarith
  have hB : 1≤B := one_le_pow₀ hP1
  have hR : 1≤P^b := one_le_pow₀ hP1
  have hPow (n : ℕ) (hn : n≤h) : P^n≤H := pow_le_pow_right₀ hP1 hn
  have hH : 1≤H := one_le_pow₀ hP1
  have hBH : 2*B≤H := by
    have he : 2*B≤P^(2*b+1+1) := by
      rw [pow_succ]
      exact (mul_comm (2:ℝ) B).le.trans (mul_le_mul_of_nonneg_left hP (by linarith))
    exact he.trans (hPow _ (by dsimp [h]; omega))
  refine ⟨hH,hB,hBH,?_⟩
  intro dir s r d hr hs hrr hri hd hrd G d₀
  obtain ⟨hG,hGi⟩ := matched_diagonal_reference_norms dir s r (P^b) hr hR hs hrr hri
  have hGB : 2*(P^b)^2≤B := by
    have hp : (P^b)^2=P^(2*b) := by rw [← pow_mul,Nat.mul_comm b 2]
    dsimp [B]
    rw [hp,pow_succ]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  have hG' := hG.trans hGB
  have hGi' := hGi.trans hGB
  obtain ⟨A,B',C',hQ,hA,hB',hC',hDet⟩ :=
    matched_diagonal_quadratic dir s r d (P^b) hr hR hs hd hri
  have hRun : (P^b)^3≤H := by
    rw [← pow_mul]
    exact hPow _ (by dsimp [h]; omega)
  have hDetLo : H⁻¹≤|d/r| := by
    have hRec : 0 < (P^b)^2 := by positivity
    have hr2 : |r|^2 ≤ (P^b)^2 := pow_le_pow_left₀ (abs_nonneg _) hrr _
    have hm : |r*d| = |d/r| * |r|^2 := by
      rw [abs_mul,abs_div]
      field_simp [abs_ne_zero.mpr hr]
      rw [← sq_abs r]
      ring
    have hh := hrd.trans (hm.le.trans (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)))
    have hInv : (P^(b*3):ℝ)⁻¹ ≤ |d/r| := by
      rw [pow_mul, pow_succ (P^b), mul_inv, mul_comm ((P^b)^2)⁻¹]
      exact (div_le_iff₀ hRec).mpr hh
    have hInvH : H⁻¹≤(P^(b*3):ℝ)⁻¹ :=
      (inv_le_inv₀ (by positivity : 0<H) (by positivity : 0<P^(b*3))).2
        (hPow (b*3) (by dsimp [h]; omega))
    exact hInvH.trans hInv
  have hCpow : C≤P^a :=
    ha.le.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP a)
  have hBasisH (i : FullIndex k) : ‖referenceBasis k G i‖≤H := by
    refine (hBasis B hB G hGi' i).trans ((mul_le_mul_of_nonneg_right hCpow (by positivity)).trans ?_)
    dsimp [B]
    rw [← pow_mul,← pow_add]
    exact hPow _ (by dsimp [h]; omega)
  have hDatum : ‖d₀‖+1≤H := by
    have he : ‖d₀‖ ≤ 2*(P^b*B) := dataOfLinear_norm_le _ _ _ _ (by positivity)
      (affineSeedNormZeroMixed G hR (by linarith) hrr hG')
      (hG'.trans (le_mul_of_one_le_left (by linarith) hR))
    have hPB : 1≤P^b*B := one_le_mul_of_one_le_of_one_le hR hB
    calc
      _ ≤ 2*(P^b*B)+1 := add_le_add_right he _
      _ ≤ (P^2)*(P^b*B) := by nlinarith [show (4:ℝ)≤P^2 by nlinarith]
      _ ≤ H := by dsimp [B]; rw [← pow_add,← pow_add]; exact hPow _ (by dsimp [h]; omega)
  exact ⟨A,B',C',hQ,hA.trans hRun,hB'.trans hRun,hC'.trans hRun,
    hDet ▸ hDetLo,hBasisH,hG',hGi',hDatum⟩

end PaperI.GaussAtlas
