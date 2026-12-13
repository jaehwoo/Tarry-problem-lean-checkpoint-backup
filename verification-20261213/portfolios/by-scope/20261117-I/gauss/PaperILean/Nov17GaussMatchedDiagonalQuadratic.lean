import PaperILean.Nov17GaussReferenceConditions

/-! The quadratic-profile coefficients read in the literal signed strip frame.
This is the diagonal physical Hessian case of the reference comparison. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn

private theorem strip_quadratic_bounds {p q s R : ℝ} (hR : 1≤R)
    (hp : |p|≤R) (hq : |q|≤R) (hs : |s|≤R) :
    |(p+q*s^2)/2|≤R^3 ∧ |q*s|≤R^3 ∧ |q/2|≤R^3 := by
  have hR0 : 0≤R := zero_le_one.trans hR
  have hR1 : R≤R^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : (1:ℕ)≤3)
  have hR2 : R^2≤R^3 := pow_le_pow_right₀ hR (by decide)
  have hs2 : |s|^2≤R^2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hqs2 : |q*s^2|≤R^3 := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ R*R^2 := mul_le_mul hq hs2 (by positivity) hR0
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (|p|+|q*s^2|)/2 := div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)
      _ ≤ _ := by linarith [hp.trans hR1]
  · rw [abs_mul]
    exact (mul_le_mul hq hs (abs_nonneg _) hR0).trans (by simpa only [pow_two] using hR2)
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [hq.trans hR1, show 0≤R^3 by positivity]

/-- If the physical quadratic has no mixed term, its matched-reference
coefficients are bounded uniformly in the signed physical strip direction.
Its determinant ratio retains the sign of the physical Hessian. -/
theorem matched_diagonal_quadratic (dir : Fin 4) (s r d R : ℝ) (hr : r≠0)
    (hR : 1≤R) (hs : |s|≤R) (hd : |d|≤R) (hri : |r⁻¹|≤R) :
    let G := matchedGaussStripReference dir s r 0 hr
    ∃ A B C : ℝ, (∀ u : Tangent, physicalQuadratic r 0 d (G u) = eval u (quadraticGraph A B C)) ∧
      |A|≤R^3 ∧ |B|≤R^3 ∧ |C|≤R^3 ∧ 4*A*C-B^2=d/r := by
  let p : ℝ := if planarDirectionI dir=0 then r⁻¹ else d
  let q : ℝ := if planarDirectionI dir=0 then d else r⁻¹
  have hp : |p|≤R := by unfold p; split <;> assumption
  have hq : |q|≤R := by unfold q; split <;> assumption
  obtain ⟨hA,hB,hC⟩ := strip_quadratic_bounds hR hp hq hs
  refine ⟨(p+q*s^2)/2,q*s,q/2,?_,hA,hB,hC,?_⟩
  · intro u
    rw [matched_diagonal_reference_apply]
    simp only [physicalQuadratic,quadraticGraph,map_add,map_mul,map_pow,eval_C,eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,zero_add,add_zero]
    simp only [stripFirstLinear_apply,p,q]
    fin_cases dir <;>
      norm_num [planarDirectionI,planarDirectionSign] <;>
      field_simp [hr] <;> ring
  · calc
      _ = p*q := by ring
      _ = _ := by
        unfold p q
        split <;> ring

/-- The diagonal pivot and transverse inverse bounds give the conditioned
absolute discriminant bound, for either nonzero Hessian sign. -/
theorem diagonal_discriminant_inverse_bound {r d R : ℝ} (hr : r≠0) (hd : d≠0)
    (hR : 1≤R) (hrB : |r|≤R) (hdB : |d⁻¹|≤R) : (R^2)⁻¹ ≤ |d/r| := by
  have hprod : |r| * |d⁻¹|≤R^2 := by
    rw [pow_two]
    exact mul_le_mul hrB hdB (abs_nonneg _) (zero_le_one.trans hR)
  calc
    _ ≤ (|r| * |d⁻¹|)⁻¹ := inv_anti₀
      (mul_pos (abs_pos.mpr hr) (abs_pos.mpr (inv_ne_zero hd))) hprod
    _ = _ := by rw [abs_div,abs_inv,mul_inv_rev,inv_inv,div_eq_mul_inv]

end PaperI.GaussAtlas
