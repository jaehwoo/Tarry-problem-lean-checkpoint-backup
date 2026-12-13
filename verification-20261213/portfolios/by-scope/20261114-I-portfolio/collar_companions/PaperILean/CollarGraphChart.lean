import PaperILean.CollarPolynomialGrowth

namespace PaperI.CollarNet
open Filter Function Set
open scoped ContDiff Topology
noncomputable section

def inverseCollarLin (T : Seed) (x : CollarPlane) : CollarPlane :=
  ((x.1-T.d 0*x.2)/(T.jac 0),(deriv T.a 0*x.2-deriv T.b 0*x.1)/(T.jac 0))

theorem conditioned_linear_chart {S : Seed} {ρ ν : ℝ} (hρ : ρ ≤ 1/8) (hν : |ν| ≤ 1)
    (hS : atlasLinearFit S ν ρ) (hJ : (1/2:ℝ) ≤ S.jac 0) :
    (∀ x, inverseCollarLin S (collarLin S x)=x ∧ collarLin S (inverseCollarLin S x)=x) ∧
    (∀ x, ‖collarLin S x‖ ≤ 3*‖x‖ ∧ ‖inverseCollarLin S x‖ ≤ 5*‖x‖) := by
  have hJ0 : S.jac 0 ≠ 0 := ne_of_gt (by linarith)
  have hJe : S.jac 0 = deriv S.a 0 - S.d 0*deriv S.b 0 := by simp [Seed.jac]
  have ha : |deriv S.a 0| ≤ 9/8 := by
    rw [show deriv S.a 0=(deriv S.a 0-1)+1 by ring]
    exact (abs_add_le _ _).trans (by simp; linarith [hS.1])
  have hb : |deriv S.b 0| ≤ 9/8 := by
    rw [show deriv S.b 0=(deriv S.b 0-ν)+ν by ring]
    exact (abs_add_le _ _).trans (by linarith [hS.2.1])
  have hd : |S.d 0| ≤ 1/8 := hS.2.2.trans hρ
  constructor
  · intro x
    constructor <;> apply Prod.ext <;> simp only [inverseCollarLin,collarLin]
    all_goals field_simp [hJ0] <;> rw [hJe] <;> ring
  · intro x
    have h₁ : |x.1| ≤ ‖x‖ := norm_fst_le x
    have h₂ : |x.2| ≤ ‖x‖ := norm_snd_le x
    have ht : 0 ≤ ‖x‖ := norm_nonneg _
    constructor
    · change max |deriv S.a 0*x.1+S.d 0*x.2| |deriv S.b 0*x.1+x.2| ≤ 3*‖x‖
      apply max_le_iff.mpr
      constructor
      · apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        exact (add_le_add (mul_le_mul ha h₁ (abs_nonneg _) (by norm_num))
          (mul_le_mul hd h₂ (abs_nonneg _) (by norm_num))).trans (by linarith)
      · apply (abs_add_le _ _).trans
        rw [abs_mul]
        exact (add_le_add (mul_le_mul hb h₁ (abs_nonneg _) (by norm_num)) h₂).trans (by linarith)
    · change max |(x.1-S.d 0*x.2)/(S.jac 0)| |(deriv S.a 0*x.2-deriv S.b 0*x.1)/(S.jac 0)| ≤ 5*‖x‖
      apply max_le_iff.mpr
      have hpos : 0 < S.jac 0 := by linarith
      constructor
      · rw [abs_div,abs_of_pos hpos]
        apply (div_le_iff₀ hpos).mpr
        apply (abs_sub _ _).trans
        rw [abs_mul]
        have hn := add_le_add h₁ (mul_le_mul hd h₂ (abs_nonneg _) (by norm_num))
        nlinarith [mul_nonneg ht (sub_nonneg.mpr hJ)]
      · rw [abs_div,abs_of_pos hpos]
        apply (div_le_iff₀ hpos).mpr
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_mul]
        have hn := add_le_add (mul_le_mul ha h₂ (abs_nonneg _) (by norm_num))
          (mul_le_mul hb h₁ (abs_nonneg _) (by norm_num))
        nlinarith [mul_nonneg ht (sub_nonneg.mpr hJ)]

/-- Graph windows of every required finite order follow from the already
conditioned pivot of the original equation, using the same scalar-root estimate. -/
theorem original_graph_windows {N : ℕ} {g : CollarPlane×ℝ→ℝ} {c : CollarPlane→ℝ} {M : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hgs : ContDiffAt ℝ N g 0) (hc : ContinuousAt c 0)
    (hc₀ : c 0=0) (he : ∀ᶠ x in 𝓝 (0:CollarPlane), g (x,c x)=0)
    (hp : partialU g 0≠0) (hpi : |(partialU g 0)⁻¹| ≤ M) (hgj : JetLE N g 0 M) :
    ContDiffAt ℝ N c 0 ∧ JetLE N c 0 (implicitBound M N) := by
  let a := partialU g 0
  let e : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv :=
        { toFun := fun x => a*x
          invFun := fun x => a⁻¹*x
          left_inv := fun x => by dsimp [a]; field_simp [hp]
          right_inv := fun x => by dsimp [a]; field_simp [hp]
          map_add' := fun x y => mul_add a x y
          map_smul' := fun r x => by simp only [RingHom.id_apply,smul_eq_mul]; ring }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hd := (hgs.differentiableAt (by exact_mod_cast hN)).hasFDerivAt
  have hin : HasFDerivAt (fun t : ℝ => ((0:CollarPlane),t)) (ContinuousLinearMap.inr ℝ CollarPlane ℝ) 0 :=
    (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
  have hlin : (e : ℝ→L[ℝ] ℝ) = (fderiv ℝ g 0).comp (ContinuousLinearMap.inr ℝ CollarPlane ℝ) := by
    apply ContinuousLinearMap.ext
    intro t
    change a*t = (fderiv ℝ g 0) (0,t)
    have ht : ((0:CollarPlane),t) = t • ((0,1):CollarPlane×ℝ) := by simp
    rw [ht,map_smul]; exact mul_comm _ _
  have hg' : HasFDerivAt (fun t : ℝ => g ((0:CollarPlane),t)) (e : ℝ→L[ℝ] ℝ) 0 := by
    rw [hlin]; exact hd.comp 0 hin
  have hg0 : g 0=0 := by simpa [hc₀] using he.self_of_nhds
  obtain ⟨d,hd₀,hds,hdz,hdu⟩ := PaperI.original_parameter_local_zero g (0:CollarPlane) (0:ℝ)
    N (by exact_mod_cast hN) hgs hg0 e hg'
  have hcont : ContinuousAt (fun x : CollarPlane => (x,c x)) 0 := continuousAt_id.prodMk hc
  have hcont₀ : (fun x : CollarPlane => (x,c x)) 0 = ((0:CollarPlane),(0:ℝ)) := by simp [hc₀]
  rw [←hcont₀] at hdu
  have hEq : c =ᶠ[𝓝 (0:CollarPlane)] d := by
    filter_upwards [hcont.eventually hdu,he] with x hx hz
    exact hx hz
  exact ⟨hds.congr_of_eventuallyEq hEq,(implicitJetBound hM hgs hds hd₀ hdz hp hpi hgj).congr hEq⟩

end
end PaperI.CollarNet
