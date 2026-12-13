import PaperILean.GaussAtlasSeed

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open BinaryExternalJetTransport
  (iteratedFDeriv_comp_of_contDiffAt taylorComp_congr_to_order)

/-- Substitution preserves congruence modulo a power of the longitudinal variable. -/
theorem substitute_longitudinal_dvd {σ : Type} (p : MvPolynomial σ ℝ)
    (q r : σ → BiPoly) (s : ℕ)
    (h : ∀ a, X (0 : Fin 2) ^ s ∣ q a - r a) :
    X (0 : Fin 2) ^ s ∣ aeval q p - aeval r p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp₁ hp₂
  | mul_X p a hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    have expand :
        aeval q p * q a - aeval r p * r a =
          (aeval q p - aeval r p) * q a + aeval r p * (q a - r a) := by
      ring
    rw [expand]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h a) _)

private theorem coeff_vanishes_below_longitudinal_power (s i j : ℕ)
    (hi : i < s) (p : BiPoly) (hp : X (0 : Fin 2) ^ s ∣ p) :
    coeff (rowExponent i j) p = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  split_ifs with h
  · have h0 : s ≤ i := by simpa [rowExponent, QuadraticGridRestriction.rowExponent] using h (0 : Fin 2)
    exact (Nat.not_le_of_gt hi h0).elim
  · rfl

private theorem composed_spatialTaylorCoeff_eq {N i j : ℕ}
    (hij : i+j ≤ N) (f : Tangent → ℝ) (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (p : Fin 2 → BiPoly) (hp : (fun a : Fin 2 => eval (0 : Tangent) (p a)) = 0) :
    spatialTaylorCoeff i j (fun x => f (fun a => eval x (p a))) =
      coeff (rowExponent i j) (aeval p (tangentTaylorPolynomial N f)) := by
  let g : Tangent → Tangent := fun x a => eval x (p a)
  let P := tangentTaylorPolynomial N f
  let v : Tangent → ℝ := fun x => eval x P
  have hg : ContDiffAt ℝ (i+j : ℕ) g 0 := by
    apply (contDiff_pi.mpr fun a => BinaryExternalJetTransport.contDiff_evalPolynomial (p a) _).contDiffAt
  have horder : ((i+j : ℕ) : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by exact_mod_cast hij
  have hfn : ContDiffAt ℝ (i+j : ℕ) f (g 0) := by
    rw [show g 0 = 0 from hp]
    exact hf.of_le horder
  have hv : ContDiffAt ℝ (i+j : ℕ) v (g 0) :=
    (BinaryExternalJetTransport.contDiff_evalPolynomial P _).contDiffAt
  have hcomp : iteratedFDeriv ℝ (i+j) (v ∘ g) 0 = iteratedFDeriv ℝ (i+j) (f ∘ g) 0 := by
    rw [iteratedFDeriv_comp_of_contDiffAt 0 hv hg,
      iteratedFDeriv_comp_of_contDiffAt 0 hfn hg]
    exact taylorComp_congr_to_order _ _ _ _ _ (fun n hn => by
      change iteratedFDeriv ℝ n v (g 0) = iteratedFDeriv ℝ n f (g 0)
      rw [show g 0 = 0 from hp]
      exact tangentTaylorPolynomial_derivative N f hf n (hn.trans hij)) (fun _ _ => rfl)
  have hval : (fun x : Tangent => eval x (aeval p P)) = v ∘ g := by
    funext x
    rw [MvPolynomial.map_aeval]
    have hc : (eval x).comp (algebraMap ℝ BiPoly) = RingHom.id ℝ := by
      ext a
      exact eval_C a
    rw [hc]
    rfl
  rw [← spatialTaylorCoeff_eval, hval, spatialTaylorCoeff, spatialTaylorCoeff, hcomp]
  rfl

/-- The coefficient with long index below the seed displacement order is
unchanged for any smooth scalar on the common centered seed. -/
theorem spatialTaylorCoeff_congr_longitudinal_prefix {N s i j : ℕ}
    (hij : i+j ≤ N) (hi : i<s)
    (f : Tangent → ℝ) (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (p q : Fin 2 → BiPoly)
    (hp : (fun a : Fin 2 => eval (0 : Tangent) (p a)) = 0)
    (hq : (fun a : Fin 2 => eval (0 : Tangent) (q a)) = 0)
    (hseed : ∀ a, X (0 : Fin 2) ^ s ∣ p a - q a) :
    spatialTaylorCoeff i j (fun x => f (fun a => eval x (p a))) =
      spatialTaylorCoeff i j (fun x => f (fun a => eval x (q a))) := by
  rw [composed_spatialTaylorCoeff_eq hij f hf p hp,
    composed_spatialTaylorCoeff_eq hij f hf q hq]
  have hd := substitute_longitudinal_dvd (tangentTaylorPolynomial N f) p q s hseed
  have hz := coeff_vanishes_below_longitudinal_power s i j hi _ hd
  rwa [coeff_sub, sub_eq_zero] at hz

end PaperI.StrongAtlas

namespace PaperI.GaussAtlas

open Filter MvPolynomial StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Topology ContDiff

/-- The ordinary atlas is unchanged through the whole ambient coefficient
germ when only terms of longitudinal order greater than k change. -/
theorem fullGaussAtlas_grid_longitudinal_prefix {k m : ℕ}
    (C Y : FullCoefficients k × Tangent → ℝ)
    (p q : Fin 2 → BiPoly) (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k)
    (hp : (fun a : Fin 2 => eval (0 : Tangent) (p a)) = 0)
    (hq : (fun a : Fin 2 => eval (0 : Tangent) (q a)) = 0)
    (hseed : ∀ a, X (0 : Fin 2) ^ (k+1) ∣ p a - q a)
    (hY0 : Y (F,0) = 0)
    (hY : ContDiffAt ℝ (2*k : ℕ) Y (F,0))
    (hC : ContDiffAt ℝ (2*k : ℕ) C (F,0)) :
    fullGaussAtlas k m false C Y (fun x a => eval x (p a)) G =ᶠ[𝓝 F]
      fullGaussAtlas k m false C Y (fun x a => eval x (q a)) G := by
  have hT : Tendsto (fun x : FullCoefficients k => (x,(0 : Tangent))) (𝓝 F) (𝓝 (F,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have hZY : sectionGaussY Y F (0 : Tangent) = 0 := by
    ext i
    fin_cases i <;> simp [sectionGaussY,hY0]
  let L : FullCoefficients k → FullCoefficients k × Tangent :=
    fun a => (a,sectionGaussY Y a 0)
  have hLcont : ContinuousAt L F := by
    have h : ContinuousAt (fun a : FullCoefficients k × Tangent => sectionGaussY Y a.1 a.2) (F,0) :=
      (sectionGaussY_joint_contDiffAt Y id F contDiffAt_id hY).continuousAt
    exact continuousAt_id.prodMk
      (h.comp (f := fun a : FullCoefficients k => (a,(0:Tangent))) hT)
  have hL : Tendsto L (𝓝 F) (𝓝 (F,0)) := by
    simpa only [ContinuousAt,L,hZY] using hLcont
  have hn : ((2*k : ℕ) : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞) := by
    intro he
    exact ENat.coe_ne_top _ (WithTop.coe_inj.mp he)
  filter_upwards [hT.eventually (hY.eventually hn),hL.eventually (hC.eventually hn)]
    with J hYJ hCJ
  ext a
  unfold fullGaussAtlas rowGerm
  split
  · rfl
  · let f : Tangent → ℝ := fun u => gaussScalarInSeed a.1.val C Y id (J,u)
    have hd := gaussScalarInSeed_contDiffAt a.1.val C Y id J contDiffAt_id hYJ hCJ
    have hf : ContDiffAt ℝ (2*k : ℕ) f 0 :=
      hd.comp (0 : Tangent) (contDiffAt_const.prodMk contDiffAt_id)
    have hindices : (rowPair false a).1 ≤ k-2*a.1.val ∧ (rowPair false a).2 ≤ k-2*a.1.val :=
      rowPair_bounds false a
    exact spatialTaylorCoeff_congr_longitudinal_prefix (rowPair_totalOrder false a)
      (by omega) f hf p q hp hq hseed

end PaperI.GaussAtlas
