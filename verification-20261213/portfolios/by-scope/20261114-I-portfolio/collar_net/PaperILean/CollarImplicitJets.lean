import PaperILean.CollarJetCalculus
import PaperILean.OriginalNormalImplicitFunction

namespace PaperI.CollarNet

open Filter Function Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eval_norm_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (v : F) :
    ‖ContinuousLinearMap.apply ℝ G v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro T
  rw [ContinuousLinearMap.apply_apply, mul_comm]
  exact T.le_opNorm v

private theorem restrict_norm_le :
    ‖(ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  change ‖T.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ 1 * ‖T‖
  rw [one_mul]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simp

omit [NormedSpace ℝ E] in
private theorem inr_norm_le : ‖((0, 1) : E × ℝ)‖ ≤ 1 := by simp

def partialU (g : E × ℝ → ℝ) (z : E × ℝ) : ℝ := fderiv ℝ g z (0,1)

private def partialX (g : E × ℝ → ℝ) (z : E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem partialU_bound {N : ℕ} {g : E × ℝ → ℝ} {B : ℝ}
    (hgs : ContDiffAt ℝ (↑N+1) g 0) (hg : JetLE (N+1) g 0 B) :
    JetLE N (partialU g) 0 B := by
  apply (((hg.fderiv).post (ContinuousLinearMap.apply ℝ ℝ (0,1))
    (hgs.fderiv_right le_rfl)).mono ?_)
  exact mul_le_of_le_one_left ((norm_nonneg _).trans hg.value)
    ((eval_norm_le _).trans inr_norm_le)

private theorem partialX_bound {N : ℕ} {g : E × ℝ → ℝ} {B : ℝ}
    (hgs : ContDiffAt ℝ (↑N+1) g 0) (hg : JetLE (N+1) g 0 B) :
    JetLE N (partialX g) 0 B := by
  let A := (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)
  apply (((hg.fderiv).post A (hgs.fderiv_right le_rfl)).mono ?_)
  exact mul_le_of_le_one_left ((norm_nonneg _).trans hg.value) (restrict_norm_le (E := E))

private theorem implicit_deriv_identity {N : ℕ} {g : E × ℝ → ℝ} {u : E → ℝ}
    (hgs : ContDiffAt ℝ (↑N+1) g 0) (hus : ContDiffAt ℝ (↑N+1) u 0)
    (hu₀ : u 0 = 0) (hzero : ∀ᶠ x in 𝓝 (0:E), g (x,u x)=0)
    (hp : partialU g 0 ≠ 0) :
    fderiv ℝ u =ᶠ[𝓝 (0:E)] fun x => -(partialU g (x,u x))⁻¹ • partialX g (x,u x) := by
  let p : E → E × ℝ := fun x => (x,u x)
  have hp₀ : p 0 = 0 := by simp [p, hu₀]
  have hpct : ContinuousAt p 0 := continuousAt_id.prodMk hus.continuousAt
  have hpivct : ContinuousAt (partialU g) (0:E × ℝ) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0,1):E×ℝ)).continuous.continuousAt.comp
      (hgs.fderiv_right (m := N) le_rfl).continuousAt)
  have hpiv : ∀ᶠ x in 𝓝 (0:E), partialU g (p x) ≠ 0 := by
    have hc := hpivct.comp_of_eq hpct hp₀
    have hm : (partialU g ∘ p) 0 ∈ {r : ℝ | r ≠ 0} := by
      simpa only [Set.mem_setOf_eq, comp_apply, hp₀] using hp
    exact hc.preimage_mem_nhds (isOpen_ne.mem_nhds hm)
  have hdiffU : ∀ᶠ x in 𝓝 (0:E), DifferentiableAt ℝ u x :=
    (hus.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have hdiffG₀ : ∀ᶠ z in 𝓝 (0:E × ℝ), DifferentiableAt ℝ g z :=
    (hgs.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have hdiffG : ∀ᶠ x in 𝓝 (0:E), DifferentiableAt ℝ g (p x) := by
    rw [← hp₀] at hdiffG₀
    exact hpct.eventually hdiffG₀
  have hz : ∀ᶠ x in 𝓝 (0:E), g ∘ p =ᶠ[𝓝 x] (fun _ => 0) := hzero.eventually_nhds
  filter_upwards [hpiv, hdiffU, hdiffG, hz] with x hx huv hgv hzx
  have hpg : HasFDerivAt (g ∘ p)
      ((fderiv ℝ g (p x)).comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x))) x :=
    hgv.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk huv.hasFDerivAt)
  have hconst : HasFDerivAt (g ∘ p) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hzx
  have hele : (fderiv ℝ g (p x)).comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x)) = 0 :=
    hpg.unique hconst
  ext v
  have h := congrArg (fun T : E →L[ℝ] ℝ => T v) hele
  change (fderiv ℝ g (p x)) (v, (fderiv ℝ u x) v) = 0 at h
  have hv : (v, (fderiv ℝ u x) v) = (v,0) + ((fderiv ℝ u x) v) • (0,1) := by simp
  rw [hv, map_add, map_smul] at h
  change partialX g (p x) v + (fderiv ℝ u x) v * partialU g (p x) = 0 at h
  change (fderiv ℝ u x) v = -(partialU g (p x))⁻¹ * partialX g (p x) v
  have hpiv' : partialU g (p x) ≠ 0 := hx
  field_simp [hpiv']
  linarith

private theorem implicit_deriv_jet_bound {N : ℕ} {g : E × ℝ → ℝ} {u : E → ℝ} {M B : ℝ}
    (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hgs : ContDiffAt ℝ (↑N+1) g 0) (hus : ContDiffAt ℝ (↑N+1) u 0)
    (hu₀ : u 0 = 0) (hzero : ∀ᶠ x in 𝓝 (0:E), g (x,u x)=0)
    (gp : partialU g 0 ≠ 0) (gpi : |(partialU g 0)⁻¹| ≤ M)
    (hg : JetLE (N+1) g 0 M) (hu : JetLE N u 0 B) :
    JetLE N (fderiv ℝ u) 0
      ((2:ℝ)^N * (partitionBound N * (N.factorial * M^(N+1)) * (partitionBound N * M * B^N)^N) *
        (partitionBound N * M * B^N)) := by
  let p : E → E × ℝ := fun x => (x,u x)
  have hp₀ : p 0 = 0 := by simp [p, hu₀]
  have hurs := hus.of_le (show (N : WithTop ℕ∞) ≤ ↑N+1 by simp)
  have hps : ContDiffAt ℝ N p 0 := contDiffAt_id.prodMk hurs
  have hpj : JetLE N p 0 B :=
    (JetLE.linear (A := ContinuousLinearMap.id ℝ E) ((ContinuousLinearMap.norm_id_le).trans hB)).prodMk
      contDiffAt_id hurs hu
  let U : E × ℝ → ℝ := partialU g
  let X : E × ℝ → E →L[ℝ] ℝ := partialX g
  have hUs : ContDiffAt ℝ N U 0 := (ContinuousLinearMap.apply ℝ ℝ ((0,1):E×ℝ)).contDiff.contDiffAt.comp 0
    (hgs.fderiv_right le_rfl)
  have hXs : ContDiffAt ℝ N X 0 :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.contDiffAt.comp 0
      (hgs.fderiv_right le_rfl)
  have hU : JetLE N U 0 M := partialU_bound hgs hg
  have hX : JetLE N X 0 M := partialX_bound hgs hg
  have hUp : JetLE N (U ∘ p) 0 (partitionBound N * M * B^N) :=
    hpj.comp hps (hp₀ ▸ hUs) (hp₀ ▸ hU) hB
  have hXp : JetLE N (X ∘ p) 0 (partitionBound N * M * B^N) :=
    hpj.comp hps (hp₀ ▸ hXs) (hp₀ ▸ hX) hB
  have hUpS : ContDiffAt ℝ N (U ∘ p) 0 := (hp₀ ▸ hUs).comp 0 hps
  have hXpS : ContDiffAt ℝ N (X ∘ p) 0 := (hp₀ ▸ hXs).comp 0 hps
  have hUp0 : (U ∘ p) 0 ≠ 0 := by simpa only [comp_apply, hp₀] using gp
  have hUpi : |((U ∘ p) 0)⁻¹| ≤ M := by simpa only [comp_apply, hp₀] using gpi
  have hbase : 1 ≤ partitionBound N * M * B^N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_partitionBound _) hM)
      (one_le_pow₀ hB)
  have hj := hUp.inv hUpS hbase hM hUp0 hUpi
  have hji := hUpS.inv hUp0
  have hprod := (hj.neg hji).bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    ContinuousLinearMap.opNorm_lsmul_le hji.neg hXpS hXp
  exact hprod.congr (implicit_deriv_identity hgs hus hu₀ hzero gp)

/-- Polynomial bounds for every finite jet of a centered scalar implicit root. -/
def implicitBound (M : ℝ) : ℕ → ℝ := Nat.rec 1 fun N B =>
  B + (2:ℝ)^N * (partitionBound N * (N.factorial * M^(N+1)) * (partitionBound N * M * B^N)^N) *
    (partitionBound N * M * B^N)

theorem one_le_implicitBound {M : ℝ} (hM : 1 ≤ M) (N : ℕ) : 1 ≤ implicitBound M N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold implicitBound at ⊢
    have hP := zero_le_one.trans (one_le_partitionBound N)
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem implicitJetBound {N : ℕ} {g : E × ℝ → ℝ} {u : E → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hgs : ContDiffAt ℝ N g 0) (hus : ContDiffAt ℝ N u 0) (hu₀ : u 0 = 0)
    (hzero : ∀ᶠ x in 𝓝 (0:E), g (x,u x)=0)
    (gp : partialU g 0 ≠ 0) (gpi : |(partialU g 0)⁻¹| ≤ M)
    (hg : JetLE N g 0 M) : JetLE N u 0 (implicitBound M N) := by
  induction N with
  | zero =>
    intro i hi
    have he : i=0 := by omega
    subst i
    simp [norm_iteratedFDeriv_zero, hu₀, implicitBound]
  | succ N ih =>
    have hle := coe_order_le (Nat.le_succ N)
    have hj := ih (hgs.of_le hle) (hus.of_le hle) (hg.lower (Nat.le_succ N))
    have hN : (↑(N+1) : WithTop ℕ∞) = ↑N + 1 := by push_cast; rfl
    rw [hN] at hgs hus
    have hd := implicit_deriv_jet_bound hM (one_le_implicitBound hM N) hgs hus hu₀ hzero gp gpi hg hj
    intro i hi
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, hu₀, norm_zero]
      exact zero_le_one.trans (one_le_implicitBound hM _)
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv]
      have h := hd i (Nat.le_of_succ_le_succ hi)
      exact h.trans (le_add_of_nonneg_left (zero_le_one.trans (one_le_implicitBound hM N)))

theorem exists_implicitJetBound [CompleteSpace E] {N : ℕ} {g : E × ℝ → ℝ} {M : ℝ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hgs : ContDiffAt ℝ N g 0) (hg₀ : g 0 = 0)
    (gp : partialU g 0 ≠ 0) (gpi : |(partialU g 0)⁻¹| ≤ M)
    (hg : JetLE N g 0 M) :
    ∃ u : E → ℝ, u 0 = 0 ∧ ContDiffAt ℝ N u 0 ∧ JetLE N u 0 (implicitBound M N) ∧
      (∀ᶠ x in 𝓝 (0:E), g (x,u x) = 0) := by
  let a := partialU g 0
  let e : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv :=
        { toFun := fun x => a * x
          invFun := fun x => a⁻¹ * x
          left_inv := fun x => by dsimp [a]; field_simp [gp]
          right_inv := fun x => by dsimp [a]; field_simp [gp]
          map_add' := fun x y => mul_add a x y
          map_smul' := fun r x => by simp only [RingHom.id_apply, smul_eq_mul]; ring }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hd := (hgs.differentiableAt (by exact_mod_cast hN)).hasFDerivAt
  have hin : HasFDerivAt (fun t : ℝ => ((0:E),t)) (ContinuousLinearMap.inr ℝ E ℝ) 0 :=
    (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
  have he : (e : ℝ →L[ℝ] ℝ) = (fderiv ℝ g 0).comp (ContinuousLinearMap.inr ℝ E ℝ) := by
    apply ContinuousLinearMap.ext
    intro t
    change a * t = (fderiv ℝ g 0) (0,t)
    have ht : ((0:E),t) = t • ((0,1):E×ℝ) := by simp
    rw [ht, map_smul]
    change a * t = t * a
    ring
  have hpart : HasFDerivAt (fun t : ℝ => g ((0:E),t)) (e : ℝ →L[ℝ] ℝ) 0 := by
    rw [he]
    exact hd.comp 0 hin
  obtain ⟨u,hu₀,hus,hzero,_⟩ := PaperI.original_parameter_local_zero g (0:E) (0:ℝ)
    N (by exact_mod_cast hN) hgs hg₀ e hpart
  exact ⟨u,hu₀,hus,implicitJetBound hM hgs hus hu₀ hzero gp gpi hg,hzero⟩

/-- A function identically zero on the parameter plane has its finite jets
controlled by those of its transverse derivative. -/
theorem vanishing_plane_jet {N : ℕ} {h : E × ℝ → ℝ} {B : ℝ}
    (hs : ContDiffAt ℝ (↑N+1) h 0) (hz : ∀ x : E, h (x,0) = 0)
    (hf : JetLE N (partialU h) 0 B) : JetLE (N+1) h 0 ((2:ℝ)^(N+1) * B) := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans hf.value
  intro m hm
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero, show (0:E×ℝ)=(0,0) from rfl, hz, norm_zero]
    positivity
  | succ i =>
    have hi : i ≤ N := Nat.le_of_succ_le_succ hm
    let T := iteratedFDeriv ℝ (i+1) h 0
    let e : E×ℝ := (0,1)
    let I := ContinuousLinearMap.inl ℝ E ℝ
    have hzT (v : Fin (i+1) → E) : T (I ∘ v) = 0 := by
      have hleft : h ∘ I = fun _ : E => (0:ℝ) := funext hz
      have heq := linear_pre_iterated (N := N+1) (i := i+1) I
        (y := (0:E)) (by simpa [Nat.cast_add] using hs) hm
      rw [hleft, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply] at heq
      have he := congrArg (fun S : E [×(i+1)]→L[ℝ] ℝ => S v) heq
      exact he.symm
    change ‖T‖ ≤ _
    apply T.opNorm_le_bound (by positivity)
    intro v
    by_cases hv : ∃ j, v j = 0
    · obtain ⟨j,hj⟩ := hv
      rw [T.map_coord_zero j hj, norm_zero]
      positivity
    · push_neg at hv
      let w : Fin (i+1) → E×ℝ := fun j => ‖v j‖⁻¹ • v j
      have hw (j : Fin (i+1)) : ‖w j‖ ≤ 1 := by
        have hj : ‖v j‖ ≠ 0 := norm_ne_zero_iff.mpr (hv j)
        simp [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hj]
      have hvw : v = fun j => ‖v j‖ • w j := by
        ext j : 1
        exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hv j)) _).symm
      have hnorm : ‖T w‖ ≤ (2:ℝ)^(N+1) * B := by
        let b : Fin (i+1) → Bool → E×ℝ := fun j t => if t then e else I (w j).1
        let a : Fin (i+1) → Bool → ℝ := fun j t => if t then (w j).2 else 1
        have hb (j : Fin (i+1)) (t : Bool) : ‖b j t‖ ≤ 1 := by
          cases t
          · simpa [b,I] using (norm_fst_le _).trans (hw j)
          · exact inr_norm_le
        have ha (j : Fin (i+1)) (t : Bool) : ‖a j t‖ ≤ 1 := by
          cases t
          · simp [a]
          · exact (norm_snd_le _).trans (hw j)
        have he : w = fun j => ∑ t : Bool, a j t • b j t := by
          ext j : 1
          simp [Fintype.sum_bool, a, b, e, I, add_comm]
        rw [he]
        change ‖T.toMultilinearMap (fun j => ∑ t, a j t • b j t)‖ ≤ _
        rw [T.toMultilinearMap.map_sum (fun j t => a j t • b j t)]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : Fin (i+1) → Bool, B := by
            apply Finset.sum_le_sum
            intro c _
            change ‖T (fun j => a j (c j) • b j (c j))‖ ≤ B
            rw [T.map_smul_univ, norm_smul, norm_prod]
            have hap : ∏ j, ‖a j (c j)‖ ≤ 1 := by
              simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin (i+1) => (1:ℝ))
                (fun _ _ => norm_nonneg _) (fun j _ => ha j (c j))
            apply (mul_le_of_le_one_left (norm_nonneg _) hap).trans
            by_cases hc : ∃ j, c j = true
            · obtain ⟨j,hj⟩ := hc
              let v' := fun r => b r (c r)
              let σ := Equiv.swap j (Fin.last i)
              have heq : T (v' ∘ σ) = T v' := by
                exact collarIteratedPerm (N := N+1) (by simpa [Nat.cast_add] using hs) hm v' σ
              rw [← heq]
              have hl : (v' ∘ σ) (Fin.last i) = e := by simp [v', σ, hj, b]
              have hdiff := (hs.fderiv_right (m := N) le_rfl)
              have heval := (ContinuousLinearMap.apply ℝ ℝ e).iteratedFDeriv_comp_left hdiff (coe_order_le hi)
              have heval' := congrArg (fun S : (E×ℝ) [×i]→L[ℝ] ℝ => S (Fin.init (v' ∘ σ))) heval
              change iteratedFDeriv ℝ i (partialU h) 0 (Fin.init (v' ∘ σ)) =
                iteratedFDeriv ℝ i (fderiv ℝ h) 0 (Fin.init (v' ∘ σ)) e at heval'
              rw [show T = iteratedFDeriv ℝ (i+1) h 0 from rfl, iteratedFDeriv_succ_apply_right, hl]
              change ‖_‖ ≤ _
              rw [← heval']
              refine ((iteratedFDeriv ℝ i (partialU h) 0).le_opNorm _).trans ?_
              have hpr : (∏ j, ‖Fin.init (v' ∘ σ) j‖) ≤ 1 := by
                simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin i => (1:ℝ))
                  (fun _ _ => norm_nonneg _) (fun j _ => hb _ _)
              exact (mul_le_of_le_one_right (norm_nonneg _) hpr).trans (hf _ hi)
            · push_neg at hc
              have hc' (j) : c j = false := Bool.eq_false_of_not_eq_true (hc j)
              simp_rw [hc']
              have heq : (fun j => b j false) = I ∘ fun j => (w j).1 := rfl
              rw [heq, hzT, norm_zero]
              exact hB
          _ = (2:ℝ)^(i+1) * B := by simp [Fintype.card_fun]
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hB
      have hscale := T.map_smul_univ (fun j => ‖v j‖) w
      rw [← hvw] at hscale
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm (by positivity)

end
end PaperI.CollarNet
