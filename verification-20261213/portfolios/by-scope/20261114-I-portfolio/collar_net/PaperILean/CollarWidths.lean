import PaperILean.CollarCoordinateMap

namespace PaperI.CollarNet

open Filter Function Set
open scoped BigOperators ContDiff Topology

noncomputable section

def axis (b : Bool) : CollarPlane := if b then (0,1) else (1,0)

@[simp] theorem axis_false : axis false = (1,0) := rfl
@[simp] theorem axis_true : axis true = (0,1) := rfl
@[simp] theorem axis_norm (b : Bool) : ‖axis b‖ = 1 := by cases b <;> simp [axis]

def axisJet (f : CollarPlane → ℝ) (n : ℕ) (v : Fin n → Bool) : ℝ :=
  iteratedFDeriv ℝ n f 0 (axis ∘ v)

def horizontalCount {n : ℕ} (v : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => v i=false).card

def boundedWidth (N : ℕ) (f : CollarPlane → ℝ) (L M : ℝ) : Prop :=
  ∀ i ≤ N, ∀ b : Fin i → Bool, |axisJet f i b| * L^(horizontalCount b) ≤ M

def criticalWidth (N : ℕ) (f : CollarPlane → ℝ) (L M : ℝ) : Prop :=
  ∀ i ≤ N, 1 ≤ i → ∀ b : Fin i → Bool,
    |axisJet f i b| * L^(if ∀ j, b j=false then i-1 else horizontalCount b) ≤ M

theorem boundedWidth_mono {N : ℕ} {f : CollarPlane→ℝ} {L M M' : ℝ}
    (h : boundedWidth N f L M) (hle : M ≤ M') : boundedWidth N f L M' :=
  fun i hi b => (h i hi b).trans hle

theorem criticalWidth_mono {N : ℕ} {f : CollarPlane→ℝ} {L M M' : ℝ}
    (h : criticalWidth N f L M) (hle : M ≤ M') : criticalWidth N f L M' :=
  fun i hi h0 b => (h i hi h0 b).trans hle

theorem axisJet_eventuallyEq {f g : CollarPlane→ℝ} (h : f =ᶠ[𝓝 (0:CollarPlane)] g)
    (i : ℕ) (b : Fin i→Bool) : axisJet f i b=axisJet g i b := by
  have he : f =ᶠ[𝓝[Set.univ] (0:CollarPlane)] g := by simpa using h
  have hh := he.iteratedFDerivWithin_eq (𝕜:=ℝ) h.eq_of_nhds i
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at hh
  unfold axisJet
  rw [hh]

theorem stretch_axisJet {N i : ℕ} {f : CollarPlane → ℝ} {L : ℝ} (hf : ContDiffAt ℝ N f 0)
    (hi : i ≤ N) (v : Fin i → Bool) :
    axisJet (f ∘ stretch L) i v = L^(horizontalCount v) * axisJet f i v := by
  classical
  have hfs : ContDiffAt ℝ N f (stretch L 0) := by simpa only [map_zero]
  have hS := congrArg (fun T : CollarPlane [×i]→L[ℝ] ℝ => T (axis ∘ v))
    (linear_pre_iterated (stretch L) hfs hi)
  change axisJet (f ∘ stretch L) i v =
    iteratedFDeriv ℝ i f (stretch L 0) (fun j => stretch L (axis (v j))) at hS
  rw [hS,map_zero]
  have he (j : Fin i) : stretch L (axis (v j)) = (if v j = false then L else (1:ℝ)) • axis (v j) := by
    cases hj : v j <;> simp [hj,axis]
  simp_rw [he, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [← Finset.prod_filter]
  simp [horizontalCount,axisJet,Function.comp_def]

private theorem axis_to_operator {N : ℕ} {f : CollarPlane → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i ≤ N, ∀ v : Fin i → Bool, |axisJet f i v| ≤ M) :
    JetLE N f 0 ((2:ℝ)^N * M) := by
  classical
  intro i hi
  let T := iteratedFDeriv ℝ i f 0
  change ‖T‖ ≤ _
  apply T.opNorm_le_bound (by positivity)
  intro v
  let a : Fin i → Bool → ℝ := fun j b => if b then (v j).2 else (v j).1
  have he : v = fun j => ∑ b : Bool, a j b • axis b := by
    funext j
    simp [Fintype.sum_bool,a,axis,add_comm]
  have hv : ‖T v‖ ≤ (2:ℝ)^i * (M * ∏ j, ‖v j‖) := by
    conv_lhs => rw [he]
    change ‖T.toMultilinearMap (fun j => ∑ b, a j b • axis b)‖ ≤ _
    rw [T.toMultilinearMap.map_sum (fun j b => a j b • axis b)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin i → Bool, M * ∏ j, ‖v j‖ := by
        apply Finset.sum_le_sum
        intro b _
        change ‖T (fun j => a j (b j) • axis (b j))‖ ≤ _
        rw [T.map_smul_univ, norm_smul, norm_prod]
        have hprod : ∏ j, ‖a j (b j)‖ ≤ ∏ j, ‖v j‖ := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro j _
          cases hj : b j
          · exact norm_fst_le _
          · exact norm_snd_le _
        rw [mul_comm]
        exact mul_le_mul (h i hi b) hprod (by positivity) hM
      _ = _ := by simp [Fintype.card_fun]
  refine hv.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hM)
    (by positivity)

theorem boundedWidth_norm {N : ℕ} {f : CollarPlane → ℝ} {L M : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M)
    (hf : ContDiffAt ℝ N f 0) (hw : boundedWidth N f L M) :
    JetLE N (f ∘ stretch L) 0 ((2:ℝ)^N*M) := by
  apply axis_to_operator hM
  intro i hi v
  rw [stretch_axisJet hf hi, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hL) _), mul_comm]
  exact hw i hi v

theorem operator_boundedWidth {N : ℕ} {f : CollarPlane → ℝ} {L M : ℝ} (hL : 1 ≤ L)
    (hf : ContDiffAt ℝ N f 0) (hw : JetLE N (f ∘ stretch L) 0 M) : boundedWidth N f L M := by
  intro i hi v
  have he : |axisJet (f ∘ stretch L) i v| ≤ M := by
    have h := (iteratedFDeriv ℝ i (f ∘ stretch L) 0).le_opNorm (axis ∘ v)
    simpa [axisJet,Real.norm_eq_abs] using h.trans (by simpa [Function.comp_def] using hw i hi)
  rwa [stretch_axisJet hf hi, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hL) _),mul_comm] at he

def pureProfile (L : ℝ) (f : CollarPlane → ℝ) (x : ℝ) : ℝ :=
  L⁻¹ * (f (L*x,0) - f 0)

def remainder (L : ℝ) (f : CollarPlane → ℝ) (x : CollarPlane) : ℝ :=
  f (stretch L x) - f (L*x.1,0)

theorem critical_profile_split {N : ℕ} {f : CollarPlane → ℝ} {L M : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M)
    (hf : ContDiffAt ℝ N f 0) (hw : criticalWidth N f L M) :
    ContDiffAt ℝ N (pureProfile L f) 0 ∧ ContDiffAt ℝ N (remainder L f) 0 ∧
    JetLE N (pureProfile L f) 0 M ∧ JetLE N (remainder L f) 0 ((2:ℝ)^N*M) := by
  let I : ℝ →L[ℝ] CollarPlane := ContinuousLinearMap.inl ℝ ℝ ℝ
  let P : CollarPlane →L[ℝ] CollarPlane := I.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let g : CollarPlane → ℝ := f ∘ stretch L
  have hgs : ContDiffAt ℝ N g 0 := (show ContDiffAt ℝ N f (stretch L 0) by simpa only [map_zero]).comp 0
    (stretch L).contDiff.contDiffAt
  have hp : pureProfile L f = fun x => L⁻¹ • ((g ∘ I) x - f 0) := rfl
  have hr : remainder L f = fun x => g x - (g ∘ P) x := rfl
  have hps : ContDiffAt ℝ N (g ∘ I) 0 :=
    (show ContDiffAt ℝ N g (I 0) by simpa only [map_zero]).comp 0 I.contDiff.contDiffAt
  have hrs : ContDiffAt ℝ N (g ∘ P) 0 :=
    (show ContDiffAt ℝ N g (P 0) by simpa only [map_zero]).comp 0 P.contDiff.contDiffAt
  refine ⟨?_,?_,?_,?_⟩
  · rw [hp]; exact contDiffAt_const.smul (hps.sub contDiffAt_const)
  · rw [hr]; exact hgs.sub hrs
  · intro i hi
    by_cases h₀ : i=0
    · subst i
      rw [norm_iteratedFDeriv_zero]; simp [pureProfile,hM]
    have hi₁ : 1 ≤ i := Nat.pos_of_ne_zero h₀
    rw [hp, iteratedFDeriv_const_smul_apply' ((hps.sub contDiffAt_const).of_le (coe_order_le hi))]
    have he : iteratedDeriv i (g ∘ I) 0 = axisJet g i (fun _ => false) := by
      have hs : ContDiffAt ℝ N g (I 0) := by simpa only [map_zero]
      rw [iteratedDeriv_eq_iteratedFDeriv,linear_pre_iterated I hs hi,map_zero]
      rfl
    have hF : iteratedFDeriv ℝ i (fun x => (g ∘ I) x - f 0) 0 = iteratedFDeriv ℝ i (g ∘ I) 0 := by
      simp_rw [sub_eq_add_neg]
      change iteratedFDeriv ℝ i (fun x => (g ∘ I) x + (-f 0)) 0 = _
      rw [iteratedFDeriv_add_apply' (hps.of_le (coe_order_le hi)) contDiffAt_const,
        iteratedFDeriv_const_of_ne h₀,Pi.zero_apply,add_zero]
    rw [hF]
    refine (norm_smul_le L⁻¹ (iteratedFDeriv ℝ i (g ∘ I) 0)).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,he,stretch_axisJet hf hi]
    have hc : horizontalCount (fun _ : Fin i => false)=i := by simp [horizontalCount]
    simp only [Real.norm_eq_abs, hc]
    rw [abs_inv, abs_of_nonneg (zero_le_one.trans hL),abs_mul,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hL) _)]
    have heq : L⁻¹ * L^i = L^(i-1) := by
      nth_rw 1 [show i=i-1+1 by omega]
      rw [pow_succ]
      have hL₀ : L ≠ 0 := ne_of_gt (zero_lt_one.trans_le hL)
      rw [mul_comm (L^(i-1)) L,← mul_assoc,inv_mul_cancel₀ hL₀,one_mul]
    rw [← mul_assoc,heq,mul_comm]
    simpa using hw i hi hi₁ (fun _ => false)
  · apply axis_to_operator hM
    intro i hi v
    by_cases h₀ : i=0
    · subst i
      simp [axisJet,iteratedFDeriv_zero_apply,remainder,hM]
    have hi₁ : 1 ≤ i := Nat.pos_of_ne_zero h₀
    have hd : iteratedFDeriv ℝ i (remainder L f) 0 =
        iteratedFDeriv ℝ i g 0 - iteratedFDeriv ℝ i (g ∘ P) 0 := by
      rw [hr]
      rw [show (fun x => g x - (g ∘ P) x) = fun x => g x + (-1:ℝ) • (g ∘ P) x by ext x; simp [sub_eq_add_neg]]
      rw [iteratedFDeriv_add_apply' (hgs.of_le (coe_order_le hi)) (contDiffAt_const.smul (hrs.of_le (coe_order_le hi))),
        iteratedFDeriv_const_smul_apply' (hrs.of_le (coe_order_le hi)),neg_one_smul,sub_eq_add_neg]
    unfold axisJet
    rw [hd,ContinuousMultilinearMap.sub_apply,linear_pre_iterated P hgs hi,map_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    by_cases hall : ∀ j, v j=false
    · have he : (fun j => P ((axis ∘ v) j)) = axis ∘ v := by funext j; simp [hall j, P,I]
      rw [he,sub_self,abs_zero]
      exact hM
    · push_neg at hall
      obtain ⟨j,hj⟩ := hall
      have hvj : v j=true := Bool.eq_true_of_not_eq_false hj
      have hpj : P ((axis ∘ v) j) = 0 := by simp [P,I,hvj]
      have hzero : iteratedFDeriv ℝ i g 0 (fun j => P ((axis ∘ v) j))=0 :=
        (iteratedFDeriv ℝ i g 0).map_coord_zero j hpj
      rw [hzero,sub_zero]
      change |axisJet g i v| ≤ M
      rw [stretch_axisJet hf hi,abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans hL) _),mul_comm]
      exact (by simpa [show ¬∀ j, v j=false from fun h => hj (h j)] using hw i hi hi₁ v)

private theorem smooth_pre_zero {N : ℕ} {f : CollarPlane → ℝ} (A : CollarPlane→L[ℝ] CollarPlane)
    (hf : ContDiffAt ℝ N f 0) : ContDiffAt ℝ N (f ∘ A) 0 := by
  have hs : ContDiffAt ℝ N f (A 0) := by simpa only [map_zero]
  exact hs.comp 0 A.contDiff.contDiffAt

def transition (L : ℝ) (u t : CollarPlane → ℝ) (x : CollarPlane) : CollarPlane :=
  (x.1+L⁻¹*u x,t x)

def scalarOutput (L : ℝ) (u t : CollarPlane → ℝ) (f : CollarPlane → ℝ) : CollarPlane → ℝ :=
  f ∘ stretch L ∘ transition L u t ∘ stretch L⁻¹

theorem scalarOutput_scaled {L : ℝ} (hL : 1 ≤ L) (u t : CollarPlane → ℝ) (f : CollarPlane → ℝ) :
    (scalarOutput L u t f) ∘ stretch L = (f ∘ stretch L) ∘ transition L u t := by
  ext x
  have h0 : L ≠ 0 := ne_of_gt (zero_lt_one.trans_le hL)
  have he : stretch L⁻¹ (stretch L x) = x := by simp [← mul_assoc,inv_mul_cancel₀ h0]
  simp only [comp_apply,scalarOutput,he]

private theorem operator_axis {N i : ℕ} {f : CollarPlane → ℝ} {M : ℝ}
    (hf : JetLE N f 0 M) (hi : i ≤ N) (v : Fin i → Bool) : |axisJet f i v| ≤ M := by
  have h := (iteratedFDeriv ℝ i f 0).le_opNorm (axis ∘ v)
  exact (by simpa [axisJet,Real.norm_eq_abs,Function.comp_def] using h :
    |axisJet f i v| ≤ ‖iteratedFDeriv ℝ i f 0‖).trans (hf i hi)

private theorem axisJet_add {N i : ℕ} {f g : CollarPlane → ℝ} (hf : ContDiffAt ℝ N f 0)
    (hg : ContDiffAt ℝ N g 0) (hi : i ≤ N) (v : Fin i → Bool) :
    axisJet (fun x => f x + g x) i v = axisJet f i v + axisJet g i v := by
  unfold axisJet
  rw [iteratedFDeriv_add_apply' (hf.of_le (coe_order_le hi)) (hg.of_le (coe_order_le hi))]
  rfl

private theorem axisJet_smul {N i : ℕ} {f : CollarPlane → ℝ} (hf : ContDiffAt ℝ N f 0)
    (hi : i ≤ N) (r : ℝ) (v : Fin i → Bool) :
    axisJet (fun x => r * f x) i v = r * axisJet f i v := by
  unfold axisJet
  change iteratedFDeriv ℝ i (fun x => r • f x) 0 (axis ∘ v) = _
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (coe_order_le hi))]
  rfl

private theorem axisJet_const {i : ℕ} (hi : i ≠ 0) (r : ℝ) (v : Fin i → Bool) :
    axisJet (fun _ : CollarPlane => r) i v = 0 := by
  simp [axisJet, iteratedFDeriv_const_of_ne hi]

private theorem first_component_jet_diff {N : ℕ} {L U : ℝ} {u : CollarPlane → ℝ}
    (hL : 1 ≤ L) (hus : ContDiffAt ℝ N u 0) (hj : JetLE N u 0 U) :
    ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun x : CollarPlane => x.1+L⁻¹*u x) 0 -
        iteratedFDeriv ℝ i (Prod.fst : CollarPlane→ℝ) 0‖ ≤ U/L := by
  intro i hi
  change ‖iteratedFDeriv ℝ i (fun x : CollarPlane => x.1+L⁻¹ • u x) 0 - _‖ ≤ U/L
  have hs := hus.of_le (coe_order_le hi)
  rw [iteratedFDeriv_add_apply' contDiffAt_fst (contDiffAt_const.smul hs),
    iteratedFDeriv_const_smul_apply' hs,add_sub_cancel_left]
  have h := (norm_smul_le L⁻¹ (iteratedFDeriv ℝ i u 0)).trans
    (mul_le_mul_of_nonneg_left (hj i hi) (norm_nonneg L⁻¹))
  simpa [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hL),div_eq_mul_inv,mul_comm] using h

theorem scalar_width_transport {N : ℕ} {L U V : ℝ} {u t : CollarPlane → ℝ}
    (hL : 1 ≤ L) (hU : 1 ≤ U) (hV : 0 ≤ V) (hu : u 0=0) (ht : t 0=0)
    (hus : ContDiffAt ℝ N u 0) (hts : ContDiffAt ℝ N t 0)
    (huj : JetLE N u 0 U) (htj : JetLE N t 0 V) :
    ∃ C : ℝ, C = partitionBound N * ((2:ℝ)^N * (1+U+V)^N + (1+U+V)^N + N*(1+U+V)^N*U) ∧
      ∀ f : CollarPlane → ℝ, ∀ M ≥ (0:ℝ), ContDiffAt ℝ N f 0 →
        (boundedWidth N f L M → boundedWidth N (scalarOutput L u t f) L (C*M)) ∧
        (criticalWidth N f L M → criticalWidth N (scalarOutput L u t f) L (C*M)) := by
  let B := 1+U+V
  let R := partitionBound N
  let C := R*((2:ℝ)^N*B^N+B^N+N*B^N*U)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hR : 0 ≤ R := zero_le_one.trans (one_le_partitionBound N)
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let W := transition L u t
  let X : CollarPlane → ℝ := fun x => x.1+L⁻¹*u x
  have hX₀ : X 0=0 := by simp [X,hu]
  have hW₀ : W 0=0 := by simp [W,transition,hu,ht]
  have hXs : ContDiffAt ℝ N X 0 := contDiffAt_fst.add (contDiffAt_const.mul hus)
  have hWs : ContDiffAt ℝ N W 0 := hXs.prodMk hts
  have hπ : JetLE N (Prod.fst : CollarPlane→ℝ) 0 1 :=
    JetLE.linear (A:=ContinuousLinearMap.fst ℝ ℝ ℝ) (collar_fst_norm_le ℝ ℝ)
  have hXj : JetLE N X 0 B := by
    have hj := hπ.add contDiffAt_fst (contDiffAt_const.smul hus) (huj.const_smul L⁻¹ hus)
    apply hj.mono
    change 1 + ‖L⁻¹‖*U ≤ B
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hL₀.le)]
    have he := mul_le_of_le_one_left hU₀ (inv_le_one_of_one_le₀ hL)
    dsimp [B]
    linarith
  have hWj : JetLE N W 0 B := hXj.prodMk hXs hts (htj.mono (by dsimp [B]; linarith))
  refine ⟨C,rfl,?_⟩
  intro f M hM hf
  let F := scalarOutput L u t f
  let F₀ := (f ∘ stretch L) ∘ W
  have hF₀ : F ∘ stretch L = F₀ := scalarOutput_scaled hL u t f
  have hfs := smooth_pre_zero (stretch L) hf
  have hF₀s : ContDiffAt ℝ N F₀ 0 := (hW₀.symm ▸ hfs).comp 0 hWs
  have hFs : ContDiffAt ℝ N F 0 := smooth_pre_zero (stretch L⁻¹) hF₀s
  constructor
  · intro hwidth
    have hfj := boundedWidth_norm hL hM hf hwidth
    have hFj := hWj.comp hWs (hW₀.symm ▸ hfs) (hW₀.symm ▸ hfj) hB
    change JetLE N F₀ 0 (R*((2:ℝ)^N*M)*B^N) at hFj
    rw [← hF₀] at hFj
    apply operator_boundedWidth hL hFs (hFj.mono ?_)
    dsimp only [C,R]
    have hnot : 0 ≤ B^N + N * B^N*U := by positivity
    calc
      _ = partitionBound N*((2:ℝ)^N*B^N)*M := by ring
      _ ≤ _ := by gcongr; rw [add_assoc]; exact le_add_of_nonneg_right hnot
  · intro hwidth
    obtain ⟨hps,hrs,hpj,hrj⟩ := critical_profile_split hL hM hf hwidth
    let a := pureProfile L f
    let r := remainder L f
    let p := a ∘ X
    let p₀ := a ∘ (Prod.fst : CollarPlane → ℝ)
    let g := r ∘ W
    have hps' : ContDiffAt ℝ N p 0 := (hX₀.symm ▸ hps).comp 0 hXs
    have hgs : ContDiffAt ℝ N g 0 := (hW₀.symm ▸ hrs).comp 0 hWs
    have hp₀s : ContDiffAt ℝ N p₀ 0 := hps.comp 0 contDiffAt_fst
    have hpj' : JetLE N p 0 (R*M*B^N) := hXj.comp hXs (hX₀.symm ▸ hps) (hX₀.symm ▸ hpj) hB
    have hgj : JetLE N g 0 (R*((2:ℝ)^N*M)*B^N) :=
      hWj.comp hWs (hW₀.symm ▸ hrs) (hW₀.symm ▸ hrj) hB
    have hsplit : F₀ = fun x => f 0 + L*p x + g x := by
      funext x
      have hL1 : L*L⁻¹=1 := mul_inv_cancel₀ hL₀.ne'
      change f (L*X x,t x) = f 0 + L*(L⁻¹*(f (L*X x,0)-f 0)) +
        (f (L*X x,t x)-f (L*X x,0))
      rw [← mul_assoc, hL1, one_mul]
      ring
    intro i hi hi₁ v
    have hi₀ : i ≠ 0 := Nat.ne_of_gt hi₁
    have hjet : axisJet F₀ i v = L * axisJet p i v + axisJet g i v := by
      rw [hsplit,axisJet_add (contDiffAt_const.add (contDiffAt_const.mul hps')) hgs hi,
        axisJet_add contDiffAt_const (contDiffAt_const.mul hps') hi,axisJet_const hi₀,zero_add,axisJet_smul hps' hi]
    have hrt : |axisJet F i v| * L^(horizontalCount v) = |axisJet F₀ i v| := by
      rw [← hF₀,stretch_axisJet hFs hi,abs_mul,abs_of_nonneg (pow_nonneg hL₀.le _),mul_comm]
    have hg' := operator_axis hgj hi v
    have hp' := operator_axis hpj' hi v
    classical
    by_cases hv : ∀ j, v j=false
    · rw [if_pos hv]
      have hcount : horizontalCount v=i := by simp [horizontalCount,hv]
      rw [hcount] at hrt
      have hpow : L^i = L^(i-1)*L := by nth_rw 1 [show i=i-1+1 by omega]; rw [pow_succ]
      have hd : |axisJet F i v| * L^(i-1) = |axisJet F₀ i v| / L := by
        apply (eq_div_iff hL₀.ne').mpr
        rw [mul_assoc,← hpow,hrt]
      rw [hd,hjet]
      have hpa : |L*axisJet p i v| ≤ L*(R*M*B^N) := by
        rw [abs_mul,abs_of_pos hL₀]
        exact mul_le_mul_of_nonneg_left hp' hL₀.le
      have hr := (abs_add_le (L*axisJet p i v) (axisJet g i v)).trans (add_le_add hpa hg')
      apply (div_le_iff₀ hL₀).2
      refine hr.trans ?_
      have hgb : R*((2:ℝ)^N*M)*B^N ≤ L * (R*((2:ℝ)^N*M)*B^N) :=
        le_mul_of_one_le_left (by positivity) hL
      dsimp only [C]
      nlinarith [mul_nonneg hL₀.le (mul_nonneg hR (mul_nonneg (show 0 ≤ (i:ℝ) * B^N * U by positivity) hM)),
        mul_nonneg hL₀.le (mul_nonneg hR (mul_nonneg (show 0 ≤ (N:ℝ) * B^N * U by positivity) hM))]
    · rw [if_neg hv,hrt,hjet]
      push_neg at hv
      obtain ⟨j,hj⟩ := hv
      have htr : v j=true := Bool.eq_true_of_not_eq_false hj
      have hpv : axisJet p₀ i v=0 := by
        let A := ContinuousLinearMap.fst ℝ ℝ ℝ
        have hs : ContDiffAt ℝ N a (A 0) := by simpa only [map_zero] using hps
        change iteratedFDeriv ℝ i (a ∘ A) 0 (axis ∘ v)=0
        rw [linear_pre_iterated A hs hi,ContinuousMultilinearMap.compContinuousLinearMap_apply]
        exact ContinuousMultilinearMap.map_coord_zero _ j (by simp [A,htr])
      have hdf := jet_comp_difference hXs contDiffAt_fst (hX₀.symm ▸ hps)
        (by simpa using hX₀) hB hM (div_nonneg hU₀ hL₀.le) hXj (hπ.mono hB)
        (hX₀.symm ▸ hpj) (first_component_jet_diff hL hus huj) hi (axis ∘ v) (by intro j; simp)
      change ‖axisJet p i v - axisJet p₀ i v‖ ≤ R*(M*N*B^N*(U/L)) at hdf
      rw [hpv,sub_zero,Real.norm_eq_abs] at hdf
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos hL₀]
      refine (add_le_add (mul_le_mul_of_nonneg_left hdf hL₀.le) hg').trans ?_
      have he : L * (R * (M * N * B^N * (U/L))) = R * (M * N * B^N * U) := by field_simp
      rw [he]
      dsimp only [C]
      nlinarith [mul_nonneg hR (mul_nonneg hM (pow_nonneg hB₀ N))]

end
end PaperI.CollarNet
