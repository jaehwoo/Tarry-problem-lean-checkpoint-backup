import PaperILean.CollarRowLocality

/-! The fixed-width collar net, Paper I I2599–I2613. -/

namespace PaperI.CollarNet

open Filter Function Set
open scoped BigOperators ContDiff Topology

noncomputable section

def collarWidthConstant (N : ℕ) (M : ℝ) : ℝ :=
  let U := collarDisplacementBound N M
  let V := collarVerticalBound N M
  let B := 1+U+V
  partitionBound (N+1) * ((2:ℝ)^(N+1)*B^(N+1) + B^(N+1) + (N+1:ℕ)*B^(N+1)*U)

private theorem span_nonneg {N : ℕ} {M : ℝ} (hM : 1 ≤ M) :
    1 ≤ collarDisplacementBound N M ∧ 0 ≤ collarVerticalBound N M := by
  have hE := collarEqBound_one (N:=N) hM
  have hbase : 1 ≤ M+collarEqBound N M := by linarith
  have hU : 1 ≤ collarDisplacementBound N M := one_le_implicitBound hbase _
  have hB := collarBBound_nonneg (N:=N) hM
  have hT : 0 ≤ collarTBound N M := by unfold collarTBound; positivity
  have hR := zero_le_one.trans (one_le_partitionBound (N+1))
  exact ⟨hU,by unfold collarVerticalBound; positivity⟩

def atlasLinearFit (S : Seed) (ν ρ : ℝ) : Prop :=
  |deriv S.a 0-1| ≤ ρ ∧ |deriv S.b 0-ν| ≤ ρ ∧ |S.d 0| ≤ ρ

theorem fixed_seed_chart_conditioning {k : ℕ} (hk : 1 ≤ k) {S : Seed} {u : SeedIndex k → ℝ}
    {L c ν ρ : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c) (hν : |ν| ≤ 1) (hρ : ρ+c ≤ 1/8)
    (hfit : atlasLinearFit S ν ρ) (hr : ∀ j, |u j-seedToCoeffs k S j| ≤ mesh c L j) :
    atlasLinearFit (seedFromCoeffs k u) ν (ρ+c) ∧
      (1/2:ℝ) ≤ (seedFromCoeffs k u).jac 0 ∧ (seedFromCoeffs k u).jac 0 ≤ 3/2 := by
  let T := seedFromCoeffs k u
  obtain ⟨ha,hb,hd⟩ := roundedSeed_linear_errors hk (S:=S) hL hc hr
  have hsum (x y θ : ℝ) (he : |x-y| ≤ c) (hf : |y-θ| ≤ ρ) : |x-θ| ≤ ρ+c := by
    rw [show x-θ=(x-y)+(y-θ) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hTa := hsum _ _ _ ha hfit.1
  have hTb := hsum _ _ _ hb hfit.2.1
  have hTd := hsum _ _ 0 (by simpa using hd) (by simpa using hfit.2.2)
  rw [sub_zero] at hTd
  refine ⟨⟨hTa,hTb,hTd⟩,?_⟩
  have hB : |deriv T.b 0| ≤ 9/8 := by
    rw [show deriv T.b 0=(deriv T.b 0-ν)+ν by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hprod : |T.d 0*deriv T.b 0| ≤ (9:ℝ)/64 := by
    rw [abs_mul]
    exact (mul_le_mul (hTd.trans hρ) hB (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hj : |T.jac 0-1| ≤ (17:ℝ)/64 := by
    have he : T.jac 0-1 = (deriv T.a 0-1) - T.d 0*deriv T.b 0 := by
      simp [Seed.jac]
      ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨hj1,hj2⟩ := abs_le.mp hj
  exact ⟨by linarith,by linarith⟩

theorem actual_scalar_output {L : ℝ} {S T : Seed} {u t : CollarPlane→ℝ}
    (hL : 1 ≤ L) (h : ∀ᶠ x in 𝓝 (0:CollarPlane), S.map (L*x.1+u x,t x) = T.map (stretch L x))
    (f : CollarPlane→ℝ) :
    scalarOutput L u t (f ∘ S.map) =ᶠ[𝓝 (0:CollarPlane)] f ∘ T.map := by
  have hL0 : L ≠ 0 := ne_of_gt (zero_lt_one.trans_le hL)
  have hc : ContinuousAt (stretch L⁻¹ : CollarPlane→CollarPlane) 0 := (stretch L⁻¹).continuous.continuousAt
  have h' := hc.eventually (show ∀ᶠ x in 𝓝 (stretch L⁻¹ 0),
      S.map (L*x.1+u x,t x)=T.map (stretch L x) by simpa only [map_zero] using h)
  filter_upwards [h'] with x hx
  have hxx : stretch L (stretch L⁻¹ x)=x := by simp [←mul_assoc,mul_inv_cancel₀ hL0]
  have he : stretch L (transition L u t (stretch L⁻¹ x)) =
      (L*(stretch L⁻¹ x).1 + u (stretch L⁻¹ x), t (stretch L⁻¹ x)) := by
    simp [transition,mul_add,←mul_assoc,mul_inv_cancel₀ hL0,hxx]
  simp only [scalarOutput,comp_apply,he]
  rw [hx,hxx]

def retainedBoundedWidth (k : ℕ) (f : CollarPlane→ℝ) (L M : ℝ) : Prop :=
  ∀ i ≤ 2*k, ∀ b : Fin i→Bool, horizontalCount b ≤ k →
    |axisJet f i b| * L^(horizontalCount b) ≤ M

def retainedCriticalWidth (k : ℕ) (f : CollarPlane→ℝ) (L M : ℝ) : Prop :=
  ∀ i ≤ 2*k, 1 ≤ i → ∀ b : Fin i→Bool, horizontalCount b ≤ k →
    |axisJet f i b| * L^(if ∀ j, b j=false then i-1 else horizontalCount b) ≤ M

/-- Both conclusions of I2599–I2613. The chosen element is a fixed, centered
polynomial external chart. Its raw coefficients agree with the temporary
perturbed collar through `k`. Each scalar may have its own width amplitude. -/
theorem collar_net_whole {k : ℕ} (hk : 1 ≤ k) {L M c ν ρ : ℝ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hc : 0 < c) (hν : |ν| ≤ 1) (hρ : ρ+c ≤ 1/8)
    (S : Seed) (hS₀ : S.Centered) (hS : S.Smooth (2*k+1))
    (hraw : RawPrepared k S L M) (hfit : atlasLinearFit S ν ρ)
    (hJ₀ : (1/2:ℝ) ≤ S.jac 0) (hJ₁ : S.jac 0 ≤ M)
    (hJ : boundedWidth (2*k) (fun x => (S.jac x)⁻¹) L M) :
    ((seedGrid k M c L).card:ℝ) ≤ (2*(M/c)+3)^(4*k+2)*L^(5*k-1) ∧
    ∃ z ∈ seedGrid k M c L,
      (∀ j, |rounded c L z j-seedToCoeffs k S j| < mesh c L j) ∧
      let T := seedFromCoeffs k (rounded c L z)
      T.Centered ∧ atlasLinearFit T ν (ρ+c) ∧ (1/2:ℝ) ≤ T.jac 0 ∧ T.jac 0 ≤ 3/2 ∧
      ∀ (f : CollarPlane→ℝ) (A : ℝ), 0 ≤ A → ContDiffAt ℝ (2*k:ℕ) f 0 →
        (boundedWidth (2*k) (f ∘ S.map) L A →
          retainedBoundedWidth k (f ∘ T.map) L (collarWidthConstant (2*k-1) (2^ (2*k)*M)*A)) ∧
        (criticalWidth (2*k) (f ∘ S.map) L A →
          retainedCriticalWidth k (f ∘ T.map) L (collarWidthConstant (2*k-1) (2^ (2*k)*M)*A)) := by
  let N := 2*k
  let q := 2*k-1
  let K : ℝ := (2:ℝ)^N*M
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hq : q+1=N := by dsimp [N,q]; omega
  have hqN : q ≤ N := by omega
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM
  have hMK : M ≤ K := le_mul_of_one_le_left (zero_le_one.trans hM) (one_le_pow₀ (by norm_num))
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hfit.2.2
  have hc₁ : c ≤ 1 := by linarith
  have hJnz : S.jac 0 ≠ 0 := by linarith
  have hJabs : |S.jac 0| ≤ K := by rw [abs_of_nonneg (by linarith)]; exact hJ₁.trans hMK
  have hJjs : ContDiffAt ℝ N (fun x => (S.jac x)⁻¹) 0 := (jac_smooth hS).inv hJnz
  have hJj := boundedWidth_norm hL (zero_le_one.trans hM) hJjs hJ
  have hraw' : RawPrepared k S L K := by
    refine ⟨hraw.aFirst.trans hMK, ?_, ?_,hraw.dZero.trans hMK,?_,?_⟩
    · intro i hi hj; exact (hraw.aHigh i hi hj).trans (mul_le_mul_of_nonneg_right hMK (sq_nonneg L))
    · intro i hi; exact (hraw.bHigh i hi).trans hMK
    · intro i hi; exact (hraw.dHigh i hi).trans hMK
    · intro i hi; exact (hraw.vHigh i hi).trans hMK
  obtain ⟨z,hz,hr⟩ := seedGrid_round hc hL (seedToCoeffs k S) (rawPrepared_box hL hraw)
  let u := rounded c L z
  let Δ := seedFromCoeffs k (u-seedToCoeffs k S)
  let T := seedFromCoeffs k u
  have hru : ∀ j, |u j-seedToCoeffs k S j| ≤ mesh c L j := fun j => (hr j).le
  have hT0 := seedFromCoeffs_centered k u
  have hT := seedFromCoeffs_smooth k u N
  have hΔ := seedFromCoeffs_smooth k (u-seedToCoeffs k S) N
  have hΔ0 := seedFromCoeffs_centered k (u-seedToCoeffs k S)
  have hJj' : JetLE N (fun x : CollarPlane => (S.jac (stretch L x))⁻¹) 0 K := hJj
  have hSN : S.Smooth N := Seed.smooth_lower hS (Nat.le_succ N)
  have hp := (rawPrepared_collar hL hK hS hraw' hJj').lower hqN
  have hp' := roundedSeed_perturbation (N:=q) hL hc.le hru
  obtain ⟨a,b,ha,hb,has,hbs,haj,hbj,he⟩ := collar_displacement hL hK hc.le hc₁ hJnz hJabs
    (hq.symm ▸ hSN) (hq.symm ▸ hΔ) hΔ0 hp hp'
  obtain ⟨hUa,hVb⟩ := span_nonneg (N:=q) hK
  have ht := scalar_width_transport hL hUa hVb ha hb has hbs haj hbj
  rw [hq] at ht
  obtain ⟨C,hC,htrans⟩ := ht
  have hsC : C = collarWidthConstant q K := by
    dsimp [collarWidthConstant]; rw [hq]; exact hC
  clear hC
  subst C
  obtain ⟨hfT,hjT0,hjT1⟩ := fixed_seed_chart_conditioning hk hL hc.le hν hρ hfit hru
  refine ⟨seedGrid_card hk (zero_le_one.trans hM) hc hL,z,hz,hr,hT0,hfT,hjT0,hjT1,?_⟩
  intro f A hA hfs
  have hSg : ContDiffAt ℝ N (f ∘ S.map) 0 :=
    ((Seed.centered_map hS₀).symm ▸ hfs).comp 0 (Seed.map_smooth hSN)
  have hd := actual_scalar_output hL he f
  have hsame := roundedSeed_sameRaw u (Seed.smooth_lower hS (by omega)) hS₀
  have hrows := truncation_preserves_retained_rows
    (Seed.smooth_add hSN hΔ) hT
    (Seed.centered_add hS₀ hΔ0) hT0 hfs hsame
  have hjet (i : ℕ) (hi : i ≤ N) (v : Fin i→Bool) (hv : horizontalCount v ≤ k) :
      axisJet (scalarOutput L a b (f ∘ S.map)) i v=axisJet (f ∘ T.map) i v :=
    (axisJet_eventuallyEq hd i v).trans (hrows i hi v hv)
  constructor
  · intro hw i hi v hv
    rw [←hjet _ hi v hv]
    exact (htrans (f ∘ S.map) A hA hSg).1 hw i hi v
  · intro hw i hi hi₁ v hv
    rw [←hjet _ hi v hv]
    exact (htrans (f ∘ S.map) A hA hSg).2 hw i hi hi₁ v

private theorem rounded_powers {k : ℕ} {u : SeedIndex k→ℝ} (hU : 0 ≤ U)
    (h : ∀ j, |u j| ≤ U) :
    ∀ i ≤ k, |iteratedDeriv i (seedFromCoeffs k u).a 0| ≤ U ∧
      |iteratedDeriv i (seedFromCoeffs k u).b 0| ≤ U ∧
      |iteratedDeriv i (seedFromCoeffs k u).d 0| ≤ U ∧
      |iteratedDeriv i (seedFromCoeffs k u).v 0| ≤ U := by
  intro i hi
  refine ⟨?_,?_,?_,?_⟩
  · by_cases h₀ : i=0
    · subst i; simpa [iteratedDeriv_zero,(seedFromCoeffs_centered k u).1] using hU
    · rw [seedFromCoeffs_raw_a u (Nat.pos_of_ne_zero h₀) hi]; exact h _
  · by_cases h₀ : i=0
    · subst i; simpa [iteratedDeriv_zero,(seedFromCoeffs_centered k u).2] using hU
    · rw [seedFromCoeffs_raw_b u (Nat.pos_of_ne_zero h₀) hi]; exact h _
  · rw [seedFromCoeffs_raw_d u hi]; exact h _
  · rw [seedFromCoeffs_raw_v u hi]; exact h _

theorem rounded_fixed_seed_ordinary_bounds {k : ℕ} (hk : 1 ≤ k) {S : Seed} {u : SeedIndex k→ℝ}
    {L M c : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M) (hc : 0 ≤ c)
    (hraw : RawPrepared k S L M) (hr : ∀ j, |u j-seedToCoeffs k S j| ≤ mesh c L j) :
    ∀ i ≤ k, |iteratedDeriv i (seedFromCoeffs k u).a 0| ≤ M+c ∧
      |iteratedDeriv i (seedFromCoeffs k u).b 0| ≤ M+c ∧
      |iteratedDeriv i (seedFromCoeffs k u).d 0| ≤ M+c ∧
      |iteratedDeriv i (seedFromCoeffs k u).v 0| ≤ M+c := by
  have h0 : 0 ≤ M+c := add_nonneg (zero_le_one.trans hM) hc
  apply rounded_powers h0
  intro j
  have hm : mesh c L j ≤ c := div_le_self hc (one_le_pow₀ hL)
  have hj := rawPrepared_box hL hraw j
  have horder : rangeOrder j ≤ meshOrder j := by
    rcases j with (_ | j)
    · rfl
    rcases j with (a | j)
    · simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]
    rcases j with (b | j)
    · simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]
    rcases j with (d | j)
    · simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]
    rcases j with (_ | v) <;> simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]
  have hb : |seedToCoeffs k S j| ≤ M := by
    have hp : 0 < L^meshOrder j := pow_pos (zero_lt_one.trans_le hL) _
    exact le_of_mul_le_mul_right
      (hj.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL horder) (zero_le_one.trans hM))) hp
  rw [show u j=(u j-seedToCoeffs k S j)+seedToCoeffs k S j by ring]
  exact (abs_add_le _ _).trans (by linarith [le_trans (hr j) hm])

end
end PaperI.CollarNet
