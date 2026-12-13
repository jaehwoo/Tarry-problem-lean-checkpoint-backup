import PaperILean.GaussAtlasRootSelection
import PaperILean.GoodStripJetGraphs
import PaperILean.PublishedRawFormulaConditioning

/-! Definable minimum-absolute-value root graphs and their exact local
agreement with the roots used in the physical Gauss atlas. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Filter FirstOrder MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology BigOperators

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev RD {α : Type} (S : Set (α → ℝ)) :=
  (univ : Set ℝ).Definable Language.ring S

def leastRootGraph {α : Type} (Q : Set (α ⊕ Fin 3 → ℝ)) :
    Set (α ⊕ Fin 3 → ℝ) :=
  {v | v ∈ Q ∧ ∀ r : ℝ,
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),r] ∈ Q →
      |v (Sum.inr 2)| ≤ |r|}

theorem leastRootGraph_definable {α : Type} [Finite α]
    {Q : Set (α ⊕ Fin 3 → ℝ)} (hQ : RD Q) : RD (leastRootGraph Q) := by
  let e : α ⊕ Fin 3 → (α ⊕ Fin 3) ⊕ Unit :=
    Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr ()]
  let a : MvPolynomial ((α ⊕ Fin 3) ⊕ Unit) ℝ := X (Sum.inl (Sum.inr 2))
  let b : MvPolynomial ((α ⊕ Fin 3) ⊕ Unit) ℝ := X (Sum.inr ())
  have hh := (hQ.preimage_comp e).compl.union (realPolynomial_le_definable (a^2) (b^2))
  convert hQ.inter (realDefinable_forall hh) using 1
  ext v
  have he (u : Unit → ℝ) :
      Sum.elim v u ∘ e = Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),u ()] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  change (v ∈ Q ∧ ∀ r : ℝ,
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),r] ∈ Q →
      |v (Sum.inr 2)| ≤ |r|) ↔
    v ∈ Q ∧ ∀ u : Unit → ℝ,
      (Sum.elim v u ∘ e) ∉ Q ∨
        eval (Sum.elim v u) (a^2) ≤ eval (Sum.elim v u) (b^2)
  simp only [he,map_pow,a,b,eval_X,Sum.elim_inl,Sum.elim_inr]
  have hs (a b : ℝ) : a^2≤b^2 ↔ |a|≤|b| := by
    rw [← sq_abs a, ← sq_abs b, sq_le_sq₀ (abs_nonneg a) (abs_nonneg b)]
  constructor
  · rintro ⟨h, hR⟩
    refine ⟨h,fun u => ?_⟩
    by_cases hu : Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),u ()] ∈ Q
    · exact Or.inr ((hs _ _).2 (hR (u ()) hu))
    · exact Or.inl hu
  · rintro ⟨h, hR⟩
    refine ⟨h,fun r hr => ?_⟩
    rcases hR (fun _ => r) with hNot | hSq
    · exact (hNot hr).elim
    · exact (hs _ _).1 hSq

theorem leastRootGraph_locally_realizes {α : Type}
    (Q : Set (α ⊕ Fin 3 → ℝ)) (F : α → ℝ) (c : Tangent → ℝ)
    (h0 : c 0=0) (hC : ContinuousAt c 0)
    (hEq : ∀ᶠ q in 𝓝 ((0:Tangent),(0:ℝ)),
      Sum.elim F ![q.1 0,q.1 1,q.2] ∈ Q ↔ q.2=c q.1) :
    ∀ᶠ v in 𝓝 (0 : Tangent), ∀ r,
      Sum.elim F ![v 0,v 1,r] ∈ leastRootGraph Q ↔ r=c v := by
  rw [nhds_prod_eq] at hEq
  obtain ⟨u,hu,s,hs,heq⟩ := eventually_prod_iff.mp hEq
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hs
  have hc : ∀ᶠ v in 𝓝 (0:Tangent), |c v|<ρ :=
    hC.abs.eventually_lt continuousAt_const (by rwa [h0,abs_zero])
  filter_upwards [hu,hc] with v hv hcv
  have hlocal (r : ℝ) (hr : |r|<ρ) :
      Sum.elim F ![v 0,v 1,r] ∈ Q ↔ r=c v :=
    heq hv (hball (by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hr))
  have hroot : Sum.elim F ![v 0,v 1,c v] ∈ Q := (hlocal _ hcv).2 rfl
  intro r
  change (Sum.elim F ![v 0,v 1,r] ∈ Q ∧
    ∀ s : ℝ, Sum.elim F ![v 0,v 1,s] ∈ Q → |r| ≤ |s|) ↔ r=c v
  constructor
  · rintro ⟨hr,hmin⟩
    exact (hlocal r ((hmin _ hroot).trans_lt hcv)).1 hr
  · intro hr
    subst r
    refine ⟨hroot,fun s hs => ?_⟩
    by_cases hl : |s| < ρ
    · rw [(hlocal s hl).1 hs]
    · exact hcv.le.trans (le_of_not_gt hl)

def normalGraphPolynomial (k n : ℕ) : MvPolynomial (FullIndex k ⊕ Fin 3) ℝ :=
  ∑ e : FullIndex k, X (.inl e) * MvPolynomial.rename
    (fun i : Fin 3 => Sum.inr (![2,0,1] i))
    (NormalFiltrationAction.normalDerivative n (QuadraticGridRestriction.sourceMonomial e.val))

theorem normalGraphPolynomial_eval (k n : ℕ) (F : FullCoefficients k) (v : Tangent) (r : ℝ) :
    eval (Sum.elim F ![v 0,v 1,r]) (normalGraphPolynomial k n) =
      normalEquation k n ((F,v),r) := by
  rw [normalGraphPolynomial,normalEquation,normalValue_expansion,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul,eval_X,eval_rename]
  have he : Sum.elim F ![v 0,v 1,r] ∘ (fun i : Fin 3 => Sum.inr (![2,0,1] i)) =
      ![r,v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

def normalEquationGraph (k n : ℕ) : Set (FullIndex k ⊕ Fin 3 → ℝ) :=
  {v | eval v (normalGraphPolynomial k n)=0}

theorem normalEquationGraph_definable (k n : ℕ) : RD (normalEquationGraph k n) :=
  realPolynomial_zero_definable (normalGraphPolynomial k n)

theorem normalLeastRootGraph_locally_realizes (k n N : ℕ) (hN : 1≤N)
    (F : FullCoefficients k) (h0 : normalEquation k n ((F,0),0)=0)
    (hκ : normalEquation k (n+1) ((F,0),0)≠0) :
    ∀ᶠ v in 𝓝 (0:Tangent), ∀ r,
      Sum.elim F ![v 0,v 1,r] ∈ leastRootGraph (normalEquationGraph k n) ↔
        r=selectedPhysicalGraph k n (F,v) := by
  let c : Tangent → ℝ := fun v => selectedPhysicalGraph k n (F,v)
  obtain ⟨hc0,hC,hRoot,hUniq⟩ := selectedPhysicalGraph_at_normalized k n N hN F h0 hκ
  have hinc : ContinuousAt (fun v : Tangent => (F,v)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have harg : ContinuousAt (fun q : Tangent × ℝ => ((F,q.1),q.2)) (0,0) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have hArgRoot : ContinuousAt (fun q : Tangent × ℝ => (F,q.1)) (0,0) :=
    continuousAt_const.prodMk continuousAt_fst
  have hr : ∀ᶠ q in 𝓝 ((0:Tangent),(0:ℝ)),
      physicalScalar n (selectedPhysicalGraph k n) (F,q.1)=0 := hArgRoot.eventually hRoot
  apply leastRootGraph_locally_realizes _ F c hc0 (hC.continuousAt.comp hinc)
  filter_upwards [harg.eventually hUniq,hr] with q hq hr
  change eval (Sum.elim F ![q.1 0,q.1 1,q.2]) (normalGraphPolynomial k n)=0 ↔ q.2=c q.1
  rw [normalGraphPolynomial_eval]
  exact ⟨hq,fun h => by simpa [h,c,normalEquation,physicalScalar,graphPhysicalPoint] using hr⟩

def gaussInverseEquationGraph (k n : ℕ) : Set (FullIndex k ⊕ Fin 3 → ℝ) :=
  (fun v : FullIndex k ⊕ Fin 3 → ℝ =>
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 2),v (Sum.inr 1),v (Sum.inr 0)]) ⁻¹'
    GoodStrips.partialGraph true (leastRootGraph (normalEquationGraph k n))

theorem gaussInverseEquationGraph_definable (k n : ℕ) : RD (gaussInverseEquationGraph k n) := by
  let e : FullIndex k ⊕ Fin 3 → FullIndex k ⊕ Fin 3 :=
    Sum.elim Sum.inl (fun j => Sum.inr (![2,1,0] j))
  exact (GoodStrips.partialGraph_definable true
    (leastRootGraph_definable (normalEquationGraph_definable k n))).preimage_comp e

private theorem derivative_plane_readout {k : ℕ} {C : FullCoefficients k × Tangent → ℝ}
    {F : FullCoefficients k} {z : ℝ × ℝ} (hC : DifferentiableAt ℝ C (F,![z.1,z.2])) :
    Preparation.derivX (fun p : ℝ × ℝ => C (F,![p.1,p.2])) z =
      graphDy C F ![z.1,z.2] := by
  let u : Tangent := ![z.1,z.2]
  have hy : HasDerivAt (fun t : ℝ => (![t,z.2] : Tangent)) yDirection z.1 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [yDirection] using hasDerivAt_id z.1
    · simpa [yDirection] using hasDerivAt_const z.1 z.2
  have h : HasDerivAt (fun t : ℝ => C (F,![t,z.2]))
      (graphDy C F u) z.1 := by
    have hF : HasDerivAt (fun _ : ℝ => F) 0 z.1 := hasDerivAt_const _ _
    rw [graphDy, joint_spatialDirection_eq _ C F u yDirection hC]
    exact hC.hasFDerivAt.comp_hasDerivAt z.1 (hF.prodMk hy)
  exact h.deriv

theorem gaussLeastRootGraph_locally_realizes (k n N : ℕ) (hN : 1≤N)
    (F : FullCoefficients k) (h0 : normalEquation k n ((F,0),0)=0)
    (hκ : normalEquation k (n+1) ((F,0),0)≠0)
    (hCy : graphDy (selectedPhysicalGraph k n) F 0=0)
    (hr : fderiv ℝ (graphDy (selectedPhysicalGraph k n) F) 0 yDirection ≠ 0) :
    ∀ᶠ v in 𝓝 (0:Tangent), ∀ r,
      Sum.elim F ![v 0,v 1,r] ∈ leastRootGraph (gaussInverseEquationGraph k n) ↔
        r=selectedGaussInverse k n (F,v) := by
  let C := selectedPhysicalGraph k n
  let Y := selectedGaussInverse k n
  let Q := leastRootGraph (normalEquationGraph k n)
  let planeToTan : ℝ × ℝ → Tangent := fun p => ![p.1,p.2]
  have hTan : Continuous planeToTan := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hTan0 : planeToTan 0=0 := by
    ext i
    fin_cases i <;> rfl
  have hinc : Continuous (fun p : ℝ × ℝ => (F,planeToTan p)) := continuous_const.prodMk hTan
  obtain ⟨_,hC,_,_⟩ := selectedPhysicalGraph_at_normalized k n (N+1) (by omega) F h0 hκ
  obtain ⟨hY0,hY,hEqY,hUniqY⟩ := selectedGaussInverse_at_normalized k n N hN F hC hCy hr
  have hC₁ : ContDiffAt ℝ (1:ℕ) C (F,0) :=
    hC.of_le (by exact_mod_cast (show 1≤N+1 by omega))
  obtain ⟨U,hOpen,hU,hCOn⟩ := hC₁.contDiffOn' (m := (1:ℕ)) le_rfl (by simp)
  have hCU : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (F,planeToTan p) ∈ U :=
    hinc.continuousAt.eventually (by simpa only [hTan0] using hOpen.eventually_mem hU)
  have hLoc := hTan.continuousAt.eventually (by
    rw [hTan0]
    exact normalLeastRootGraph_locally_realizes k n N hN F h0 hκ)
  obtain ⟨V,hV,hVO,hV0⟩ := eventually_nhds_iff.mp (hCU.and hLoc)
  let c : ℝ × ℝ → ℝ := fun p => C (F,planeToTan p)
  have hG : GoodStrips.RealizesOn Q F c V := by
    intro p hp t
    simpa [planeToTan,Q,c,C] using (hV p hp).2 t
  have hPart := GoodStrips.partialGraph_realizesOn hVO hG true
  let intoPlane : Tangent × ℝ → ℝ × ℝ := fun q => (q.2,q.1 1)
  have hInto : Continuous intoPlane :=
    continuous_snd.prodMk ((continuous_apply 1).comp continuous_fst)
  have hIntoZero : intoPlane (0,0)=0 := by rfl
  have hVLoc : ∀ᶠ q in 𝓝 ((0:Tangent),(0:ℝ)), intoPlane q ∈ V :=
    hInto.continuousAt.eventually (by simpa only [hIntoZero] using hVO.eventually_mem hV0)
  have hArg : ContinuousAt (fun q : Tangent × ℝ => ((F,q.1),q.2)) (0,0) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have hArgEq : ContinuousAt (fun q : Tangent × ℝ => (F,q.1)) (0,0) :=
    continuousAt_const.prodMk continuousAt_fst
  apply leastRootGraph_locally_realizes _ F (fun v => Y (F,v)) hY0
    (hY.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
  filter_upwards [hVLoc,hArg.eventually hUniqY,hArgEq.eventually hEqY] with q hq hu he
  have hCOn' : ContDiffOn ℝ (1:ℕ) C U := by simpa using hCOn
  have hDiff := (hCOn'.contDiffAt (hOpen.mem_nhds (hV _ hq).1)).differentiableAt (by norm_num)
  have hR := derivative_plane_readout (z:=intoPlane q) hDiff
  have hGraph := hPart (intoPlane q) hq (q.1 0)
  have hEq : Sum.elim F ![q.1 0,q.1 1,q.2] ∈ gaussInverseEquationGraph k n ↔
      gaussEquation C ((F,q.1),q.2)=0 := by
    change Sum.elim F ![q.2,q.1 1,q.1 0] ∈ GoodStrips.partialGraph true Q ↔ _
    rw [show Sum.elim F ![q.2,q.1 1,q.1 0] =
      Sum.elim F ![(intoPlane q).1,(intoPlane q).2,q.1 0] by rfl, hGraph]
    simp only [if_true] at *
    rw [show Preparation.derivX c (intoPlane q) = graphDy C F ![q.2,q.1 1] from hR]
    unfold gaussEquation
    exact ⟨fun h => sub_eq_zero.mpr h.symm,fun h => (sub_eq_zero.mp h).symm⟩
  rw [hEq]
  exact ⟨hu,fun h => by simpa [h,gaussEquation,sectionGaussY,Y] using sub_eq_zero.mpr he⟩

end PaperI.GaussAtlas
