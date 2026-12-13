import PaperILean.CommonNullFlux
import PaperILean.PreparationWhole
import PaperILean.GoodStripJetGraphs

/-! Differentiation in the actual flux coordinate, using fixed-format graphs
in the original algebraic seed coordinate, on either orientation. -/

namespace PaperI.CommonNullAssignment

open Set Filter FirstOrder MeasureTheory
open scoped Topology ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.Preparation PaperI.GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

theorem flux_inverse_smooth {α : ℝ → ℝ} {a b : ℝ} {pos : Bool}
    (hi : IntervalIntegrable α volume a b) (hc : ContDiffOn ℝ ∞ α (Ioo a b))
    (hs : ∀ z ∈ Ioo a b, residualSign (α z) pos) (e : UnitFluxData α a b pos) :
    ContDiffOn ℝ ∞ e.val.symm (Ioo 0 (flux α a b)) := by
  have hd := fluxReadout_derivative hi hc.continuousOn hs
  have hF : ContDiffOn ℝ ∞ (fluxReadout α a b pos) (Ioo a b) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
    exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
      hc.congr (fun z hz => (hd z hz).deriv)⟩
  have hE : ContDiffOn ℝ ∞ e.val (Ioo a b) := hF.congr e.property.2.2
  intro s hS
  have hSt : s ∈ e.val.target := by rw [e.property.2.1]; exact hS
  have hZ : e.val.symm s ∈ Ioo a b := by
    have hz := e.val.map_target hSt
    simpa only [e.property.1] using hz
  have hne : α (e.val.symm s) ≠ 0 := by
    have h := hs _ hZ
    cases pos
    · exact (show α (e.val.symm s) < 0 from h).ne
    · exact (show 0 < α (e.val.symm s) from h).ne'
  have hDer : HasDerivAt e.val (α (e.val.symm s)) (e.val.symm s) :=
    (hd _ hZ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hZ) e.property.2.2)
  exact (e.val.contDiffAt_symm_deriv hne hSt hDer
    (hE.contDiffAt (isOpen_Ioo.mem_nhds hZ))).contDiffWithinAt

def fluxPush (z : ℝ → ℝ) (f : Plane → ℝ) (q : Plane) : ℝ := f (z q.1,q.2)

def fluxDerivative (α : ℝ → ℝ) (f : Plane → ℝ) (q : Plane) : ℝ := derivX f q / α q.1

theorem derivX_fluxPush {f : Plane → ℝ} {z α : ℝ → ℝ} {q : Plane}
    (hz : HasDerivAt z (α (z q.1))⁻¹ q.1)
    (hf : DifferentiableAt ℝ (fun x => f (x,q.2)) (z q.1)) :
    derivX (fluxPush z f) q = fluxPush z (fluxDerivative α f) q := by
  change deriv ((fun x => f (x,q.2)) ∘ z) q.1 = deriv (fun x => f (x,q.2)) (z q.1) / α (z q.1)
  rw [(hf.hasDerivAt.scomp q.1 hz).deriv,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem derivY_fluxPush (z : ℝ → ℝ) (f : Plane → ℝ) (q : Plane) :
    derivY (fluxPush z f) q = fluxPush z (derivY f) q := rfl

private theorem derivX_eqOn {g f : Plane → ℝ} {s : Set Plane} (ho : IsOpen s) (h : EqOn g f s) :
    EqOn (derivX g) (derivX f) s := by
  intro q hq
  have hc : Continuous (fun x : ℝ => (x,q.2)) := continuous_id.prodMk continuous_const
  have ht : ∀ᶠ x in 𝓝 q.1, (x,q.2) ∈ s := hc.continuousAt (ho.mem_nhds (by simpa only [Prod.mk.eta] using hq))
  have he : (fun x => g (x,q.2)) =ᶠ[𝓝 q.1] (fun x => f (x,q.2)) := ht.mono (fun _ hx => h hx)
  exact he.deriv_eq

private theorem derivY_eqOn {g f : Plane → ℝ} {s : Set Plane} (ho : IsOpen s) (h : EqOn g f s) :
    EqOn (derivY g) (derivY f) s := by
  intro q hq
  have hc : Continuous (fun y : ℝ => (q.1,y)) := continuous_const.prodMk continuous_id
  have ht : ∀ᶠ y in 𝓝 q.2, (q.1,y) ∈ s := hc.continuousAt (ho.mem_nhds (by simpa only [Prod.mk.eta] using hq))
  have he : (fun y => g (q.1,y)) =ᶠ[𝓝 q.2] (fun y => f (q.1,y)) := ht.mono (fun _ hy => h hy)
  exact he.deriv_eq

def originalFluxJet (α : ℝ → ℝ) (f : Plane → ℝ) (i j : ℕ) : Plane → ℝ :=
  derivY^[j] ((fluxDerivative α)^[i] f)

/-- A nonvanishing flux operator and ordinary transverse derivative give
the actual mixed jets throughout the flux rectangle. -/
theorem actual_mixed_flux_jet {α : ℝ → ℝ} {a b u v : ℝ} {pos : Bool}
    (hi : IntervalIntegrable α volume a b) (hc : ContDiffOn ℝ ∞ α (Ioo a b))
    (hs : ∀ z ∈ Ioo a b, residualSign (α z) pos) (e : UnitFluxData α a b pos)
    (f : Plane → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioo a b ×ˢ Ioo u v)) (i j : ℕ) :
    EqOn (mixedJet (fluxPush e.val.symm f) i j)
      (fluxPush e.val.symm (originalFluxJet α f i j)) (Ioo 0 (flux α a b) ×ˢ Ioo u v) := by
  let Ω := Ioo a b ×ˢ Ioo u v
  let Ω' := Ioo 0 (flux α a b) ×ˢ Ioo u v
  have ho : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have ho' : IsOpen Ω' := isOpen_Ioo.prod isOpen_Ioo
  have hmap (q : Plane) (hq : q ∈ Ω') : (e.val.symm q.1,q.2) ∈ Ω := by
    refine ⟨?_,hq.2⟩
    have hz := e.val.map_target (show q.1∈e.val.target by rw [e.property.2.1]; exact hq.1)
    simpa only [e.property.1] using hz
  have halpha : ContDiffOn ℝ ∞ (fun q : Plane => α q.1) Ω :=
    hc.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)
  have hn (q : Plane) (hq : q ∈ Ω) : α q.1 ≠ 0 := by
    have hh := hs q.1 hq.1
    cases pos
    · exact (show α q.1 < 0 from hh).ne
    · exact (show 0 < α q.1 from hh).ne'
  have step {g : Plane → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) : ContDiffOn ℝ ∞ (fluxDerivative α g) Ω :=
    (contDiffOn_derivX ho hg).div halpha hn
  have hX (n : ℕ) :
      ContDiffOn ℝ ∞ ((fluxDerivative α)^[n] f) Ω ∧
      EqOn (horizontalJet (fluxPush e.val.symm f) n)
        (fluxPush e.val.symm ((fluxDerivative α)^[n] f)) Ω' := by
    induction n with
    | zero => exact ⟨hf,fun _ _ => rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',horizontalJet_succ]
      refine ⟨step ih.1,?_⟩
      intro q hq
      rw [derivX_eqOn ho' ih.2 hq]
      apply derivX_fluxPush (unit_flux_inverse_deriv hi hc.continuousOn hs e hq.1)
      have hcont := (contDiffOn_sectionX ih.1 (hmap q hq).2).contDiffAt
        (isOpen_Ioo.mem_nhds (hmap q hq).1)
      exact hcont.differentiableAt (by simp)
  have hY (n : ℕ) : EqOn (mixedJet (fluxPush e.val.symm f) i n)
      (fluxPush e.val.symm (originalFluxJet α f i n)) Ω' := by
    induction n with
    | zero => exact (hX i).2
    | succ n ih =>
      rw [mixedJet_succ_right,originalFluxJet,Function.iterate_succ_apply']
      intro q hq
      rw [derivY_eqOn ho' ih hq]
      rfl
  exact hY j

def divideGraph {σ : Type} (F G : Set ((σ ⊕ Fin 3) → ℝ)) : Set ((σ ⊕ Fin 3) → ℝ) :=
  {v | ∃ x : Fin 2 → ℝ,
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),x 0] ∈ F ∧
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),x 1] ∈ G ∧
    x 1≠0 ∧ v (Sum.inr 2)*x 1=x 0}

theorem divideGraph_definable {σ : Type} [Finite σ] {F G : Set ((σ ⊕ Fin 3) → ℝ)}
    (hF : RD F) (hG : RD G) : RD (divideGraph F G) := by
  let ζ := (σ ⊕ Fin 3) ⊕ Fin 2
  let e (i : Fin 2) : σ ⊕ Fin 3 → ζ := Sum.elim (Sum.inl ∘ Sum.inl)
    ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr i]
  let x : MvPolynomial ζ ℝ := MvPolynomial.X (Sum.inr 0)
  let y : MvPolynomial ζ ℝ := MvPolynomial.X (Sum.inr 1)
  let o : MvPolynomial ζ ℝ := MvPolynomial.X (Sum.inl (Sum.inr 2))
  have h := realDefinable_exists ((hF.preimage_comp (e 0)).inter ((hG.preimage_comp (e 1)).inter
    ((realPolynomial_zero_definable y).compl.inter (realPolynomial_zero_definable (o*y-x)))))
  convert h using 1
  ext q
  change (∃ v : Fin 2 → ℝ, _) ↔ ∃ w : Fin 2 → ℝ, _
  apply exists_congr
  intro w
  have he (i : Fin 2) : Sum.elim q w ∘ e i =
      Sum.elim (q ∘ Sum.inl) ![q (Sum.inr 0),q (Sum.inr 1),w i] := by
    funext t
    rcases t with t | t
    · rfl
    · fin_cases t <;> rfl
  simp only [mem_inter_iff,mem_preimage,mem_compl_iff,mem_setOf_eq,map_mul,map_sub,
    x,y,o,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr,sub_eq_zero,he]
  rfl

theorem divideGraph_realizes {σ : Type} {F G : Set ((σ ⊕ Fin 3) → ℝ)}
    {p : σ → ℝ} {f g : Plane → ℝ} {S : Set Plane}
    (hF : RealizesOn F p f S) (hG : RealizesOn G p g S) (hn : ∀ q ∈ S, g q≠0) :
    RealizesOn (divideGraph F G) p (fun q => f q/g q) S := by
  intro q hq y
  change (∃ x : Fin 2 → ℝ, Sum.elim p ![q.1,q.2,x 0] ∈ F ∧ Sum.elim p ![q.1,q.2,x 1] ∈ G ∧
    x 1≠0 ∧ y*x 1=x 0) ↔ y=f q/g q
  simp only [hF q hq,hG q hq]
  constructor
  · rintro ⟨x,hx₀,hx₁,_,h⟩
    rw [hx₀,hx₁] at h
    exact (eq_div_iff (hn q hq)).2 h
  · intro h
    exact ⟨![f q,g q],rfl,rfl,hn q hq,(eq_div_iff (hn q hq)).1 h⟩

def fluxJetGraph {σ : Type} (F A : Set ((σ ⊕ Fin 3) → ℝ)) (i j : ℕ) : Set ((σ ⊕ Fin 3) → ℝ) :=
  (partialGraph false)^[j] ((fun G => divideGraph (partialGraph true G) A)^[i] F)

theorem fluxJetGraph_definable {σ : Type} [Finite σ] {F A : Set ((σ ⊕ Fin 3) → ℝ)}
    (hF : RD F) (hA : RD A) (i j : ℕ) : RD (fluxJetGraph F A i j) := by
  have hX (n : ℕ) : RD ((fun G => divideGraph (partialGraph true G) A)^[n] F) := by
    induction n with
    | zero => exact hF
    | succ n ih => rw [Function.iterate_succ_apply']; exact divideGraph_definable (partialGraph_definable true ih) hA
  have hY (n : ℕ) : RD (fluxJetGraph F A i n) := by
    induction n with
    | zero => exact hX i
    | succ n ih => rw [fluxJetGraph,Function.iterate_succ_apply']; exact partialGraph_definable false ih
  exact hY j

theorem fluxJetGraph_realizes {σ : Type} {F A : Set ((σ ⊕ Fin 3) → ℝ)}
    {p : σ → ℝ} {f : Plane → ℝ} {α : ℝ → ℝ} {S : Set Plane}
    (ho : IsOpen S) (hF : RealizesOn F p f S)
    (hA : RealizesOn A p (fun q => α q.1) S) (hn : ∀ q ∈ S, α q.1≠0) (i j : ℕ) :
    RealizesOn (fluxJetGraph F A i j) p (originalFluxJet α f i j) S := by
  have hX (n : ℕ) : RealizesOn ((fun G => divideGraph (partialGraph true G) A)^[n] F) p
      ((fluxDerivative α)^[n] f) S := by
    induction n with
    | zero => exact hF
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact divideGraph_realizes (partialGraph_realizesOn ho ih true) hA hn
  have hY (n : ℕ) : RealizesOn (fluxJetGraph F A i n) p (originalFluxJet α f i n) S := by
    induction n with
    | zero => exact hX i
    | succ n ih =>
      rw [fluxJetGraph,originalFluxJet,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact partialGraph_realizesOn ho ih false
  exact hY j

end

end PaperI.CommonNullAssignment
