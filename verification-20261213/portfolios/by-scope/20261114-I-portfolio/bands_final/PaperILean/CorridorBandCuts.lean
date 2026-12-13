import PaperILean.CorridorBandBasePartition

/-! Uniform polynomial gates for dyadic width and signed residual bands.
Real cutoffs are parameters of this family, including instantiated real powers. -/

namespace PaperI.CorridorBands

open Set FirstOrder Filter
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

/-- Coefficient families use a tuple ordered by `(z,y,d(y,z))`. -/
def fieldGraph {α : Type*} (d : (α → ℝ) → (ℝ × ℝ) → ℝ) : Set ((α ⊕ Fin 3) → ℝ) :=
  {v | v (Sum.inr 2) = d (v ∘ Sum.inl) (v (Sum.inr 1),v (Sum.inr 0))}

def residualGraph {α : Type*} (M : Set ((α ⊕ Fin 2) → ℝ))
    (D : Set ((α ⊕ Fin 3) → ℝ)) : Set (((α ⊕ Unit) ⊕ Unit) → ℝ) :=
  {v | ∃ q : Fin 3 → ℝ,
      Sum.elim (fun i => v (Sum.inl (Sum.inl i))) ![v (Sum.inl (Sum.inr ())),q 0] ∈ M ∧
      Sum.elim (fun i => v (Sum.inl (Sum.inl i))) ![v (Sum.inl (Sum.inr ())),q 1] ∈ graphDerivativeRelation M ∧
      Sum.elim (fun i => v (Sum.inl (Sum.inl i))) ![v (Sum.inl (Sum.inr ())),q 0,q 2] ∈ D ∧
      v (Sum.inr ()) = q 1-q 2}

theorem residualGraph_definable {α : Type*} [Finite α]
    {M : Set ((α ⊕ Fin 2) → ℝ)} {D : Set ((α ⊕ Fin 3) → ℝ)}
    (hM : RD M) (hD : RD D) : RD (residualGraph M D) := by
  let β := ((α ⊕ Unit) ⊕ Unit) ⊕ Fin 3
  let p : α → β := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let z : β := Sum.inl (Sum.inl (Sum.inr ()))
  let out : β := Sum.inl (Sum.inr ())
  let E (i : Fin 3) : α ⊕ Fin 2 → β := Sum.elim p ![z,Sum.inr i]
  let F : α ⊕ Fin 3 → β := Sum.elim p ![z,Sum.inr 0,Sum.inr 2]
  let q : MvPolynomial β ℝ := MvPolynomial.X out -
    (MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inr 2))
  have h := realDefinable_exists ((hM.preimage_comp (E 0)).inter
    (((graphDerivativeRelation_definable hM).preimage_comp (E 1)).inter
    ((hD.preimage_comp F).inter (realPolynomial_zero_definable q))))
  convert h using 1
  ext v
  simp only [residualGraph,mem_setOf_eq,mem_inter_iff,mem_preimage,q,out,map_sub,MvPolynomial.eval_X,
    sub_eq_zero,Sum.elim_inl,Sum.elim_inr]
  apply exists_congr
  intro a
  have he (i : Fin 3) : Sum.elim v a ∘ E i =
      Sum.elim (fun k => v (Sum.inl (Sum.inl k))) ![v (Sum.inl (Sum.inr ())),a i] := by
    funext k
    rcases k with k | k
    · rfl
    · fin_cases k <;> rfl
  have hf : Sum.elim v a ∘ F =
      Sum.elim (fun k => v (Sum.inl (Sum.inl k))) ![v (Sum.inl (Sum.inr ())),a 0,a 2] := by
    funext k
    rcases k with k | k
    · rfl
    · fin_cases k <;> rfl
  rw [he,he,hf]
  rfl

theorem residualGraph_realize {α : Type*} {d : (α → ℝ) → (ℝ × ℝ) → ℝ}
    (M : Set ((α ⊕ Fin 2) → ℝ)) (p : α → ℝ) (f : ℝ → ℝ) (z a : ℝ)
    (hM : ∀ᶠ t in 𝓝 z, ∀ y : ℝ, Sum.elim p ![t,y] ∈ M ↔ y = f t)
    (hf : DifferentiableAt ℝ f z) :
    Sum.elim (Sum.elim p (fun _ => z)) (fun _ => a) ∈ residualGraph M (fieldGraph d) ↔
      a = deriv f z - d p (f z,z) := by
  have hz := Filter.Eventually.self_of_nhds hM
  change (∃ q : Fin 3 → ℝ, Sum.elim p ![z,q 0] ∈ M ∧
      Sum.elim p ![z,q 1] ∈ graphDerivativeRelation M ∧
      Sum.elim p ![z,q 0,q 2] ∈ fieldGraph d ∧ a = q 1-q 2) ↔ _
  have hd (m : ℝ) : Sum.elim p ![z,m] ∈ graphDerivativeRelation M ↔ m = deriv f z := by
    rw [graphDerivativeRelation_realize_iff_of_local_graph M p f z m hM]
    constructor
    · intro h
      exact h.deriv.symm
    · rintro rfl
      exact hf.hasDerivAt
  constructor
  · rintro ⟨q,hq₀,hq₁,hq₂,ha⟩
    have h₀ := (hz (q 0)).mp hq₀
    have h₁ := (hd (q 1)).mp hq₁
    have h₂ : q 2 = d p (q 0,z) := hq₂
    rw [h₀] at h₂
    simpa only [h₁,h₂] using ha
  · intro h
    exact ⟨![f z,deriv f z,d p (f z,z)],(hz _).mpr rfl,(hd _).mpr rfl,rfl,h⟩

inductive CorridorGate where
  | smallLow
  | smallHigh (positive : Bool)
  | largeLow
  | largeMedium (positive : Bool)
  | largeHigh (positive : Bool)
  deriving DecidableEq, Fintype

/-- Coordinates are small cutoff, lower and upper width, low and high
residual cutoffs, and lower and upper medium band edges. -/
def gateContains (g : CorridorGate) (v : Fin 7 → ℝ) (w a : ℝ) : Prop :=
  match g with
  | .smallLow => w ≤ v 0 ∧ |a| ≤ 1
  | .smallHigh s => w ≤ v 0 ∧ 1 < |a| ∧ residualSign a s
  | .largeLow => v 0 < w ∧ v 1 ≤ w ∧ w < v 2 ∧ |a| ≤ v 3
  | .largeMedium s => v 0 < w ∧ v 1 ≤ w ∧ w < v 2 ∧
      v 3 < |a| ∧ |a| < v 4 ∧ residualSign a s ∧ v 5 ≤ |a| ∧ |a| < v 6
  | .largeHigh s => v 0 < w ∧ v 1 ≤ w ∧ w < v 2 ∧ v 4 ≤ |a| ∧ residualSign a s

private theorem realPolynomial_abs_le_definable {β : Type*} [Finite β]
    (a b : MvPolynomial β ℝ) : RD {v | |MvPolynomial.eval v a| ≤ MvPolynomial.eval v b} := by
  convert (realPolynomial_le_definable a b).inter (realPolynomial_le_definable (-a) b) using 1
  ext v
  simp only [mem_setOf_eq,mem_inter_iff,map_neg,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem realPolynomial_abs_lt_definable {β : Type*} [Finite β]
    (a b : MvPolynomial β ℝ) : RD {v | |MvPolynomial.eval v a| < MvPolynomial.eval v b} := by
  convert (realPolynomial_lt_definable a b).inter (realPolynomial_lt_definable (-a) b) using 1
  ext v
  simp only [mem_setOf_eq,mem_inter_iff,map_neg,abs_lt]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem gateContains_definable {β : Type*} [Finite β] (g : CorridorGate)
    (c : Fin 7 → β) (w a : β) : RD {v | gateContains g (v ∘ c) (v w) (v a)} := by
  let W : MvPolynomial β ℝ := MvPolynomial.X w
  let A : MvPolynomial β ℝ := MvPolynomial.X a
  let V (i : Fin 7) : MvPolynomial β ℝ := MvPolynomial.X (c i)
  have hWsmall : RD {v : β → ℝ | v w ≤ v (c 0)} := by
    simpa only [W,V,MvPolynomial.eval_X] using realPolynomial_le_definable W (V 0)
  have hWin : RD {v : β → ℝ | v (c 0) < v w ∧ v (c 1) ≤ v w ∧ v w < v (c 2)} := by
    have hl := realCoordinate_lt_definable (c 0) w
    have hb : RD {v : β → ℝ | v (c 1) ≤ v w} := by
      simpa only [W,V,MvPolynomial.eval_X] using realPolynomial_le_definable (V 1) W
    exact hl.inter (hb.inter (realCoordinate_lt_definable w (c 2)))
  have hle (i : Fin 7) : RD {v : β → ℝ | |v a| ≤ v (c i)} := by
    simpa only [A,V,MvPolynomial.eval_X] using realPolynomial_abs_le_definable A (V i)
  have hlt (i : Fin 7) : RD {v : β → ℝ | |v a| < v (c i)} := by
    simpa only [A,V,MvPolynomial.eval_X] using realPolynomial_abs_lt_definable A (V i)
  have hl (i : Fin 7) : RD {v : β → ℝ | v (c i) < |v a|} := by
    simpa only [compl_setOf,not_le] using (hle i).compl
  have hge (i : Fin 7) : RD {v : β → ℝ | v (c i) ≤ |v a|} := by
    simpa only [compl_setOf,not_lt] using (hlt i).compl
  have hsmall : RD {v : β → ℝ | |v a| ≤ 1} := by
    simpa only [A,MvPolynomial.eval_X,MvPolynomial.eval_C] using
      realPolynomial_abs_le_definable A (MvPolynomial.C 1)
  have hlarge : RD {v : β → ℝ | 1 < |v a|} := by
    simpa only [compl_setOf,not_le] using hsmall.compl
  have hsign (s : Bool) : RD {v : β → ℝ | residualSign (v a) s} := by
    cases s
    · simpa only [residualSign,Bool.false_eq_true,if_false,A,MvPolynomial.eval_X,MvPolynomial.eval_C] using
        realPolynomial_lt_definable A (MvPolynomial.C 0)
    · simpa only [residualSign,if_true,A,MvPolynomial.eval_X,MvPolynomial.eval_C] using
        realPolynomial_lt_definable (MvPolynomial.C 0) A
  cases g with
  | smallLow => exact hWsmall.inter hsmall
  | smallHigh s => exact hWsmall.inter (hlarge.inter (hsign s))
  | largeLow =>
      convert hWin.inter (hle 3) using 1
      ext v
      simp only [gateContains,mem_setOf_eq,mem_inter_iff,Function.comp_def]
      tauto
  | largeMedium s =>
      convert hWin.inter ((hl 3).inter ((hlt 4).inter ((hsign s).inter ((hge 5).inter (hlt 6))))) using 1
      ext v
      simp only [gateContains,mem_setOf_eq,mem_inter_iff,Function.comp_def]
      tauto
  | largeHigh s =>
      convert hWin.inter ((hge 4).inter (hsign s)) using 1
      ext v
      simp only [gateContains,mem_setOf_eq,mem_inter_iff,Function.comp_def]
      tauto

def gateLocus {α : Type*} (W R : Set (((α ⊕ Unit) ⊕ Unit) → ℝ))
    (g : CorridorGate) : Set ((((α ⊕ Fin 7) ⊕ Unit)) → ℝ) :=
  {p | ∃ q : Fin 2 → ℝ,
    let v := Sum.elim (fun k => p (Sum.inl (Sum.inl k))) (fun _ => p (Sum.inr ()))
    Sum.elim v (fun _ => q 0) ∈ W ∧ Sum.elim v (fun _ => q 1) ∈ R ∧
    gateContains g (fun i => p (Sum.inl (Sum.inr i))) (q 0) (q 1)}

theorem gateLocus_definable {α : Type*} [Finite α]
    {W R : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hW : RD W) (hR : RD R)
    (g : CorridorGate) : RD (gateLocus W R g) := by
  let β := (((α ⊕ Fin 7) ⊕ Unit) ⊕ Fin 2)
  let p : α ⊕ Unit → β := Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
  let c : Fin 7 → β := Sum.inl ∘ Sum.inl ∘ Sum.inr
  have h := realDefinable_exists ((rankedScalar_definable_at W hW p (Sum.inr 0)).inter
    ((rankedScalar_definable_at R hR p (Sum.inr 1)).inter
      (gateContains_definable g c (Sum.inr 0) (Sum.inr 1))))
  convert h using 1
  ext v
  simp only [gateLocus,mem_setOf_eq,mem_inter_iff,Function.comp_def,Sum.elim_inl,Sum.elim_inr,p,c]
  apply exists_congr
  intro q
  change (_ ∧ _ ∧ _) ↔ Sum.elim ((Sum.elim v q) ∘ p) (fun _ => q 0) ∈ W ∧
    Sum.elim ((Sum.elim v q) ∘ p) (fun _ => q 1) ∈ R ∧
    gateContains g (fun i => v (Sum.inl (Sum.inr i))) (q 0) (q 1)
  have hp : (Sum.elim v q) ∘ p =
      Sum.elim (fun k => v (Sum.inl (Sum.inl k))) (fun _ : Unit => v (Sum.inr ())) := by
    funext x
    rcases x with x | x
    · rfl
    · cases x
      rfl
  rw [hp]

theorem gateLocus_realize {α : Type*} (W R : Set (((α ⊕ Unit) ⊕ Unit) → ℝ))
    (p : α → ℝ) (c : Fin 7 → ℝ) (z w a : ℝ) (g : CorridorGate)
    (hW : ∀ x : ℝ, Sum.elim (Sum.elim p (fun _ => z)) (fun _ => x) ∈ W ↔ x = w)
    (hR : ∀ x : ℝ, Sum.elim (Sum.elim p (fun _ => z)) (fun _ => x) ∈ R ↔ x = a) :
    Sum.elim (Sum.elim p c) (fun _ => z) ∈ gateLocus W R g ↔ gateContains g c w a := by
  change (∃ q : Fin 2 → ℝ, Sum.elim (Sum.elim p (fun _ => z)) (fun _ => q 0) ∈ W ∧
    Sum.elim (Sum.elim p (fun _ => z)) (fun _ => q 1) ∈ R ∧ gateContains g c (q 0) (q 1)) ↔ _
  simp only [hW,hR]
  constructor
  · rintro ⟨q,hq₀,hq₁,h⟩
    simpa only [hq₀,hq₁] using h
  · intro h
    exact ⟨![w,a],rfl,rfl,h⟩

end

end PaperI.CorridorBands
