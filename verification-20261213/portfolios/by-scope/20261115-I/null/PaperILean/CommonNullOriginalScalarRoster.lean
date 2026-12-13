import PaperILean.CommonNullGraphOperations
import PaperILean.OriginalGaussJointPolynomial
import PaperILean.OriginalUpperNormalPullback
import PaperILean.OriginalHaarWindowPivot

/-! Literal joint scalar graphs on the original selected null sheet. The
coefficient parameters include every coefficient of the complete phase.
The zero order scalar is retained separately from the bounded positive
normal values, since only its first intrinsic derivatives are conditioned. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

/-- The coefficient block comes first. Additional parameters encode the
selected branch and the original physical window without replacing the phase. -/
abbrev NullScalarParameters (k : ℕ) (σ : Type) := MonomialIndex k ⊕ σ

/-- Read the original normal derivative on the selected graph. -/
def nullNormalScalar {k : ℕ} (F : CoefficientSpace k) (c : Plane → ℝ)
    (r : ℕ) (q : Plane) : ℝ := originalNormalPhase F r ![c q,q.1,q.2]

private def nullLiftValues {k : ℕ} {σ : Type} :
    MonomialIndex k ⊕ Fin 3 → (NullScalarParameters k σ ⊕ Fin 3) ⊕ Unit :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) ![Sum.inr (),Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1)]

private def nullGraphValues {α : Type} : α ⊕ Fin 3 → (α ⊕ Fin 3) ⊕ Unit :=
  Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr ()]

/-- Use the selected normal root as the sole quantified witness. This joint
relation does not take a separate graph for any normal scalar. -/
def nullNormalScalarGraph {k : ℕ} {σ : Type}
    (G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)) (r : ℕ) :
    Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ) :=
  {v | ∃ root : Unit → ℝ,
    (Sum.elim v root) ∘ nullGraphValues ∈ G ∧
      eval (Sum.elim v root) (rename nullLiftValues
        (originalPolynomialLinearFamily k (originalNormalLinear r))) = v (Sum.inr 2)}

theorem nullNormalScalarGraph_definable {k : ℕ} {σ : Type} [Finite σ]
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)} (hG : RD G) (r : ℕ) :
    RD (nullNormalScalarGraph G r) := by
  let q : MvPolynomial ((NullScalarParameters k σ ⊕ Fin 3) ⊕ Unit) ℝ :=
    rename nullLiftValues (originalPolynomialLinearFamily k (originalNormalLinear r))
  have hp := realPolynomial_zero_definable (q-X (.inl (.inr 2)))
  convert realDefinable_exists ((hG.preimage_comp nullGraphValues).inter hp) using 1
  ext v
  apply exists_congr
  intro root
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,map_sub,eval_X,Sum.elim_inl,sub_eq_zero]
  rfl

theorem nullNormalScalarGraph_realize {k : ℕ} {σ : Type}
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)}
    {p : NullScalarParameters k σ → ℝ} {c : Plane → ℝ} {E : Set Plane}
    (hG : RealizesOn G p c E) (r : ℕ) :
    RealizesOn (nullNormalScalarGraph G r) p (nullNormalScalar (p ∘ Sum.inl) c r) E := by
  intro x hx z
  change (∃ root : Unit → ℝ, Sum.elim (Sum.elim p ![x.1,x.2,z]) root ∘ nullGraphValues∈G ∧ _) ↔ _
  have h₁ (root : Unit → ℝ) :
      Sum.elim (Sum.elim p ![x.1,x.2,z]) root ∘ nullGraphValues = Sum.elim p ![x.1,x.2,root ()] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have h₂ (root : Unit → ℝ) :
      Sum.elim (Sum.elim p ![x.1,x.2,z]) root ∘ nullLiftValues =
        Sum.elim (p ∘ Sum.inl) ![root (),x.1,x.2] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  simp only [h₁,eval_rename,h₂,originalPolynomialLinearFamily_eval,originalNormalLinear_apply,
    ← originalNormalPhase_eq_eval,hG x hx]
  constructor
  · rintro ⟨root,hroot,he⟩
    simpa only [hroot,nullNormalScalar,originalNormalPhase_eq_eval,originalNormalPolynomial,
      Sum.elim_inr] using he.symm
  · intro he
    refine ⟨fun _ => c x,rfl,?_⟩
    simpa only [nullNormalScalar,originalNormalPhase_eq_eval,originalNormalPolynomial,
      Sum.elim_inr] using he.symm

theorem nullNormalScalar_contDiffOn {k : ℕ} (F : CoefficientSpace k) {c : Plane → ℝ}
    {E : Set Plane} (hc : ContDiffOn ℝ ∞ c E) (r : ℕ) :
    ContDiffOn ℝ ∞ (nullNormalScalar F c r) E := by
  apply (originalNormalPhase_contDiff F r ∞).contDiffOn.comp _ (mapsTo_univ _ _)
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact hc
  · exact contDiff_fst.contDiffOn
  · exact contDiff_snd.contDiffOn

/-- Along the selected graph, a positive normal value equals the actual
same-order derivative at the origin of the full moving normalized phase. -/
theorem nullNormalScalar_refocused {k : ℕ} (F : CoefficientSpace k) (c : Plane → ℝ)
    (r : ℕ) (hr : 1≤r) (q : Plane) (g : Fin 6 → ℝ)
    (hx : g 2=c q) (hy : g 4=q.1) (hz : g 5=q.2) :
    nullNormalScalar F c r q = originalNormalPhase (originalUpperCoefficientPullback F g) r 0 := by
  rw [originalUpperCoefficientPullback_normal F g r hr]
  have he : originalUpperAffineEval g 0 = ![c q,q.1,q.2] := by
    ext i
    fin_cases i <;> simp [originalUpperAffineEval,hx,hy,hz]
  rw [he]
  rfl

private def nullNormalWeight {k : ℕ} (r : ℕ) (a : MonomialIndex k) : ℝ :=
  eval (0 : PhysicalSpace) (originalNormalLinear r (monomial (monomialExponent a) 1))

theorem originalNormalPhase_zero_sum {k : ℕ} (F : CoefficientSpace k) (r : ℕ) :
    originalNormalPhase F r 0 = ∑ a, F a * nullNormalWeight r a := by
  rw [originalNormalPhase_eq_eval, originalNormalPolynomial, ← originalNormalLinear_apply,
    ← originalPolynomialLinearFamily_eval]
  simp [originalPolynomialLinearFamily, eval_rename, nullNormalWeight, Function.comp_def]

def nullOriginalNormalBudget (k : ℕ) : ℝ :=
  1+∑ i : Fin k, ∑ a : MonomialIndex k, |nullNormalWeight (i.val+1) a|

theorem nullOriginalNormalBudget_pos (k : ℕ) : 0 < nullOriginalNormalBudget k := by
  unfold nullOriginalNormalBudget
  positivity

/-- The complete normalized phase gives the positive scalar amplitude at
the chosen root. The calculation includes every original coefficient. -/
theorem nullNormalScalar_bound_of_refocused {k : ℕ} (F : CoefficientSpace k)
    (c : Plane → ℝ) (i : Fin k) (q : Plane) (g : Fin 6 → ℝ)
    (hx : g 2=c q) (hy : g 4=q.1) (hz : g 5=q.2)
    {R : ℝ} (hR : 0≤R) (hn : coefficientEuclideanNorm (originalUpperCoefficientPullback F g)≤R) :
    |nullNormalScalar F c (i.val+1) q| ≤ nullOriginalNormalBudget k * R := by
  let J := originalUpperCoefficientPullback F g
  rw [nullNormalScalar_refocused F c (i.val+1) (by omega) q g hx hy hz,
    originalNormalPhase_zero_sum]
  have hJ (a : MonomialIndex k) : |J a| ≤ R := (abs_le_sqrt_sum_sq J a).trans hn
  have hterm (a : MonomialIndex k) :
      |J a * nullNormalWeight (i.val+1) a| ≤ |nullNormalWeight (i.val+1) a| * R := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hJ a) (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun a _ => hterm a)).trans
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hR
  have h := Finset.single_le_sum (f := fun i : Fin k => ∑ a : MonomialIndex k,
    |nullNormalWeight (i.val+1) a|)
    (fun b (_ : b ∈ Finset.univ) => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (Finset.mem_univ i)
  exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- The original parent may have large values in the absolute RQ
coordinates. A single reference value per patch handles the additive
constant. Its horizontal derivative is prepared as its own bounded field. -/
abbrev NullReadoutIndex (k : ℕ) := Fin k ⊕ Fin 3

def nullScalarRoster {k : ℕ} (F : CoefficientSpace k) (c : Plane → ℝ)
    (reference : ℝ) : NullReadoutIndex k → Plane → ℝ
  | .inl i => nullNormalScalar F c (i.val+1)
  | .inr i => fun q => ![
      nullNormalScalar F c 0 q-reference,
      Preparation.derivX (nullNormalScalar F c 0) q,
      Preparation.derivX (Preparation.derivX c) q] i

theorem nullScalarRoster_contDiffOn {k : ℕ} (F : CoefficientSpace k) {c : Plane → ℝ}
    {E : Set Plane} (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (reference : ℝ) :
    ∀ i, ContDiffOn ℝ ∞ (nullScalarRoster F c reference i) E := by
  rintro (i | i)
  · exact nullNormalScalar_contDiffOn F hc _
  · fin_cases i
    · exact (nullNormalScalar_contDiffOn F hc 0).sub contDiffOn_const
    · exact Preparation.contDiffOn_derivX hE (nullNormalScalar_contDiffOn F hc 0)
    · exact Preparation.contDiffOn_derivX hE (Preparation.contDiffOn_derivX hE hc)

def nullScalarRosterGraph {k : ℕ} {σ : Type}
    (G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)) (reference : NullScalarParameters k σ)
    : NullReadoutIndex k → Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)
  | .inl i => nullNormalScalarGraph G (i.val+1)
  | .inr i => ![
      scalarOperationGraph (nullNormalScalarGraph G 0) (nullNormalScalarGraph G 0)
        (X (Sum.inr 2)-X (Sum.inl reference)),
      partialGraph true (nullNormalScalarGraph G 0),
      partialGraph true (partialGraph true G)] i

theorem nullScalarRosterGraph_definable {k : ℕ} {σ : Type} [Finite σ]
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)} (hG : RD G)
    (reference : NullScalarParameters k σ) : ∀ i, RD (nullScalarRosterGraph G reference i) := by
  rintro (i | i)
  · exact nullNormalScalarGraph_definable hG _
  · fin_cases i
    · exact scalarOperationGraph_definable (nullNormalScalarGraph_definable hG 0)
        (nullNormalScalarGraph_definable hG 0) _
    · exact partialGraph_definable true (nullNormalScalarGraph_definable hG 0)
    · exact partialGraph_definable true (partialGraph_definable true hG)

theorem nullScalarRosterGraph_realize {k : ℕ} {σ : Type}
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)}
    {p : NullScalarParameters k σ → ℝ} {c : Plane → ℝ} {E : Set Plane}
    (hE : IsOpen E) (hG : RealizesOn G p c E) (reference : NullScalarParameters k σ) :
    ∀ i, RealizesOn (nullScalarRosterGraph G reference i) p
      (nullScalarRoster (p ∘ Sum.inl) c (p reference) i) E := by
  let h0 := nullNormalScalarGraph_realize hG 0
  rintro (i | i)
  · exact nullNormalScalarGraph_realize hG _
  · fin_cases i
    · change RealizesOn (scalarOperationGraph (nullNormalScalarGraph G 0) (nullNormalScalarGraph G 0)
          (X (Sum.inr 2)-X (Sum.inl reference))) p
          (fun q => nullNormalScalar (p ∘ Sum.inl) c 0 q-p reference) E
      intro q hq z
      rw [scalarOperationGraph_realize h0 h0 (X (Sum.inr 2)-X (Sum.inl reference)) q hq]
      simp only [map_sub,eval_X,Sum.elim_inl,Sum.elim_inr]
      rfl
    · exact partialGraph_realizesOn hE h0 true
    · exact partialGraph_realizesOn hE (partialGraph_realizesOn hE hG true) true

end

end PaperI.CommonNullAssignment
