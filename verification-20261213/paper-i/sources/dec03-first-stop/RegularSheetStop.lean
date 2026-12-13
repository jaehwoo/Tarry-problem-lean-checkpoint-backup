import RegularArcShellStop
import RegularActualSheetPartition
import OrdinarySheetRegularity
import ArcBoundaryCuts
import JointCutLists
import PaperILean.ScalarFrontierTopology108
import PaperILean.PublishedScalarFiniteFibers

open Set Filter MeasureTheory Topology
open RegularIntervalPreparation
noncomputable section

namespace PaperI.RegularSheetStop
open RegularCorrectionDerivative RegularSectionDifferential RegularOrdinarySheets

def pack {ρ : Type} (x : ρ → ℝ) (s : ℝ) : ρ ⊕ Unit → ℝ :=
  Sum.elim x (fun _ => s)

theorem measurable_pack {ρ : Type} {X : Type*} [MeasurableSpace X]
    {x : X → ρ → ℝ} {s : X → ℝ} (hx : Measurable x) (hs : Measurable s) :
    Measurable (fun p => pack (x p) (s p)) := by
  apply measurable_pi_lambda
  rintro (i | i)
  · exact (measurable_pi_apply i).comp hx
  · exact hs

/-- Outside the sheet domain the extension is zero. -/
def sheetValue {ρ : Type} {j : Fin 6} {W : Set (ρ ⊕ Fin 6 → ℝ)}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (i : Fin C.count) (p : (ρ → ℝ) × ℝ) : Fin 6 → ℝ :=
  (C.domain i).indicator (C.sectionMap i) (pack p.1 p.2)

theorem measurable_sheetValue {ρ : Type} [Fintype ρ] {j : Fin 6} {W : Set (ρ ⊕ Fin 6 → ℝ)}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) (i : Fin C.count) :
    Measurable (sheetValue C i) := by
  have hD := C.domain_measurable i
  have h : Measurable ((C.domain i).indicator (C.sectionMap i)) := by
    apply measurable_of_restrict_of_restrict_compl hD
    · change Measurable (fun p : C.domain i => (C.domain i).indicator (C.sectionMap i) p)
      simpa only [indicator_of_mem, Subtype.property] using C.section_measurable i
    · change Measurable (fun p : ↥((C.domain i)ᶜ) => (C.domain i).indicator (C.sectionMap i) p)
      have ho (p : ↥((C.domain i)ᶜ)) : (p : ρ ⊕ Unit → ℝ) ∉ C.domain i := p.2
      convert (measurable_const :
        Measurable (fun _ : ↥((C.domain i)ᶜ) => (0 : Fin 6 → ℝ))) using 1
      funext p
      exact indicator_of_not_mem (ho p) _
  exact h.comp (measurable_pack measurable_fst measurable_snd)

/-- Endpoints at inactive parameters are equal to zero. At active parameters
the speed is the actual omitted body derivative on the given sheet. -/
def Stops {X : Type*} [MeasurableSpace X] (c : RegularClockComponent) (side : HalfArcEnd)
    (M : ℝ) (a b : X → ℝ) (g : X × ℝ → Fin 6 → ℝ) : Prop :=
  let speed := arcClock c a b g
  Measurable speed ∧
  (∀ n x, halfArcTail side a b speed n x ≤ ((1 + M) * (b x - a x)) / 2^(n+1)) ∧
  ∃ stop : X → ℕ, Measurable stop ∧
    (∀ n, {x | stop x = n} = {x | halfArcTail side a b speed n x ≤ 1} ∩
      ⋂ j : Fin n, {x | 1 < halfArcTail side a b speed j.val x}) ∧
    ∀ x, stop x ≤ (⌈(1+M)*M⌉₊).log2 + 1 ∧ halfArcTail side a b speed (stop x) x ≤ 1 ∧
      ∀ j < stop x, 1 < halfArcTail side a b speed j x

theorem first_sheet_stop {ρ : Type} [Fintype ρ] {k : ℕ}
    (S : (ρ → ℝ) → AugmentedState k) (rows : Fin 5 → AugmentedCoordinateIndex k)
    (cols : Fin 5 → Fin 6) (q : Fin 5 → ℝ) (j : Fin 6)
    (W : Set ((ρ ⊕ Fin 6) → ℝ)) (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (i : Fin C.count) (hlevel : ∀ x z, Sum.elim x z ∈ W → orbitOutputMap (S x) rows z = q)
    (hpivot : ∀ x z, Sum.elim x z ∈ W →
      ((augmentedOrbitMatrix k (augmentedPullback (S x) z)).submatrix rows cols).det ≠ 0)
    (htan : ∀ x z, Sum.elim x z ∈ W →
      IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) z) j)
    (c : RegularClockComponent) (side : HalfArcEnd) (M : ℝ) (hM : 0 ≤ M)
    (hwindow : ∀ x z, Sum.elim x z ∈ W → ∀ l, |z l| ≤ M)
    (a b : (ρ → ℝ) → ℝ) (ha : Measurable a) (hb : Measurable b) (hab : ∀ x, a x ≤ b x)
    (hon : ∀ x s, s ∈ Ioo (a x) (b x) → pack x s ∈ C.domain i) :
    Stops c side M a b (sheetValue C i) := by
  have germ (x : ρ → ℝ) (s : ℝ) (hs : s ∈ Ioo (a x) (b x)) := by
    let f := fun t => C.sectionMap i (pack x t)
    let g := fun t => sheetValue C i (x,t)
    have hactive : ∀ᶠ t in 𝓝 s, pack x t ∈ C.domain i :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (hon x)
    have he : g =ᶠ[𝓝 s] f := hactive.mono fun t ht => indicator_of_mem ht _
    obtain ⟨hf,hv,hh⟩ := RegularOrdinarySheet.analytic_sheet_on_domain_interior S rows cols q j W C i x s
      hactive (hlevel x) (hpivot x) (htan x)
    have hgd : DifferentiableAt ℝ g s := (hf.congr he.symm).differentiableAt
    have hc : ∀ᶠ t in 𝓝 s, g t j = t := by
      filter_upwards [he,hh] with t ht hu
      exact (congrFun ht j).trans hu.2
    have hone : deriv g s j = 1 := ((hasDerivAt_pi.mp hgd.hasDerivAt) j).unique
      ((hasDerivAt_id s).congr_of_eventuallyEq hc)
    have hm (l : Fin 6) : |deriv g s l| ≤ |deriv g s j| := by
      rw [hone,abs_one]
      rw [← ((hasDerivAt_pi.mp hgd.hasDerivAt) l).deriv]
      have heq : (fun t => g t l) =ᶠ[𝓝 s] (fun t => f t l) := he.mono fun t ht => congrFun ht l
      rw [heq.deriv_eq]
      exact hv l
    have hW : Sum.elim x (f s) ∈ W := by
      have h := (C.cover (pack x s) (mem_univ _) (f s)).mpr ⟨i,hactive.self_of_nhds,rfl⟩
      change (Sum.elim (pack x s) (f s) ∘ _) ∈ W ∧ _ at h
      convert h.1 using 1
      funext v
      cases v <;> rfl
    exact (show g s j = s ∧ DifferentiableAt ℝ g s ∧
      (∀ l, |deriv g s l| ≤ |deriv g s j|) ∧ (∀ l, |g s l| ≤ M) from
      ⟨hc.self_of_nhds,hgd,hm,he.self_of_nhds.symm ▸ hwindow x (f s) hW⟩)
  exact first_actual_arc_stop c side M hM a b ha hb hab _ (measurable_sheetValue C i)
    (fun _ => j) (fun x s h => (germ x s h).1) (fun x s h => (germ x s h).2.1)
    (fun x s h => (germ x s h).2.2.1) (fun x s h => (germ x s h).2.2.2)

/-- Fixing the truth value of each predicate encodes both branches, including
domains where a rate is absent or identically zero. -/
def branchSet {ρ I : Type} (D : Set (ρ ⊕ Unit → ℝ)) (A : I → Set (ρ ⊕ Unit → ℝ))
    (mask : I → Bool) (a b : (ρ → ℝ) → ℝ) : Set (ρ → ℝ) :=
  {x | a x < b x ∧ pack x ((a x + b x)/2) ∈ D ∧
    ∀ i, (pack x ((a x + b x)/2) ∈ A i ↔ mask i = true)}

private theorem branchSet_borel {ρ I : Type} [Fintype ρ] [Fintype I]
    {D : Set (ρ ⊕ Unit → ℝ)} (hD : MeasurableSet D)
    {A : I → Set (ρ ⊕ Unit → ℝ)} (hA : ∀ i, MeasurableSet (A i))
    (mask : I → Bool) {a b : (ρ → ℝ) → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet (branchSet D A mask a b) := by
  let mid := fun x => pack x ((a x + b x)/2)
  have hm : Measurable mid := measurable_pack measurable_id ((ha.add hb).div_const 2)
  have hi (i : I) : MeasurableSet {x | mid x ∈ A i ↔ mask i = true} := by
    cases h : mask i
    · simpa only [Bool.false_eq_true, iff_false] using (hm (hA i)).compl
    · simpa only [iff_true] using hm (hA i)
  have he : branchSet D A mask a b = {x | a x < b x} ∩ (mid ⁻¹' D ∩ ⋂ i, {x | mid x ∈ A i ↔ mask i = true}) := by ext x; simp [branchSet,mid]
  rw [he]
  exact (measurableSet_lt ha hb).inter ((hm hD).inter (MeasurableSet.iInter hi))

/-- The indexed cut list and every first-stop certificate on a single sheet. -/
def SheetPreparation {ρ I K : Type} [Fintype ρ] {j : Fin 6} {W : Set (ρ ⊕ Fin 6 → ℝ)}
    {d : ℕ} (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) (i : Fin C.count)
    (c : RegularClockComponent) (M : ℝ) (A : I → Set ((ρ ⊕ Unit) → ℝ))
    (coeff : K → Fin d → (ρ → ℝ) → ℝ) : Prop :=
    ∃ n : ℕ, ∃ u : Fin (n+2) → (ρ → ℝ) → ℝ,
      (∀ t, Measurable (u t)) ∧ (∀ x, Monotone (fun t => u t x)) ∧
      (∀ x s, (∃ l, u l x = s) ↔ s = -M ∨ s = M ∨ (s ∈ Ioo (-M) M ∧
        (s ∈ frontier (scalarProjectionFiber (C.domain i) x) ∨
         (∃ l, s ∈ frontier (scalarProjectionFiber (A l) x)) ∨
         ∃ l, ∃ z ∈ (∑ h : Fin d, Polynomial.monomial h.val (coeff l h x : ℂ)).roots, z.re = s))) ∧
      ∀ t : Fin (n+1), ∀ mask : I → Bool,
        let a := u t.castSucc
        let b := u t.succ
        let E := branchSet (C.domain i) A mask a b
        MeasurableSet E ∧
        (∀ x, x ∈ E ↔ a x < b x ∧ ∀ s ∈ Ioo (a x) (b x),
          pack x s ∈ C.domain i ∧ (∀ l, pack x s ∈ A l ↔ mask l = true)) ∧
        ∀ side, Stops c side M (E.indicator a) (E.indicator b) (sheetValue C i)

/-- A run on one chosen sheet. A finite list represents both the sheet boundary,
every selected sign/domain frontier, and all specialized real parts of roots. -/
theorem indexed_sheet_stops {ρ I K : Type} [Fintype ρ] [Fintype I] [Fintype K] {k d : ℕ}
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hQE : PublishedRealSemialgebraicity) (S : (ρ → ℝ) → AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (q : Fin 5 → ℝ) (j : Fin 6)
    (W : Set ((ρ ⊕ Fin 6) → ℝ)) (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (i : Fin C.count) (hlevel : ∀ x z, Sum.elim x z ∈ W → orbitOutputMap (S x) rows z = q)
    (c : RegularClockComponent) (hpivot : ∀ x z, Sum.elim x z ∈ W →
      ((augmentedOrbitMatrix k (augmentedPullback (S x) z)).submatrix rows c.index.succAbove).det ≠ 0)
    (htan : ∀ x z, Sum.elim x z ∈ W →
      IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) z) j)
    (M : ℝ) (hM : 0 ≤ M) (hwindow : ∀ x z, Sum.elim x z ∈ W → ∀ l, |z l| ≤ M)
    (A : I → Set ((ρ ⊕ Unit) → ℝ)) (hA : ∀ l, HasPolynomialSignDescription (A l))
    (coeff : K → Fin d → (ρ → ℝ) → ℝ) (hcoeff : ∀ l t, Measurable (coeff l t)) :
    SheetPreparation C i c M A coeff := by
  classical
  unfold SheetPreparation
  let B : Option I → Set ((ρ ⊕ Unit) → ℝ) := fun z => z.elim (C.domain i) A
  have hB (l : Option I) : HasPolynomialSignDescription (B l) := by
    cases l with
    | none => exact C.domain_sign i
    | some l => exact hA l
  obtain ⟨n,u,hu,hm,hmem⟩ := indexed_frontiers_and_root_values hCAD hCell hQE M B hB coeff hcoeff
  refine ⟨n,u,hu,hm,?_,?_⟩
  · intro x s
    rw [hmem]
    simp only [B, Option.exists, Option.elim_none, Option.elim_some]
    tauto
  · intro t mask
    let a := u t.castSucc
    let b := u t.succ
    let E := branchSet (C.domain i) A mask a b
    have hAm (l : I) : MeasurableSet (A l) := by
      convert hasPolynomialSignDescription_borel (hA l)
      exact BorelSpace.measurable_eq
    have hE : MeasurableSet E := branchSet_borel (C.domain_measurable i) hAm mask (hu _) (hu _)
    have in_bounds (x : ρ → ℝ) (l : Fin (n+2)) : -M ≤ u l x ∧ u l x ≤ M := by
      rcases (hmem x _).mp ⟨l,rfl⟩ with h | h | ⟨h,_⟩
      · rw [h]; exact ⟨le_rfl, by linarith⟩
      · rw [h]; exact ⟨by linarith, le_rfl⟩
      · exact ⟨h.1.le,h.2.le⟩
    have hconst (x : ρ → ℝ) (l : Option I) :
        Ioo (a x) (b x) ⊆ scalarProjectionFiber (B l) x ∨
        Ioo (a x) (b x) ⊆ (scalarProjectionFiber (B l) x)ᶜ := by
      apply RegularCutFamily.predicate_constant_on_gap B x (a x) (b x) _ l
      intro s hs hcut
      have hbd : s ∈ Ioo (-M) M := ⟨(in_bounds x _).1.trans_lt hs.1, hs.2.trans_le (in_bounds x _).2⟩
      obtain ⟨v,hv⟩ := (hmem x s).mpr (Or.inr (Or.inr ⟨hbd,
        Or.inl ((RegularCutFamily.mem_arcBoundaryCuts B x _).mp hcut)⟩))
      by_cases hv' : v ≤ t.castSucc
      · exact not_lt_of_ge ((hm x hv') : u v x ≤ a x) (by simpa only [hv] using (show a x < s from hs.1))
      · have ht : t.succ ≤ v := by
          change t.val+1 ≤ v.val
          exact not_le.mp hv'
        exact not_lt_of_ge ((hm x ht) : b x ≤ u v x) (by simpa only [hv] using (show s < b x from hs.2))
    have iff_active (x : ρ → ℝ) : x ∈ E ↔ a x < b x ∧ ∀ s ∈ Ioo (a x) (b x),
        pack x s ∈ C.domain i ∧ (∀ l, pack x s ∈ A l ↔ mask l = true) := by
      constructor
      · rintro ⟨hlt,hmid,hmask⟩
        have hmidIn : (a x + b x)/2 ∈ Ioo (a x) (b x) := ⟨by linarith,by linarith⟩
        have eqv (l : Option I) (s : ℝ) (hs : s ∈ Ioo (a x) (b x)) :
            pack x s ∈ B l ↔ pack x ((a x+b x)/2) ∈ B l := by
          rcases hconst x l with h | h
          · exact iff_of_true (h hs) (h hmidIn)
          · exact iff_of_false (h hs) (h hmidIn)
        exact ⟨hlt,fun s hs => ⟨(eqv none s hs).mpr hmid,
          fun l => (eqv (some l) s hs).trans (hmask l)⟩⟩
      · rintro ⟨h,hall⟩
        exact ⟨h,hall _ ⟨by linarith,by linarith⟩⟩
    refine ⟨hE,iff_active,?_⟩
    intro side
    apply first_sheet_stop S rows c.index.succAbove q j W C i hlevel hpivot htan c side M hM hwindow
      _ _ ((hu _).indicator hE) ((hu _).indicator hE)
    · intro x
      by_cases hx : x ∈ E
      · simpa only [indicator_of_mem hx] using (iff_active x).mp hx |>.1.le
      · simp only [indicator_of_not_mem hx, le_refl]
    · intro x s hs
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx,indicator_of_mem hx] at hs
        exact ((iff_active x).mp hx).2 s hs |>.1
      · simp [indicator_of_not_mem hx] at hs

open FirstOrder RegularJointOrbit
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

set_option maxRecDepth 8000 in
/-- Application on the actual corrected augmented orbit level. The retained physical
window is jointly definable. Choice of chart, cover, gap endpoints, active coefficient
domains, derivatives, and first-stop functions are all internal to the construction. -/
theorem actual_regular_indexed_stops
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hQE : PublishedRealSemialgebraicity) {k : ℕ}
    (rows : Fin 5 → AugmentedCoordinateIndex k) (c : RegularClockComponent)
    (q : Fin 5 → ℝ) (M : ℝ) (hM : 0 ≤ M) (B : Set (Variables k → ℝ))
    (hB : (univ : Set ℝ).Definable Language.ring B)
    (hwindow : ∀ x g, Sum.elim x g ∈ B → ∀ l, |g l| ≤ M) :
    ∃ W : Fin 6 → Set (Variables k → ℝ),
      (∀ z ∈ actualRegularPatch rows c.index.succAbove q B, ∃! j, z ∈ W j) ∧
      ∀ j, W j ⊆ actualRegularPatch rows c.index.succAbove q B ∧
        ∃ C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation (W j) j),
          ∀ i : Fin C.count, ∀ {I K : Type} [Fintype I] [Fintype K] {d : ℕ}
            (A : I → Set ((AugmentedCoordinateIndex k ⊕ Unit) → ℝ)),
            (∀ l, HasPolynomialSignDescription (A l)) →
            ∀ coeff : K → Fin d → (AugmentedCoordinateIndex k → ℝ) → ℝ,
              (∀ l t, Measurable (coeff l t)) → SheetPreparation C i c M A coeff := by
  obtain ⟨W,hparts,hW⟩ := actual_regular_sheet_partition hCAD hQE hCell
    rows c.index.succAbove q B hB
  refine ⟨W,hparts,?_⟩
  intro j
  obtain ⟨hsub,_,htan,⟨C⟩⟩ := hW j
  refine ⟨hsub,C,?_⟩
  intro i I K _ _ d A hA coeff hcoeff
  exact indexed_sheet_stops hCAD hCell hQE (augmentedStateCoordinates k).symm rows q j (W j) C i
    (fun x z h => (hsub h).2.1) c (fun x z h => (hsub h).2.2) htan M hM
    (fun x z h => hwindow x z (hsub h).1) A hA coeff hcoeff

#print axioms actual_regular_indexed_stops
#print axioms first_sheet_stop
#print axioms indexed_sheet_stops
end PaperI.RegularSheetStop
