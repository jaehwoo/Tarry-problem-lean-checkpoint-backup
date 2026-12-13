import PaperILean.CharacteristicPreparation
import PaperILean.CharacteristicBandIntervals
import PaperILean.UniformComponentSections

noncomputable section

namespace PaperI.Characteristic

open Set FirstOrder MeasureTheory BoundedCharacteristic GoodStrips
open scoped Topology ENNReal
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The joint coefficient blocks precede the actual height-time coordinates.
The distinguished last scalar index is the independent band readout. -/
private abbrev Coefficients (ι : Type) (sD dD sL dL sG dG : ℕ) :=
  (ScalarParameters (Fin 2) sD dD ⊕ ScalarParameters (Fin 3) sL dL) ⊕
    (Option ι × ScalarParameters (Fin 3) sG dG)

private abbrev Tables (ι : Type) (sD sL sG : ℕ) :=
  (SignTable sD × SignTable sL) × (Option ι → SignTable sG)

private def branchFamily {ι : Type} (sD dD sL dL sG dG : ℕ)
    (b : Tables ι sD sL sG) : Set (Coefficients ι sD dD sL dL sG dG ⊕ Fin 2 → ℝ) :=
  parameterPlaneLift (Sum.inl ∘ Sum.inl) (universalPolynomialBooleanSet (Fin 2) sD dD b.1.1)

private def slopeFamily {ι : Type} (sD dD sL dL sG dG : ℕ)
    (b : Tables ι sD sL sG) : Set (Coefficients ι sD dD sL dL sG dG ⊕ Fin 3 → ℝ) :=
  parameterGraphLift (Sum.inl ∘ Sum.inr) (universalPolynomialBooleanSet (Fin 3) sL dL b.1.2)

private def scalarFamily {ι : Type} (sD dD sL dL sG dG : ℕ)
    (b : Tables ι sD sL sG) (i : Option ι) :
    Set (Coefficients ι sD dD sL dL sG dG ⊕ Fin 3 → ℝ) :=
  parameterGraphLift (Sum.inr ∘ Prod.mk i) (universalPolynomialBooleanSet (Fin 3) sG dG (b.2 i))

private theorem bounded_sign_format_universal {κ : Type} [Fintype κ]
    (s d : ℕ) (A : Set (κ → ℝ)) (hA : HasBoundedSignFormat s d A) :
    ∃ (q : SignTable s) (p : ScalarParameters κ s d → ℝ),
      ∀ v, Sum.elim p v ∈ universalPolynomialBooleanSet κ s d q ↔ v ∈ A := by
  obtain ⟨F,hFc,hFd,hFs⟩ := hA
  exact signFormat_universal s d A F hFc hFd hFs

private theorem interval_volume_of_bounds {I : Set ℝ} {a b : ℝ}
    (hIo : Ioo a b ⊆ I) (hI : I ⊆ Icc a b) :
    volume I = ENNReal.ofReal (b-a) := by
  apply le_antisymm
  · simpa only [Real.volume_Icc] using measure_mono (μ := (volume : Measure ℝ)) hI
  · simpa only [Real.volume_Ioo] using measure_mono (μ := (volume : Measure ℝ)) hIo

/-- Paper I I3183–3195, all three clauses. The regular algebraic branch is
encoded by its exact semialgebraic graph on the stated domain and its local
smoothness there. The field graph uses (time, height, output), while the scalar
graphs use (height, time, output). Constants precede all coefficients, input
sets, actual trajectory, intervals, amplitudes and band levels. -/
theorem characteristic_preparation_fixed_format
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    {ι : Type} [Fintype ι] (sD dD sL dL sG dG N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A K : ℝ, ∃ B : ℕ, 1 ≤ A ∧ 0 ≤ K ∧
      ∀ (D : Set (Fin 2 → ℝ)) (L : Set (Fin 3 → ℝ))
        (G : Option ι → Set (Fin 3 → ℝ)),
        HasBoundedSignFormat sD dD D → HasBoundedSignFormat sL dL L →
        (∀ i, HasBoundedSignFormat sG dG (G i)) →
        ∀ (d : Plane → ℝ) (f : ι → Plane → ℝ) (v : Plane → ℝ)
          (y : ℝ → ℝ) (J I : Set ℝ) (a b : ℝ) (M : ι → ℝ),
          let Ω : Set Plane := {x | ![x.1,x.2] ∈ D}
          OrdConnected J → I ⊆ J → a ≤ b → Ioo a b ⊆ I → I ⊆ Icc a b →
          (∀ x ∈ Ω, ∀ z, ![x.2,x.1,z] ∈ L ↔ z = d x) →
          (∀ i, ∀ x ∈ Ω, ∀ z, ![x.1,x.2,z] ∈ G (some i) ↔ z = f i x) →
          (∀ x ∈ Ω, ∀ z, ![x.1,x.2,z] ∈ G none ↔ z = v x) →
          (∀ x ∈ Ω, ∀ k : ℕ, ContDiffAt ℝ k d x) →
          (∀ t ∈ J, (y t,t) ∈ Ω) →
          (∀ t ∈ interior J, HasDerivAt y (d (y t,t)) t) →
          (∀ i, 0 ≤ M i) → (∀ i, ∀ t ∈ I, |f i (y t,t)| ≤ M i) →
          volume I = ENNReal.ofReal (b-a) ∧
          (∃ U : Set ℝ, U ⊆ I ∧ volume (I \ U) ≤ ENNReal.ofReal (ε*(b-a)) ∧
            (∀ i, ContDiffOn ℝ N (fun t => f i (y t,t)) U) ∧
            ∀ t ∈ U, ∀ i n, 0 < n → n ≤ N →
              |iteratedDeriv n (fun u => f i (y u,u)) t| ≤ A * M i / (b-a)^n) ∧
          (∀ i, eVariationOn (fun t => f i (y t,t)) I ≤ ENNReal.ofReal (K*M i)) ∧
          ∀ ν : ℝ,
            Finite (ConnectedComponents {t ∈ J | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}) ∧
            Nat.card (ConnectedComponents {t ∈ J | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}) ≤ B := by
  classical
  let α := Coefficients ι sD dD sL dL sG dG
  let Θ := Tables ι sD sL sG
  let D' := branchFamily (ι := ι) sD dD sL dL sG dG
  let L' := slopeFamily (ι := ι) sD dD sL dL sG dG
  let G' := scalarFamily (ι := ι) sD dD sL dL sG dG
  have hD' (b : Θ) : RealDefinable (D' b) :=
    parameterPlaneLift_definable _ (hasPolynomialSignDescription_definable
      (universalPolynomialBooleanSet_hasPolynomialSignDescription (Fin 2) sD dD b.1.1))
  have hL' (b : Θ) : RealDefinable (L' b) :=
    parameterGraphLift_definable _ (hasPolynomialSignDescription_definable
      (universalPolynomialBooleanSet_hasPolynomialSignDescription (Fin 3) sL dL b.1.2))
  have hG' (b : Θ) (i : Option ι) : RealDefinable (G' b i) :=
    parameterGraphLift_definable _ (hasPolynomialSignDescription_definable
      (universalPolynomialBooleanSet_hasPolynomialSignDescription (Fin 3) sG dG (b.2 i)))
  choose A K hA hK hPrep using (fun b => published_characteristic_preparation
    hCAD hCell hHardt hQE hNash hDD (D' b) (L' b) (fun i : ι => G' b (some i))
    (hD' b) (hL' b) (fun i => hG' b (some i)) N ε hε)
  choose B hBand using (fun b => published_characteristic_band_components_on_interval
    hCAD hCell hHardt hQE hNash (D' b) (L' b) (G' b none) (hD' b) (hL' b) (hG' b none))
  let A₁ := 1 + ∑ b : Θ, A b
  let K₁ := ∑ b : Θ, K b
  let B₁ := Finset.univ.sup B
  have hA₁ : 1 ≤ A₁ :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun b _ => zero_le_one.trans (hA b)))
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg (fun b _ => hK b)
  refine ⟨A₁,K₁,B₁,hA₁,hK₁,?_⟩
  intro D L G hD hL hG d f v y J I a b M
  dsimp only
  intro hJ hIJ hab hIo hI hField hGraph hRead hReg hPath hDeriv hM hAmp
  obtain ⟨qD,pD,hRepD⟩ := bounded_sign_format_universal sD dD D hD
  obtain ⟨qL,pL,hRepL⟩ := bounded_sign_format_universal sL dL L hL
  choose qG pG hRepG using (fun i => bounded_sign_format_universal sG dG (G i) (hG i))
  let q : Θ := ((qD,qL),qG)
  let p : α → ℝ := Sum.elim (Sum.elim pD pL) (fun w => pG w.1 w.2)
  let Ω : Set Plane := {x | ![x.1,x.2] ∈ D}
  have hDfiber : planeFamilyFiber (D' q) p = Ω := by
    change planeFamilyFiber (parameterPlaneLift (Sum.inl ∘ Sum.inl) _) p = Ω
    rw [planeFamilyFiber_parameterLift]
    exact Set.ext (fun x => hRepD ![x.1,x.2])
  have hDom {x : Plane} (hx : x ∈ planeFamilyFiber (D' q) p) : x ∈ Ω :=
    by rwa [hDfiber] at hx
  have hActualField (x : Plane) (hx : x ∈ planeFamilyFiber (D' q) p) (z : ℝ) :
      Sum.elim p ![x.2,x.1,z] ∈ L' q ↔ z = d x := by
    change Sum.elim p ![x.2,x.1,z] ∈ parameterGraphLift (Sum.inl ∘ Sum.inr) _ ↔ _
    rw [parameterGraphLift_mem_time_height]
    exact (hRepL ![x.2,x.1,z]).trans (hField x (hDom hx) z)
  have hActualScalar (i : Option ι) (x : Plane) (z : ℝ) :
      Sum.elim p ![x.1,x.2,z] ∈ G' q i ↔ ![x.1,x.2,z] ∈ G i := by
    change Sum.elim p ![x.1,x.2,z] ∈ parameterGraphLift (Sum.inr ∘ Prod.mk i) _ ↔ _
    rw [parameterGraphLift_value _ _ _ x]
    exact hRepG i _
  have hF (i : ι) : RealizesOn (G' q (some i)) p (f i) (planeFamilyFiber (D' q) p) :=
    fun x hx z => (hActualScalar (some i) x z).trans (hGraph i x (hDom hx) z)
  have hV : RealizesOn (G' q none) p v (planeFamilyFiber (D' q) p) :=
    fun x hx z => (hActualScalar none x z).trans (hRead x (hDom hx) z)
  have hReg' (x : Plane) (hx : x ∈ planeFamilyFiber (D' q) p) (k : ℕ) :
      ContDiffAt ℝ k d x := hReg x (hDom hx) k
  have hODE' (t : ℝ) (ht : t ∈ interior J) :
      (y t,t) ∈ planeFamilyFiber (D' q) p ∧ HasDerivAt y (d (y t,t)) t := by
    refine ⟨?_,hDeriv t ht⟩
    rw [hDfiber]
    exact hPath _ (interior_subset ht)
  have hInt : Ioo a b ⊆ interior J := interior_maximal (hIo.trans hIJ) isOpen_Ioo
  obtain ⟨⟨U,hUI,hExc,hSmooth,hGood⟩,hVar⟩ := hPrep q p d f y I a b M hab hIo hI hF
    hActualField hReg' (fun t ht => hODE' t (hInt ht)) hM hAmp
  refine ⟨interval_volume_of_bounds hIo hI,⟨U,hUI,hExc,hSmooth,?_⟩,?_,?_⟩
  · intro t ht i n hn0 hn
    have hle : A q ≤ A₁ :=
      (Finset.single_le_sum (fun b _ => zero_le_one.trans (hA b)) (Finset.mem_univ q)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact (hGood t ht i n hn0 hn).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (hM i)) (pow_nonneg (sub_nonneg.mpr hab) _))
  · intro i
    have hle : K q ≤ K₁ := Finset.single_le_sum (fun b _ => hK b) (Finset.mem_univ q)
    exact (hVar i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (hM i)))
  · intro ν
    obtain ⟨hf,hcount⟩ := hBand q p d v y J ν hJ hV hActualField
      (fun x hx => by simpa using hReg' x hx 1) hODE'
    exact ⟨hf,hcount.trans (Finset.le_sup (f := B) (Finset.mem_univ q))⟩

end PaperI.Characteristic
