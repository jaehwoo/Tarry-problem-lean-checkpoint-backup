import PaperILean.CharacteristicFixedFormat

noncomputable section

namespace PaperI.Characteristic

open Set MeasureTheory BoundedCharacteristic
open scoped ENNReal

/-- Paper I I3183–3195, with the two format-only constants chosen before
the requested derivative order and exceptional fraction. -/
theorem characteristic_preparation_uniform_conclusion
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    {ι : Type} [Fintype ι] (sD dD sL dL sG dG : ℕ) :
    ∃ K : ℝ, ∃ B : ℕ, 0 ≤ K ∧ ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ A : ℝ, 1 ≤ A ∧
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
  have h := characteristic_preparation_fixed_format hCAD hCell hHardt hQE hNash hDD
    (ι := ι) sD dD sL dL sG dG
  obtain ⟨_,K,B,_,hK,hKB⟩ := h 0 1 zero_lt_one
  refine ⟨K,B,hK,?_⟩
  intro N ε hε
  obtain ⟨A,_,_,hA,_,hPrep⟩ := h N ε hε
  refine ⟨A,hA,?_⟩
  intro D L G hD hL hG d f v y J I a b M
  dsimp only
  intro hJ hIJ hab hIo hI hField hGraph hRead hReg hPath hDeriv hM hAmp
  obtain ⟨hVol,hGood,_,_⟩ := hPrep D L G hD hL hG d f v y J I a b M
    hJ hIJ hab hIo hI hField hGraph hRead hReg hPath hDeriv hM hAmp
  obtain ⟨_,_,hVar,hBand⟩ := hKB D L G hD hL hG d f v y J I a b M
    hJ hIJ hab hIo hI hField hGraph hRead hReg hPath hDeriv hM hAmp
  exact ⟨hVol,hGood,hVar,hBand⟩

end PaperI.Characteristic
