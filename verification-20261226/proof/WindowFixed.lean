import WindowBins

/-! I3001–3014. Fixed-label coefficient incidence from the null families.
The actual volume may differ from the RQ volume by the full permitted
factor. All constants precede the family and the arbitrary subpredicate. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open scoped Classical
namespace PaperI.Incidence
open SharpPath GlobalChart OriginalNets RegularMargin RegularSectionDifferential
open MainAssemblyDecember OriginalMomentAssembly IncSurf SurfaceAssembly GaussVolume

theorem fixed_uniform
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity)
    (hPuiseux : PublishedSemialgebraicPuiseuxTail)
    (k B : ℕ) (hk : 14 ≤ k) (hB : 2 ≤ B) (hn : NullFamilies k hQE) :
    ∃ N t : ℕ, ∀ a : ℕ, Entry k B N a → FixedCharts k a t := by
  obtain ⟨e,b,D,C,M,hC,charts⟩ := entry_charts hQE hPuiseux k B hB
  obtain ⟨L,W,T,hL,go⟩ := launch k B e b D C hB
  obtain ⟨ν,f,NF,make⟩ := hn B e b D C hB hC
  letI : Fintype ν := f
  obtain ⟨defect,run⟩ := thin_joint_uniform (by omega : 10 ≤ k) NF
    (id : GaussNormalOrder k → GaussNormalOrder k) (fun _ => L)
    hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono
  let A := max L defect + 1
  obtain ⟨N,hN,yn⟩ := make defect (max M (T+A))
  obtain ⟨hM,hT⟩ := max_le_iff.mp hN
  obtain ⟨z,h,w,hj⟩ := run (fun m => binFormat m L A W) (fun _ => rfl) (fun _ => rfl)
  refine ⟨N,thinPower (Fintype.card ν + Fintype.card (GaussNormalOrder k)) z h w,?_⟩
  intro a he
  refine fixed_bins hj ?_ he
  exact split_inputs hPlain (fun hp hs hx => charts hp hM hs hx) go hL
    (by unfold A; omega) (by unfold A; omega) hT yn

def FixedIncidence (k : ℕ) (p : ℝ) : Prop :=
  ∃ (C : ℝ) (A B : ℕ), 0 < C ∧
    ∀ (P : ℝ) (d : Fin 3 → ℝ) (Λ : ℝ), 2 ≤ P → (∀ i, 0 < d i) → (∀ i, d i ≤ 1) → 0 ≤ Λ →
    ∀ {κ : Type} [Fintype κ] (q : κ → Alphabet (d 0) 2) (g : κ → Gp),
      (∀ j, GenuineShape (diagonal (d 0) 2 (q j)) d (g j)) →
      BinPacking q g Finset.univ Λ 24 →
    ∀ vol : κ → ℝ, (∀ j, 0 < vol j) →
      (∀ j, vol j ≤ 8 * |(Matrix.diagonal (diagonal (d 0) 2 (q j))).det|) →
    ∀ sub : CoefficientSpace k → κ → Prop,
      (∀ F j, sub F j → AugmentedTranslationStopped P (stateAt q g F j)) →
      Estimate vol sub univ p (C*P^A*Λ^(p-1)*(1+Real.log P+Real.log (d 0)⁻¹)^B)

theorem fixed_from_null
    (cg : SharpDescent.PublishedComplexClebschGordan)
    (hermite : BalancedHermite.PublishedHermiteUniqueness)
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity)
    (hChoice : PublishedSemialgebraicDefinableChoice)
    (hPuiseux : PublishedSemialgebraicPuiseuxTail)
    (k : ℕ) (hk : 14 ≤ k) {p : ℝ}
    (hp : (chi k : ℝ)+3 < p) (hp' : p < (chi k : ℝ)+3+1/16)
    (hn : NullFamilies k hQE) :
    FixedIncidence k p := by
  obtain ⟨B,hB,rank⟩ := entry hQE hChoice hPuiseux k
  obtain ⟨N,t,h⟩ := fixed_uniform hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE
    hQuant hNash hPiece hMono hPuiseux k B hk hB hn
  obtain ⟨a,ha,he⟩ := rank N
  obtain ⟨C,u,v,hC,bound⟩ := coefficient_incidence cg hermite hCAD hCover hQE
    k a t 24 2 hk ha hp hp'
  refine ⟨C,u,v,hC,?_⟩
  intro P d Λ hP hd hd1 hΛ α _ q g hshape hpack vol hv hr sub hs
  exact bound P (d 0) Λ hP (hd 0) (hd1 0) hΛ q g vol hv hr hpack
    _ univ MeasurableSet.univ (fun _ _ _ h => IncReg.stop_pow (by linarith) ha h)
    (h a he P d Λ hP hd hd1 hΛ q g hshape hpack) sub (fun F _ j => hs F j)

#print axioms fixed_from_null
end PaperI.Incidence
