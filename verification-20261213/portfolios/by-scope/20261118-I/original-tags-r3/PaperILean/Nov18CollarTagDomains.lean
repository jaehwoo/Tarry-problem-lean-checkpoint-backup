import PaperILean.Nov18CollarSections
import PaperILean.Nov18CollarTags
import PaperILean.OriginalWideRibbonActualAssembly

noncomputable section
namespace PaperI.CollarH3

open Set MeasureTheory OrderMSlice OrderMIncidence CollarNet CollarScalar CollarVolume WideRibbon
open StrongAtlasActualConstantColumn
open scoped ENNReal

def RoundedTag (k se me : ℕ) (P L : ℝ) := ↥(validTags k (P^(se+1)) (P^me)⁻¹ L)

instance (k se me : ℕ) (P L : ℝ) : Fintype (RoundedTag k se me P L) := inferInstanceAs (Fintype ↥(validTags k (P^(se+1)) (P^me)⁻¹ L))

/-- A single family of actual chart domains, with the physical input left in
the original normalized coefficients up to the four literal zero rows. -/
structure NativeTags (k m D : ℕ) (hm : 2≤m) (he : m+1≤k) (hD : 6≤D)
    (pp sp es me b w v : ℕ) (P L : ℝ) where
  domain : RoundedTag k es me P L → Set (FreeCoordinates (rowIndex .null hm he))
  measurable : ∀ z, MeasurableSet (domain z)
  section_bound : ∀ z, volume (domain z) ≤ ENNReal.ofReal (P^v*L^(-scalarIndexSum k m+(k:ℝ)))
  regular : ∀ z u, u∈domain z →
    RegularGraph .null m (zeroNormal _ u) ∧ coefficientEuclideanNorm (zeroNormal _ u)≤P^pp
  matching : ∀ (z : RoundedTag k es me P L),
    let a := rounded (P^me)⁻¹ L z.val
    let T := seedFromCoeffs k a
    (∀ i, |a i|≤P^(es+2)) → ∀ (F : CoefficientSpace k) (c : Tangent → ℝ),
    (∀ j, F (rowIndex .null hm he j)=0) → PhysicalEndpoint m F c P pp sp →
    (P^b)⁻¹≤|seedQuadratic D hD T c| → ScalarTaylorBounds F c T L (P^w) →
    (splitCoefficients _ F).1∈domain z

private theorem common_width (D pp es w : ℕ) (K : ℝ) :
    ∃ width : ℕ, ∀ {P : ℝ}, 2≤P →
      let H := P^(max pp (es+2))
      1≤H ∧ P^pp≤H ∧ P^(es+2)≤H ∧ K*H^(6*D)≤P^width ∧ P^w≤P^width := by
  obtain ⟨h,hh⟩ := uniform_constant_le_power K
  let v := h+max pp (es+2)*(6*D)
  refine ⟨max v w,?_⟩
  intro P hP
  have h₁ : 1≤P := by linarith
  refine ⟨one_le_pow₀ h₁,pow_le_pow_right₀ h₁ (le_max_left ..),
    pow_le_pow_right₀ h₁ (le_max_right ..),?_,pow_le_pow_right₀ h₁ (le_max_right ..)⟩
  calc
    _ ≤ P^h*(P^(max pp (es+2)))^(6*D) := mul_le_mul_of_nonneg_right (hh P hP) (by positivity)
    _ = P^v := by simp only [v,pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ h₁ (le_max_left ..)

theorem base_native_tags {k : ℕ} (hk : 6≤k) (pp sp es me b w : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ v : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L →
      Nonempty (NativeTags k 2 k (by decide) (by omega) hk pp sp es me b w v P L) := by
  obtain ⟨K,_,hM⟩ := base_domain_at_endpoint hk pp sp b
  obtain ⟨width,hw⟩ := common_width k pp es w K
  let q := b+chi k+pp*((k-2)^2+2)
  obtain ⟨v,hv⟩ := base_section hk pp q width hCell hHardt hQE
  refine ⟨v,?_⟩
  intro P L hP hL
  let a (z : RoundedTag k es me P L) := rounded (P^me)⁻¹ L z.val
  let T (z : RoundedTag k es me P L) := seedFromCoeffs k (a z)
  let A (z : RoundedTag k es me P L) := baseDomain hk (T z) L (P^width) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
  have hS (z : RoundedTag k es me P L) := hv hP hL (a z)
    (validTags_mem.mp z.prop).2.1 (validTags_mem.mp z.prop).2.2
  refine ⟨⟨A,fun z => (hS z).1,fun z => (hS z).2.1,fun z => (hS z).2.2,?_⟩⟩
  intro z
  dsimp only
  intro ha F c hrows hPhys hQuad hScalar
  obtain ⟨hH,hPP,hEs,hCap,hBB⟩ := hw hP
  let u := (splitCoefficients (baseRows hk) F).1
  have hF : zeroNormal (baseRows hk) u = F := zeroNormal_split_of_rows _ F hrows
  apply hM hP hL hH hPP hCap hBB (a z) (fun i => (ha i).trans hEs) (validTags_mem.mp z.prop).2.1 u c
  · rwa [hF]
  · rwa [hF]
  · exact hQuad

theorem lifted_native_tags {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (hmk : r+2+2≤k) (pp sp es me b w : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ v : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L →
      Nonempty (NativeTags k (r+2) (k-r) (by omega) (by omega) hD pp sp es me b w v P L) := by
  obtain ⟨K,_,q,hM⟩ := lift_domain_at_endpoint hr hrk hD hord pp sp b
  obtain ⟨width,hw⟩ := common_width (k-r) pp es w K
  obtain ⟨v,hv⟩ := lifted_section hr hrk hD hord hmk pp q width hCell hHardt hQE
  refine ⟨v,?_⟩
  intro P L hP hL
  let a (z : RoundedTag k es me P L) := rounded (P^me)⁻¹ L z.val
  let T (z : RoundedTag k es me P L) := seedFromCoeffs k (a z)
  let A (z : RoundedTag k es me P L) := liftDomain hr hrk hD (T z) L (P^width) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
  have hS (z : RoundedTag k es me P L) := hv hP hL (a z)
    (validTags_mem.mp z.prop).2.1 (validTags_mem.mp z.prop).2.2
  refine ⟨⟨A,fun z => (hS z).1,fun z => (hS z).2.1,fun z => (hS z).2.2,?_⟩⟩
  intro z
  dsimp only
  intro ha F c hrows hPhys hQuad hScalar
  obtain ⟨hH,hPP,hEs,hCap,hBB⟩ := hw hP
  let u := (splitCoefficients (liftRows hD) F).1
  have hF : zeroNormal (liftRows hD) u = F := zeroNormal_split_of_rows _ F hrows
  apply hM hP hL hH hPP hCap hBB (a z) (fun i => (ha i).trans hEs) (validTags_mem.mp z.prop).2.1 u c
  · rwa [hF]
  · rwa [hF]
  · exact hQuad

end PaperI.CollarH3
