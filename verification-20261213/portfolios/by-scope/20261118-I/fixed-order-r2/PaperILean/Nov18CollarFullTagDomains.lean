import PaperILean.Nov18CollarFullSections
import PaperILean.Nov18CollarTagDomains

noncomputable section
namespace PaperI.CollarH3

open Set MeasureTheory OrderMSlice OrderMIncidence CollarNet CollarScalar CollarVolume WideRibbon
open StrongAtlasActualConstantColumn
open scoped ENNReal

open private PaperI.CollarH3.common_width from PaperILean.Nov18CollarTagDomains in
theorem base_full_native_tags {k : ℕ} (hk : 6≤k) (pp sp es me b w : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ v : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L →
      Nonempty (NativeTags k 2 k (by decide) (by omega) hk pp sp es me b w v P L) := by
  obtain ⟨K,_,hM⟩ := base_full_domain_at_endpoint hk pp sp b
  obtain ⟨width,hw⟩ := PaperI.CollarH3.common_width k pp es w K
  let q := b+chi k+pp*((k-2)^2+2)
  obtain ⟨v,hv⟩ := base_full_section hk pp q width hCell hHardt hQE
  refine ⟨v,?_⟩
  intro P L hP hL
  let a (z : RoundedTag k es me P L) := rounded (P^me)⁻¹ L z.val
  let T (z : RoundedTag k es me P L) := seedFromCoeffs k (a z)
  let A (z : RoundedTag k es me P L) := baseFullDomain hk (T z) L (P^width) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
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

open private PaperI.CollarH3.common_width from PaperILean.Nov18CollarTagDomains in
theorem lifted_full_native_tags {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (hmk : r+2+2≤k) (pp sp es me b w : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ v : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L →
      Nonempty (NativeTags k (r+2) (k-r) (by omega) (by omega) hD pp sp es me b w v P L) := by
  obtain ⟨K,_,q,hM⟩ := lift_full_domain_at_endpoint hr hrk hD hord pp sp b
  obtain ⟨width,hw⟩ := PaperI.CollarH3.common_width (k-r) pp es w K
  obtain ⟨v,hv⟩ := lifted_full_section hr hrk hD hord hmk pp q width hCell hHardt hQE
  refine ⟨v,?_⟩
  intro P L hP hL
  let a (z : RoundedTag k es me P L) := rounded (P^me)⁻¹ L z.val
  let T (z : RoundedTag k es me P L) := seedFromCoeffs k (a z)
  let A (z : RoundedTag k es me P L) := liftFullDomain hr hrk hD (T z) L (P^width) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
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
