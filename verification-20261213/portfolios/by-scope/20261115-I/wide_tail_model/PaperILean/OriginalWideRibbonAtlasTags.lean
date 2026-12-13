import PaperILean.OriginalWideRibbonSlope
import PaperILean.OriginalWideFiniteSlopes
import PaperILean.OriginalWideSeedTransfer

/-! One uniform ordinary slope grid in every degree reached from the
original parent. The seed and slope tags are independent of the phase. -/

noncomputable section
namespace PaperI.WideRibbon
open FiniteSlopes ParentLift StrongAtlas
open scoped Polynomial

private theorem finite_order_eq {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    totalOrder D = tD D := by
  interval_cases D <;> decide

theorem original_wide_atlas_slope_grid (D : ℕ) (hD : 7≤D) :
    ∃ N : ℕ, ∀ P C A a : ℝ, 2≤P → 0≤C → 0≤A → 0<a → a≤1 → P^(-A)≤a →
      ∃ T : Finset ℝ, (∀ t∈T, t∈Set.Icc 0 a) ∧ T.card≤tD D+2 ∧
        ∀ w H r B e : ℝ, H≤w → 1≤H → |r|+|B|≤P^C → P^(-C)≤|B| → |e|≤P^C*w →
          ∃ t∈T, |t*w/H| * H/w≤a ∧
            P^(-((N:ℝ)+(A+C)*determinantLoss D+C*tD D)) * H^(-(determinantLoss D:ℤ)) ≤
              |quadraticDet D (by omega) false (r/2) (B+r*(e+t*w/H))
                (B*(e+t*w/H)+(r/2)*(e+t*w/H)^2)| := by
  by_cases h : D≤9
  · simpa only [determinantLoss,if_pos h, ← finite_order_eq hD h] using
      finite_wide_slope_selection D hD h
  · let hD' : 6≤D := by omega
    obtain ⟨g,h0,hg,hPoly,_⟩ := StrongAtlas.ordinary_quadraticAtlasDet_factor D hD'
      (StrongAtlas.constantCompatibleGauge D hD' false)
    have hLiteral (A B C : ℝ) : quadraticDet D hD' false A B C = homogeneousDeterminant g (tD D) A B C :=
      hPoly A B C
    simpa only [determinantLoss,if_neg h,hLiteral] using general_degree_slope_selection g hg h0

end PaperI.WideRibbon
