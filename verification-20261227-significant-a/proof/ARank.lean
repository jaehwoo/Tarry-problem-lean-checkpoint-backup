import CurveCatalogue

/-! Fix the normal rank exponent before the terminal threshold. -/
noncomputable section
namespace PaperI.ChartSelection
open Matrix RegularIntervalPreparation GlobalChart CorrectionMotion GlobalCoverage

def normalRank (hQE : PublishedRealSemialgebraicity) (k a : ℕ) (ha : 1 ≤ a) :=
  Classical.choose (normal_power hQE k a ha)

theorem mode_power_fixed (hQE : PublishedRealSemialgebraicity) (k a d : ℕ) (ha : 1 ≤ a) :
    let n := normalRank hQE k a ha
    ∃ f : ℕ, a ≤ n ∧ n ≤ f ∧ ∀ P : ℝ, 2 ≤ P → ∀ S : AugmentedState k,
      AugmentedTranslationStopped (P^a) S → (P^a)⁻¹ ≤ augmentedOrbitSingularValues k S 4 →
      ∃ m, valid (P^f) S m ∧ modeEligible (P^n) ((P^d)⁻¹) S m := by
  intro n
  have he : a ≤ n ∧ _ := Classical.choose_spec (normal_power hQE k a ha)
  obtain ⟨han,hn⟩ := he
  obtain ⟨q,hnq,hq⟩ := mode_floor_power k n d
  obtain ⟨r5,hr5⟩ := rowLoss_power k 5
  obtain ⟨r6,hr6⟩ := rowLoss_power k 6
  refine ⟨r5+r6+q,han,by omega,?_⟩
  intro P hp S hs h5
  have hp1 : 1 ≤ P := by linarith
  have hd : 0 < (P^d)⁻¹ := by positivity
  have hb := inv_le_one_of_one_le₀ (one_le_pow₀ hp1 (n:=d))
  obtain ⟨hstop,hn',h5'⟩ := hn P hp S hs h5
  have h0 : 0 ≤ P^q := by positivity
  exact compatible_rows S (one_le_pow₀ hp1) hd hb hstop hn' h5' (pow_le_pow_right₀ hp1 hnq)
    (hq P hp) ((hr5 P _ q hp h0 le_rfl).trans (pow_le_pow_right₀ hp1 (by omega)))
    ((hr6 P _ q hp h0 le_rfl).trans (pow_le_pow_right₀ hp1 (by omega)))

#print axioms mode_power_fixed
end PaperI.ChartSelection
open Set RegularIntervalPreparation
namespace PaperI.GlobalChart
open CorrectionMotion ShellAssembly RegularSectionDifferential RegularJointAssembly ChartSelection
open OriginalPiecePacking RegularArcExpressions OriginalNets

theorem schedule_fixed (hQE : PublishedRealSemialgebraicity) (k a d v : ℕ) (ha : 1 ≤ a) :
    let n := normalRank hQE k a ha
    ∃ f q : ℕ, a ≤ n ∧ n ≤ f ∧
      (∀ P : ℝ, 2 ≤ P → Coverage k a d n f P ∧ (P^q)⁻¹ ≤ modeFloor k (P^n) ((P^d)⁻¹)) ∧
      ∀ j : ℕ, ∃ h : ℕ, ∀ P : ℝ, 2 ≤ P →
        StableFit k (P^a) (P^q) (P^f) (P^j) (P^h) ((P^v)⁻¹) := by
  intro n
  obtain ⟨p,han,hnp,hc⟩ := mode_power_fixed hQE k a d ha
  obtain ⟨q,_,hq⟩ := mode_floor_power k n d
  obtain ⟨f0,hs⟩ := anchor_fit_power k a q v
  let f := max p f0
  refine ⟨f,q,han,hnp.trans (le_max_left p f0),?_,?_⟩
  · intro P hp
    refine ⟨?_,hq P hp⟩
    intro S hS h5
    obtain ⟨i,hi,he⟩ := hc P hp S hS h5
    have h1 : 1 ≤ P := by linarith
    exact ⟨i,valid_mono S i (by positivity) (pow_le_pow_right₀ h1 (le_max_left p f0)) hi,he⟩
  · intro j
    obtain ⟨h,hh⟩ := hs f (le_max_right p f0) j
    exact ⟨h,fun P hp H S i w u => hh P H S i w u hp⟩

#print axioms schedule_fixed
open scoped Classical
theorem regular_preparation_fixed (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a d v γ : ℕ) (t β : ℝ) (Z : Agenda k) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters k, T.rank = normalRank hQE k a ha ∧ 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ P δ : ℝ, 2 ≤ P → 0 < δ → δ ≤ 1 →
        ∃ F : Charts T r a P δ, ∃ A : Universal F (P^a), Result T Z r m a d v γ t β P δ F A := by
  let n := normalRank hQE k a ha
  obtain ⟨f,q,han,hnf,htests,hf⟩ := schedule_fixed hQE k a d v ha
  obtain ⟨B,U,hU,hfmt⟩ := formats hCAD hCell hQE r Z
  choose C hc using fun b : Five k => CorrectionMotion.good_exists b.2 b.1.index.succAbove
  obtain ⟨j,hj⟩ := comparison_powers k r f U C hU (fun b => (hc b).1)
  obtain ⟨h,hh⟩ := hf j
  obtain ⟨p,hp⟩ := count_bound hCAD hCell hQE k f γ
  obtain ⟨c,hc'⟩ := family_budget k r B f (a+1) U C
  obtain ⟨w,hw⟩ := slot_power k f
  obtain ⟨E,hE,hvol⟩ := volume k m f t β
  obtain ⟨E',hE',hpool⟩ := volume k m f 0 β
  let T : Parameters k := ⟨n,f,q,B,U,C,j,p,c,h,w,E,E'⟩
  refine ⟨T,rfl,hU,han,hnf,hE,hE',?_⟩
  intro P δ hP hd hd1
  have hpos : 1 ≤ P := by linarith
  have hk : 1 ≤ P^f := one_le_pow₀ hpos
  have hm : 0 ≤ P^(a+1)*δ⁻¹ := by positivity
  obtain ⟨F,hC,hZ⟩ := families hQE Z C hc hfmt hk hm
  obtain ⟨hcover,hfloor⟩ := htests P hP
  obtain ⟨A,ht⟩ := universal F (P^a) (P^n) ((P^d)⁻¹) hcover
  obtain ⟨hgrid,hscale⟩ := hc' hP hd hd1 hm le_rfl F hC
  have hv := hvol P hP A
  exact ⟨F,A,ht,hfloor,hC,hj P hP,hgrid,full_roster hQE F Z hZ,
    covers_rq A hP hd rfl,common_assignment A,hp hP A,scale_count A c hscale,
    all_samples A m hk hm,anchor_margin A m hk hr (hj P hP) ht hfloor (hh P hP),
    fun H clock hH => hw P (P^f) H clock hP hk le_rfl hH,common_card hm,
    hv,Volume.prepared A hm hv,Volume.common A hm (hpool P hP A)⟩

#print axioms regular_preparation_fixed
end PaperI.GlobalChart
