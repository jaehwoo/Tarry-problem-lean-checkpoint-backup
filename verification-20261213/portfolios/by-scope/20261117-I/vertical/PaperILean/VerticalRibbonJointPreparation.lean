import PaperILean.VerticalRibbonSeedGrid

/-! The original fixed-width and moderate ribbons use the same literal
simultaneously prepared roster. No new endpoint selection is made here. -/

noncomputable section
namespace PaperI.VerticalRibbon

open Set Filter MeasureTheory
open PaperI.ModerateCorridor PaperI.CorridorBands
open PaperI.CommonNullAssignment PaperI.Preparation PaperI.WideRibbon
open PaperII.EndpointRangesWhole
open scoped ContDiff

private theorem roster_amplitudes {k u nPow rPow : ℕ} {P w U L C : ℝ}
    (hP : 2≤P) (hw : 1≤w) (hU0 : 0≤U) (hU : U≤P^u) (hC : C≤P^u)
    (hN : nullOriginalNormalBudget k≤P^nPow) :
    let Q := P^(u+max nPow (rPow+2))
    (∀ n : Fin k, ribbonScalarBudgets k rPow P w U L C (.inl (.inl n))≤Q) ∧
    ribbonScalarBudgets k rPow P w U L C (.inl (.inr 2))≤Q ∧
    ribbonScalarBudgets k rPow P w U L C (.inl (.inr 1))≤Q ∧
    ribbonScalarBudgets k rPow P w U L C (.inr ())≤Q*w := by
  intro Q
  have hP1 : 1≤P := by linarith
  have hw₀ := zero_le_one.trans hw
  have hQ (s : ℕ) (hs : s≤max nPow (rPow+2)) : P^(u+s)≤Q :=
    pow_le_pow_right₀ hP1 (Nat.add_le_add_left hs _)
  refine ⟨?_,hC.trans (pow_le_pow_right₀ hP1 (Nat.le_add_right _ _)),
    hU.trans (pow_le_pow_right₀ hP1 (Nat.le_add_right _ _)),?_⟩
  · intro n
    change nullOriginalNormalBudget k*U≤Q
    calc
      _ ≤ P^nPow*P^u := mul_le_mul hN hU hU0 (by positivity)
      _ = P^(u+nPow) := by rw [pow_add,mul_comm]
      _ ≤ Q := hQ _ (le_max_left ..)
  · have hr : 1≤P^rPow := one_le_pow₀ hP1
    have hrw : 1≤P^rPow*w := by nlinarith only [mul_le_mul hr hw (zero_le_one) (by positivity : 0≤P^rPow)]
    have h4 : (4:ℝ)≤P^2 := (show (4:ℝ)≤2^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP 2)
    change U*(1+3*P^rPow*w)≤Q*w
    calc
      _ ≤ U*(4*(P^rPow*w)) := mul_le_mul_of_nonneg_left (by linarith) hU0
      _ ≤ P^u*(P^2*(P^rPow*w)) := by gcongr
      _ = P^(u+(rPow+2))*w := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hQ _ (le_max_right ..)) hw₀

/-- Exact width handoff at one good point of the source ribbon certificate.
The prepared widths and local seed regularity are explicit because the
existential certificate type erases those construction facts. -/
theorem prepared_vertical_widths_from_certificate {ι : Type} [DecidableEq ι]
    {k e ratePow comparePow widthPow u nPow : ℕ}
    {P Λ a b w W h cP U B M : ℝ} {l r : ℝ → ℝ} {E core : Set Plane}
    {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι}
    {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (F : CoefficientSpace k) (ref : ℝ)
    (X : JointRibbonCertificate P Λ (P^(max ratePow comparePow)) e (2*k) (a:=a) (b:=b)
      (w:=w) (h:=h) (cP:=cP) l r E core c d v retain labels rep fixed
      (ribbonScalarRoster F c d (corridorMid l r) ref)
      (ribbonScalarBudgets k ratePow P w U (geomLength w (b-a) h) B))
    (hP : 2≤P) (hw : 1≤w) (hW1 : 1≤W) (hH : 1≤b-a)
    (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hU0 : 0≤U) (hB0 : 0≤B)
    (hU : U≤P^u) (hB : B≤P^u) (hN : nullOriginalNormalBudget k≤P^nPow)
    (hL : X.prepared.longitudinal=b-a) (hW : X.prepared.transverse=W)
    (hCompare : w≤P^widthPow*W)
    (q : Plane) (hq : q∈X.prepared.goodParam)
    (hΓ : ContDiffAt ℝ ∞ (corridorMid l r) q.1)
    (g : Fin 6 → ℝ) (hy : g 4=q.2+corridorMid l r q.1) (hz : g 5=q.1)
    (hx : g 2=c (point (corridorMid l r) q))
    (hFirst : |deriv (corridorMid l r) q.1-d (point (corridorMid l r) q)|≤M*(b-a))
    (hd : g 3=d (point (corridorMid l r) q))
    (hHigher : ∀ j : ℕ, 2≤j → j≤k →
      |iteratedDeriv j (corridorMid l r) q.1|≤M*(b-a)^(3-(j:ℤ))) :
    let E₁ := e+(u+max nPow (ratePow+2))+widthPow
    PreparedWideWidths (originalUpperCoefficientPullback F g) (widePreparedGraph g c)
      (centeredSeed (corridorMid l r) g) W (b-a) (M*((b-a)/W)) (P^E₁*W) (P^E₁) := by
  intro E₁
  let Γ := corridorMid l r
  let H := b-a
  let amp := ribbonScalarBudgets k ratePow P w U (geomLength w H h) B
  let Q := P^(u+max nPow (ratePow+2))
  have hp : 1≤P := by linarith
  have hw' : 0<w := lt_of_lt_of_le zero_lt_one hw
  have hW' : 0<W := lt_of_lt_of_le zero_lt_one hW1
  have hH' : 0<H := lt_of_lt_of_le zero_lt_one hH
  have hpoint : point Γ q ∈ E := by
    apply X.prepared.inside
    have hsub := X.prepared.goodParam_subset hq
    rw [X.actual_patch] at hsub ⊢
    exact ⟨q,hsub,rfl⟩
  have hj (n : RibbonReadoutIndex k) (i j : ℕ) (hij : i+j≤2*k) :
      |mixedJet (ribbonScalarRoster F c d Γ ref n ∘ point Γ) i j q| * (H^i*W^j)≤P^e*amp n := by
    have hb := X.prepared.scalar_jets q hq n i j hij
    rw [X.actual_patch,hL,hW] at hb
    exact (le_div_iff₀ (by positivity : 0<H^i*W^j)).mp hb
  obtain ⟨hPositive,hCurv,hShort,hLong⟩ := roster_amplitudes (k:=k) (rPow:=ratePow)
    (L:=geomLength w H h) hP hw hU0 hU hB hN
  have hQ : P^e*Q*P^widthPow=P^E₁ := by
    dsimp [Q,E₁]
    simp only [pow_add]
  have hBound : P^e*Q≤P^E₁ := by
    rw [← hQ]
    have hPow : 1≤P^widthPow := one_le_pow₀ hp
    exact le_mul_of_one_le_right (by positivity) hPow
  apply prepared_wide_widths_from_joint_roster F c d Γ g q hE hc hpoint hΓ hy hz hx (ref:=ref)
    hW' hH' (by positivity) (fun n => P^e*amp n) hj
  · intro n
    exact (mul_le_mul_of_nonneg_left (hPositive n) (by positivity)).trans hBound
  · exact (mul_le_mul_of_nonneg_left hCurv (by positivity)).trans hBound
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hShort (by positivity)).trans hBound) hW'.le
  · calc
      _ ≤ P^e*(Q*w) := mul_le_mul_of_nonneg_left hLong (by positivity)
      _ ≤ P^e*(Q*(P^widthPow*W)) := by gcongr
      _ = P^E₁*W := by rw [← hQ]; ring
  · apply vertical_seed_weights hW' hH' Γ g (by rwa [hz])
    · rwa [hz,hd]
    · intro j hj hjk
      rw [hz]
      exact hHigher j hj hjk

end PaperI.VerticalRibbon
