import HLFResidual
import ChartModeLoss
import HLFBody
import HLVSignificant

/-! I1567, II1592–1632. Test the weak direction at the original stopped state.
The lower bound uses the domain exponent and precedes the choice of
accuracy and the losses from interval preparation. -/
noncomputable section
open PaperI PaperI.ChartSelection PaperI.GlobalChart PaperI.FittedRateErrorStage
namespace PaperII.LFChart

theorem margin_anti {L K : ℝ} (hL : 1 ≤ L) (hlk : L ≤ K) : margin 11 K ≤ margin 11 L := by
  have ht := add_nonneg (tailCost_nonneg 11) (shearCost_nonneg 11)
  have hl := zero_lt_one.trans_le hL
  have hk := hl.trans_le hlk
  unfold margin
  apply inv_anti₀ (by positivity)
  gcongr

theorem stopped_fit {L K c : ℝ} {S : AugmentedState 11}
    (hL : 1 ≤ L) (hlk : L ≤ K) (hc : 0 < c) (hc' : c ≤ 1)
    (hstop : AugmentedTranslationStopped L S)
    (h5 : L⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hs : secondary K c S) (hw : TerminalWitness S (terminalCut 11 K c)) :
    3 * margin 11 L / 4 ≤ |fittedRates 5 S 0| + |fittedRates 5 S 1| := by
  have hK := hL.trans hlk
  have hk := zero_lt_one.trans_le hK
  have hi := inv_anti₀ (zero_lt_one.trans_le hL) hlk
  have ht := fixed_thresholds 11 hK hc hc'
  have h5' := hi.trans h5
  have h6 := hs.1
  have hg : augmentedOrbitSingularValues 11 S 5 < augmentedOrbitSingularValues 11 S 4 :=
    ((h6.trans_le ht.eps_small).trans (by linarith only [inv_pos.mpr hk] :
        K⁻¹ / 4 < K⁻¹)).trans_le h5'
  have hf := (witness_iff hg).mp hw
  have hr := (fitted_control S 5 hK h5' ht.nu_pos ht.err_pos.le
    (h6.le.trans ht.eps_tol) hf).2
  have hm := margin_anti hL hlk
  have hd : |weakest S 3| ≤ margin 11 L := by
    have hp := (pivot_deletion S 3 h5').trans hs.2.le
    exact (((inv_mul_le_iff₀ hk).mp hp).trans ht.mu_small).trans (ht.nu_small.trans hm)
  have hlast := (h6.le.trans ht.eps_small).trans
    (div_le_div_of_nonneg_right hi (by norm_num))
  have hmax := shear_large S hL hstop (weakest S) (unit_last _)
    ((last_image _).le.trans hlast) hd

  have ha : fitCut 11 K c ≤ margin 11 L / 8 :=
    ht.err_small.trans (div_le_div_of_nonneg_right hm (by norm_num))
  have hu := margin_pos 11 hL
  rcases hmax with h | h
  · have h0 : |weakest S 0| ≤ |fittedRates 5 S 0| + fitCut 11 K c :=
      ratio_lower (ht.nu_pos.trans_le hf) (weakest_bound S 5) (hr 0)
    linarith only [hu,h,h0,ha,abs_nonneg (fittedRates 5 S 1)]
  · have h1 : |weakest S 1| ≤ |fittedRates 5 S 1| + fitCut 11 K c :=
      ratio_lower (ht.nu_pos.trans_le hf) (weakest_bound S 5) (hr 1)
    linarith only [hu,h,h1,ha,abs_nonneg (fittedRates 5 S 0)]

theorem choose_accuracy (a : ℕ) : ∃ v₀ : ℕ, ∀ v ≥ v₀,
    ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ margin 11 (P^a) / 8 := by
  obtain ⟨q,_,hq⟩ := mode_floor_power 11 a 0
  refine ⟨q+3, fun v hv P hP => ?_⟩
  have hp : 1 ≤ P := by linarith
  have hk : 1 ≤ P^a := one_le_pow₀ hp
  have hl := hq P hP
  simp only [modeFloor, le_min_iff] at hl
  have hm : (P^q)⁻¹ ≤ margin 11 (P^a) := hl.2.2.2.2.trans
    (mul_le_of_le_one_left (margin_pos 11 hk).le (inv_le_one_of_one_le₀ hk))
  refine (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp hv)).trans ?_
  rw [pow_add, mul_inv, div_eq_mul_inv]
  exact mul_le_mul hm (inv_anti₀ (by norm_num)
    ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP 3))) (by positivity) (margin_pos 11 hk).le

#print axioms margin_anti
#print axioms stopped_fit
#print axioms choose_accuracy
end PaperII.LFChart
end

/-! Transfer the original Tz tests to the normalized rates of exactly
the correction chosen at the receiving label. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage PaperI.CorrectionMotion
namespace PaperII.LFChart

variable {P δ τ β : ℝ} {T : Parameters 11} {Z : Agenda 11} {r m a d v γ : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem anchor_fit
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ margin 11 (P^a) / 8)
    (b : Five 11) (hb : b.1 = .Tz) (l : (F b).Labels) (x : Input 11)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hu : x ∈ (A.Q b).piece l.1) :
    let j := l.2.1.1
    let i := l.2.1.2.1
    let u := correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val
    let w := slotRate ((F b).A l.1) j i x.1 (originalUpperAffineComp x.2 u j)
    4 * (P^v)⁻¹ ≤ |w 0| + |w 1| ∧ |w 3| ≤ (P^d)⁻¹ + (P^v)⁻¹ := by
  intro j i u w
  have hp : 1 ≤ P := by linarith
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.Tz,b.2) from Prod.ext hb rfl] at hel
  have hm := stopped_fit (one_le_pow₀ hp) (pow_le_pow_right₀ hp hrank)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
    hlegal.1.2.1 hlegal.1.2.2 hel.1 hel.2.1
  have hd : |fittedRates 5 (current x) 3| ≤ (P^d)⁻¹ := hel.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := hres.anchor b l x hx e he
  specialize ha hH
  change coordinateL2Norm (otherBodyRates b.1.index w -
    fittedRates b.1.index (current x)) ≤ (P^v)⁻¹ at ha
  have hn : b.1.index = 5 := by rw [hb]; rfl
  rw [hn] at ha
  let V := fittedRates 5 (current x)
  have hbd (k : Fin 5) := (SampleMinorVolume.abs_le_coordinateL2Norm
    (otherBodyRates 5 w - V) k).trans ha
  have h0 : |w 0 - V 0| ≤ (P^v)⁻¹ := hbd 0
  have h1 : |w 1 - V 1| ≤ (P^v)⁻¹ := hbd 1
  have h3 : |w 3 - V 3| ≤ (P^v)⁻¹ := hbd 3
  rw [abs_sub_comm] at h0 h1
  change 3 * margin 11 (P^a) / 4 ≤ |V 0| + |V 1| at hm
  change |V 3| ≤ (P^d)⁻¹ at hd
  exact ⟨by linarith only [hm,hacc,(abs_sub_abs_le_abs_sub _ _).trans h0,
    (abs_sub_abs_le_abs_sub _ _).trans h1],
    by linarith only [hd,(abs_sub_abs_le_abs_sub _ _).trans h3]⟩

#print axioms anchor_fit
end PaperII.LFChart
end

/-! I1567 and II1592–1632. Use the actual Tz clock, including the two first
jet terms in the moving frame. All power losses precede the scale. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection
open PaperII.LVChart (signed_rate_bound)
namespace PaperII.LFChart

variable {P : ℝ} {g v n r e : ℕ}

theorem firstRate_small {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ} {C : Five 11 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 11} {I : Set ℝ}
    (hc : ComparisonBound 11 r K U C (P^g))
    (hest : SlotEstimate A j i t x r U e I)
    (hK : 1 ≤ K) (hP : 2 ≤ P) (hr : 1 ≤ r) (hjet : P^(2*g+v) ≤ (2:ℝ)^e)
    (y : ℝ) (hy : y ∈ I) (l : Fin 6) :
    |firstRate A j i x y l| ≤ (P^v)⁻¹ := by
  have hp : 0 < P := by linarith
  obtain ⟨z,hz,_,hj⟩ := hest.relative (.inl l)
  have hb := (signed_rate_bound hest hK z hz l).trans (hc.speed b)
  have hh : |firstRate A j i x y l| ≤ (2*U/2^e)^1 * |slotRate A j i x z l| := hj 1 hr y hy
  rw [pow_one] at hh
  refine hh.trans ((mul_le_mul (div_le_div_of_nonneg_right hc.comparison (by positivity))
    hb (abs_nonneg _) (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
  rw [pow_add, mul_comm 2 g, pow_mul] at hjet
  exact (by ring : P^v * (P^g * P^g) = (P^g)^2 * P^v).le.trans hjet

theorem significant_rates (hP : 2 ≤ P) (hn : v+g ≤ n) {w j : Gp}
    (hs : 4 * (P^v)⁻¹ ≤ |w 0| + |w 1|) (h4 : |w 4| ≤ P^g)
    (hj : |j 2| ≤ (P^v)⁻¹) :
    1 ≤ P^n * |fRate w j 0| ∨ 1 ≤ P^n * |fRate w j 1| := by
  have hp : 1 ≤ P := by linarith
  have hg : 1 ≤ P^g := one_le_pow₀ hp
  by_contra! h
  have small (z : ℝ) (hz : P^n * |z| < 1) : |z| < (P^v)⁻¹ ∧ |z| * P^g < (P^v)⁻¹ := by
    have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hn) (abs_nonneg z)).trans_lt hz
    rw [pow_add,mul_assoc,mul_comm (P^g)] at hh
    have he : |z| * P^g < (P^v)⁻¹ := by
      rw [← one_div, lt_div_iff₀ (by positivity), mul_comm _ (P^v)]
      exact hh
    exact ⟨(le_mul_of_one_le_right (abs_nonneg _) hg).trans_lt he,he⟩
  obtain ⟨ha,hag⟩ := small (w 0) h.1
  have hc := (small _ h.2).1
  have hac : |w 0 * w 4| < (P^v)⁻¹ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans_lt hag
  have h1 : |w 1| ≤ |fRate w j 1| + |w 0 * w 4| + |j 2| := by
    have eq : w 1 = fRate w j 1 - w 0 * w 4 - j 2 := by
      change w 1 = w 1 + w 0 * w 4 + j 2 - w 0 * w 4 - j 2
      ring
    exact (congrArg abs eq).le.trans ((abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _))
  linarith only [hs,ha,hc,hac,hj,h1]

#print axioms firstRate_small
#print axioms significant_rates

variable {δ τ β : ℝ} {T : Parameters 11} {Z : Agenda 11} {m a d γ : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem original_significant
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ margin 11 (P^a) / 8)
    (b : Five 11) (hb : b.1 = .Tz) (l : (F b).Labels) (x : Input 11)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v+T.chartPower ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let w := fRate (slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
      (firstRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
    (1 ≤ P^n * |w 0| ∨ 1 ≤ P^n * |w 1|) ∧ |w 3| ≤ (P^d)⁻¹ + 2 * (P^v)⁻¹ := by
  subst s
  have hK : 1 ≤ P^T.grid := one_le_pow₀ (by linarith)
  obtain ⟨hfit,hd⟩ := anchor_fit hres hP hrank hacc b hb l x hx e he hH hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hslot,_⟩ := hres.anchor b l x hx e he
  have hest := hslot.2.2.2.2.1
  have hy := hslot.2.2.1
  have hdv := firstRate_small hres.compare hest hK hP hr hjet _ hy
  have h4 := (signed_rate_bound hest hK _ hy 4).trans (hres.compare.speed b)
  exact ⟨significant_rates hP hn hfit h4 (hdv 2),
    (abs_add_le _ _).trans ((add_le_add hd (hdv 4)).trans_eq (by ring))⟩

#print axioms original_significant
end PaperII.LFChart
end
