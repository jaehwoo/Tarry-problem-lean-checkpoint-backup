import SXTAnchor
import SXVSignificant

/-! I1567 and II1364. Use the actual Tz clock, including the two first
jet terms in the moving frame. All power losses precede the scale. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection
open PaperII.SVChart (signed_rate_bound)
namespace PaperII.SFChart

variable {P : ℝ} {g v n r e : ℕ}

theorem firstRate_small {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ} {C : Five 6 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 6} {I : Set ℝ}
    (hc : ComparisonBound 6 r K U C (P^g))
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

variable {δ τ β : ℝ} {T : Parameters 6} {Z : Agenda 6} {m a d γ : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem original_significant
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ margin 6 (P^a) / 8)
    (b : Five 6) (hb : b.1 = .Tz) (l : (F b).Labels) (x : Input 6)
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
end PaperII.SFChart
