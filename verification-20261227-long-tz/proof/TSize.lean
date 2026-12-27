import TSelect
import TGrouping
import TDimensions

/-! II904–945. Compare the original widths at each occupied key to
the representative widths. The terminal key must record r itself,
so we first exclude the subunit range for this branch. -/
noncomputable section
open PaperII.DChart (index)
namespace PaperII.FChart

variable {B H : ℝ} {p g : RefRates}

private def Region (B H : ℝ) (p : RefRates) : Branch → Prop
  | .bounded => H ≤ B*p.r H ∧ p.U H ≤ B^29 ∧ p.v H ≤ B^29
  | .shortC | .longC => H ≤ B*p.r H ∧ 1 < p.U H ∧ p.v H ≤ p.U H
  | .paired => H ≤ B*p.r H ∧ 1 ≤ p.v H
  | .shortP => H ≤ B*p.v H
  | .longP => H ≤ B*p.v H ∧ p.r H * p.U H ≤ B^9 * H * p.v H
  | .terminal => 1 ≤ p.r H ∧ 1 < p.U H ∧ H * p.v H ≤ p.r H * p.U H

private theorem region_of_pick (hB : 8 ≤ B) (hH : B ≤ H) (hp : Valid B p) :
    Region B H p (pick H B p) := by
  have hb : 1 ≤ B := by linarith
  have h : 1 ≤ H := hb.trans hH
  have h0 := zero_lt_one.trans_le h
  have b0 := zero_lt_one.trans_le hb
  have hv : 0 ≤ p.v H := mul_nonneg h0.le (abs_nonneg _)
  have h9 : 1 ≤ B^9 := one_le_pow₀ hb
  have h20 : 1 ≤ B^20 := one_le_pow₀ hb
  unfold pick selectBranch
  by_cases hr : H/B ≤ p.r H
  · rw [if_pos hr]
    have hα : H ≤ B*p.r H := (div_le_iff₀' b0).mp hr
    by_cases hc : B^9 * max 1 (p.v H) < p.U H
    · rw [if_pos hc]
      have hvu := (le_mul_of_one_le_left (zero_le_one.trans (le_max_left 1 (p.v H))) h9).trans_lt hc
      split <;> exact ⟨hα,(le_max_left _ _).trans_lt hvu,(le_max_right _ _).trans hvu.le⟩
    rw [if_neg hc]
    split
    · rename_i hm
      exact ⟨hα,h20.trans hm⟩
    · rename_i hm
      have hv' := le_of_not_ge hm
      refine ⟨hα,(le_of_not_gt hc).trans ?_,hv'.trans (pow_le_pow_right₀ hb (by decide))⟩
      exact (mul_le_mul_of_nonneg_left (max_le h20 hv') (by positivity)).trans_eq
        (pow_add B 9 20).symm
  rw [if_neg hr]
  have hχ : H ≤ B * p.v H := by
    rcases hp.2.2.2 with ha | hc
    · have he : H ≤ B * p.r H := by
        unfold RefRates.r
        linarith only [mul_le_mul_of_nonneg_left ha h0.le]
      exact False.elim (hr ((div_le_iff₀' b0).mpr he))
    · unfold RefRates.v
      linarith only [mul_le_mul_of_nonneg_left hc h0.le]
  by_cases hl : p.U H ≤ H
  · rw [if_pos hl]
    exact hχ
  rw [if_neg hl]
  split
  · rename_i hc
    have hu : 1 < p.U H := h.trans_lt (lt_of_not_ge hl)
    have hcap : p.U H ≤ B*H^2 := by
      refine max_le (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h)) ?_
      exact (mul_le_mul_of_nonneg_left hp.2.2.1 (sq_nonneg H)).trans_eq (mul_comm _ _)
    have hr1 : 1 ≤ p.r H := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans hu)
      rw [one_mul]
      calc
        _ ≤ B*H^2 := hcap
        _ ≤ B*H*(B*p.v H) := by
          rw [sq,← mul_assoc]
          exact mul_le_mul_of_nonneg_left hχ (by positivity)
        _ = B^2*H*p.v H := by ring
        _ ≤ B^9*H*p.v H := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide)) h0.le) hv
        _ ≤ _ := hc.le
    exact ⟨hr1,hu,(mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h0.le h9) hv).trans hc.le⟩
  · rename_i hc
    exact ⟨hχ,le_of_not_gt hc⟩

theorem terminal_one (hB : 8 ≤ B) (hH : B ≤ H) (hg : Valid B g)
    (hq : pick H B g = .terminal) : 1 ≤ g.r H := by
  have h := region_of_pick hB hH hg
  rw [hq] at h
  exact h.1

private theorem same_band (hB : 8 ≤ B) {x y : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (he : index x = index y) :
    x ≤ B*y ∧ y ≤ B*x := by
  have xx := dyad_bounds hx
  have yy := dyad_bounds hy
  rw [he] at xx
  have hb : 2 ≤ B := by linarith
  exact ⟨xx.2.trans (mul_le_mul hb yy.1 (dyad_pos _).le (by positivity)),
    yy.2.trans (mul_le_mul hb xx.1 (dyad_pos _).le (by positivity))⟩

#print axioms region_of_pick
#print axioms terminal_one
#print axioms same_band

private theorem enlarge (hB : 8 ≤ B) {x y : ℝ} (hy : 0 ≤ y)
    {k : ℕ} (hk : k ≤ 29) (hx : x ≤ B^k*y) :
    2*x ≤ B^40*y := by
  have hb : 1 ≤ B := by linarith
  calc
    _ ≤ 2*(B^k*y) := mul_le_mul_of_nonneg_left hx (by norm_num)
    _ ≤ B*(B^k*y) := mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hb) k) hy)
    _ = B^(k+1)*y := by rw [pow_succ',mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by omega)) hy

private theorem longP_width (hB : 8 ≤ B) (hH : B ≤ H)
    (hv : p.v H ≤ B^2*g.v H) (hu : g.U H ≤ B*p.U H)
    (hc : p.r H*p.U H ≤ B^9*H*p.v H) :
    2*p.r H ≤ B^40*(H*g.v H/g.U H) := by
  have hb : 0 < B := by linarith
  have h := hb.trans_le hH
  have hu'' : 1 ≤ g.U H := le_max_left _ _
  have hv' : 0 ≤ g.v H := mul_nonneg h.le (abs_nonneg _)
  have hr : 0 ≤ p.r H := mul_nonneg h.le (abs_nonneg _)
  refine enlarge hB (by positivity) (k:=12) (by decide) ?_
  rw [← mul_div_assoc,le_div_iff₀ (zero_lt_one.trans_le hu'')]
  calc
    _ ≤ p.r H*(B*p.U H) := mul_le_mul_of_nonneg_left hu hr
    _ = B*(p.r H*p.U H) := by ring
    _ ≤ B*(B^9*H*p.v H) := mul_le_mul_of_nonneg_left hc hb.le
    _ ≤ B*(B^9*H*(B^2*g.v H)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (by positivity)) hb.le
    _ = _ := by ring

private theorem terminal_width (hB : 8 ≤ B) (hH : B ≤ H)
    (hr : p.r H ≤ B*g.r H) (hu : p.U H ≤ B*g.U H)
    (hc : H*p.v H ≤ p.r H*p.U H) :
    2*p.v H ≤ B^40*(g.r H*g.U H/H) := by
  have hb : 0 < B := by linarith
  have h := hb.trans_le hH
  have hu' : 1 ≤ p.U H := le_max_left _ _
  have hu'' : 1 ≤ g.U H := le_max_left _ _
  have hr' : 0 ≤ g.r H := mul_nonneg h.le (abs_nonneg _)
  refine enlarge hB (by positivity) (k:=2) (by decide) ?_
  rw [← mul_div_assoc,le_div_iff₀' h]
  exact hc.trans ((mul_le_mul hr hu (zero_le_one.trans hu') (by positivity)).trans_eq (by ring))

#print axioms enlarge
#print axioms longP_width
#print axioms terminal_width

theorem same_size (hB : 8 ≤ B) (hH : B ≤ H) (hp : Valid B p) (hg : Valid B g)
    (ht : tag H (pick H B) p = tag H (pick H B) g) :
    let q := pick H B g
    let U := g.U H
    let v := g.v H
    let r := g.r H
    2*p.r H ≤ B^40*q.R H U v r ∧
    2*p.v H ≤ B^40*q.V H U v r ∧
    2*p.u H ≤ B^40*q.W H U v r ∧
    (q = .bounded ∨ q = .paired ∨ q = .shortC ∨ q = .longC → H ≤ B*p.r H) ∧
    (q = .shortC ∨ q = .longC ∨ q = .terminal → U ≤ B*p.u H) ∧
    (q = .terminal → r ≤ B*p.r H) ∧
    (q = .paired ∨ q = .shortP ∨ q = .longP → v ≤ B^2*p.v H) := by
  have hb : 1 ≤ B := by linarith
  have b0 := zero_lt_one.trans_le hb
  have h := b0.trans_le hH
  have ep := region_of_pick hB hH hp
  have eg := region_of_pick hB hH hg
  have eq : pick H B p = pick H B g := congrArg Prod.fst ht
  unfold tag at ht
  rw [eq] at ep ht
  have hu : 1 ≤ p.U H := le_max_left _ _
  have hu' : 1 ≤ g.U H := le_max_left _ _
  have huv : p.u H ≤ p.U H := le_max_right _ _
  have hv : 0 ≤ p.v H := mul_nonneg h.le (abs_nonneg _)
  have hv' : 0 ≤ g.v H := mul_nonneg h.le (abs_nonneg _)
  have pow1 {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ B*y) : 2*x ≤ B^40*y :=
    enlarge hB hy (k:=1) (by decide) (by simpa only [pow_one] using hx)
  have old_r : 2*p.r H ≤ B^40*H := pow1 h.le
    ((mul_le_mul_of_nonneg_left hp.1 h.le).trans_eq (mul_comm _ _))
  have dual {x y : ℝ} (hx : x ≤ B*H) (hy : H ≤ B*y) : x ≤ B^2*y :=
    hx.trans ((mul_le_mul_of_nonneg_left hy b0.le).trans_eq (by ring))
  have par (hs : H ≤ B*p.v H) (ht : H ≤ B*g.v H) :
      p.v H ≤ B^2*g.v H ∧ g.v H ≤ B^2*p.v H :=
    ⟨dual ((mul_le_mul_of_nonneg_left hp.2.1 h.le).trans_eq (mul_comm _ _)) ht,
      dual ((mul_le_mul_of_nonneg_left hg.2.1 h.le).trans_eq (mul_comm _ _)) hs⟩
  have liftU (he : index (p.U H) = index (g.U H)) :
      p.U H ≤ B*g.U H ∧ g.U H ≤ B*p.U H ∧ 2*p.u H ≤ B^40*g.U H ∧
        (1 < p.U H → g.U H ≤ B*p.u H) := by
    obtain ⟨hx,hy⟩ := same_band hB hu hu' he
    refine ⟨hx,hy,pow1 (zero_le_one.trans hu') (huv.trans hx),fun hp' => ?_⟩
    have heq : p.U H = p.u H := max_eq_right (by
      exact ((lt_max_iff.mp hp').resolve_left (lt_irrefl _)).le)
    exact hy.trans_eq (congrArg (B*·) heq)
  dsimp only
  cases hq : pick H B g <;> rw [hq] at ep eg ht <;>
    simp [Branch.R, Branch.V, Branch.W]
  · have unit {x : ℝ} (hx : x ≤ B^29) : 2*x ≤ B^40 := by
      simpa only [mul_one] using enlarge hB (show (0:ℝ) ≤ 1 from zero_le_one)
        (k:=29) le_rfl (hx.trans_eq (mul_one _).symm)
    exact ⟨old_r,unit ep.2.2,unit (huv.trans ep.2.1),ep.1⟩
  · obtain ⟨hx,_,hw,ht'⟩ := liftU (congrArg (fun z => z.2.1) ht)
    exact ⟨old_r,pow1 (zero_le_one.trans hu') (ep.2.2.trans hx),hw,ep.1,ht' ep.2.1⟩
  · obtain ⟨hx,_,hw,ht'⟩ := liftU (congrArg (fun z => z.2.1) ht)
    exact ⟨old_r,pow1 (zero_le_one.trans hu') (ep.2.2.trans hx),hw,ep.1,ht' ep.2.1⟩
  · obtain ⟨_,_,hw,_⟩ := liftU (congrArg (fun z => z.2.1) ht)
    obtain ⟨hv1,hv2⟩ := same_band hB ep.2 eg.2 (congrArg (fun z => z.2.2) ht)
    exact ⟨old_r,pow1 hv' hv1,hw,ep.1,hv2.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hb (by decide)) hv)⟩
  · obtain ⟨_,_,hw,_⟩ := liftU (congrArg (fun z => z.2.1) ht)
    obtain ⟨hv1,hv2⟩ := par ep eg
    exact ⟨old_r,enlarge hB hv' (by decide) hv1,hw,hv2⟩
  · obtain ⟨_,hy,hw,_⟩ := liftU (congrArg (fun z => z.2.1) ht)
    obtain ⟨hv1,hv2⟩ := par ep.1 eg.1
    exact ⟨longP_width hB hH hv1 hy ep.2,enlarge hB hv' (by decide) hv1,hw,hv2⟩
  · obtain ⟨hx,_,hw,ht'⟩ := liftU (congrArg (fun z => z.2.2) ht)
    obtain ⟨hr1,hr2⟩ := same_band hB ep.1 eg.1 (congrArg (fun z => z.2.1) ht)
    exact ⟨pow1 (zero_le_one.trans eg.1) hr1,terminal_width hB hH hr1 hx ep.2.2,
      hw,ht' ep.2.1,hr2⟩

#print axioms same_size
end PaperII.FChart
