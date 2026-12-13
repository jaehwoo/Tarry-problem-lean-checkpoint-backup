import MeasurableShellStop

open Set MeasureTheory

noncomputable section

namespace RegularIntervalPreparation

/-- The endpoint of the cut interval at which the successive remainders accumulate. -/
inductive HalfArcEnd where
  | left
  | right

/-- Width after `n` halvings of the initial half of `(a,b)`. -/
def halfArcWidth (a b : ℝ) (n : ℕ) : ℝ := (b - a) / 2 / 2 ^ n

def halfArcLo {X : Type*} (side : HalfArcEnd) (a b : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  match side with
  | .left => a x
  | .right => b x - halfArcWidth (a x) (b x) n

def halfArcHi {X : Type*} (side : HalfArcEnd) (a b : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  match side with
  | .left => a x + halfArcWidth (a x) (b x) n
  | .right => b x

def halfArcTail {X : Type*} (side : HalfArcEnd) (a b : X → ℝ) (speed : X × ℝ → ℝ) : ℕ → X → ℝ :=
  clockTail (halfArcLo side a b) (halfArcHi side a b) speed

theorem halfArcWidth_eq (a b : ℝ) (n : ℕ) : halfArcWidth a b n = (b-a) / 2^(n+1) := by
  rw [halfArcWidth, div_div, pow_succ, mul_comm (2 : ℝ)]

theorem halfArc_endpoints_measurable {X : Type*} [MeasurableSpace X]
    (side : HalfArcEnd) {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) (n : ℕ) :
    Measurable (halfArcLo side a b n) ∧ Measurable (halfArcHi side a b n) := by
  have hd : Measurable (fun x => halfArcWidth (a x) (b x) n) :=
    ((hb.sub ha).div_const 2).div_const _
  cases side with
  | left => exact ⟨ha, ha.add hd⟩
  | right => exact ⟨hb.sub hd, hb⟩

theorem halfArc_endpoints_order {X : Type*} (side : HalfArcEnd) {a b : X → ℝ}
    (n : ℕ) (x : X) (hab : a x ≤ b x) :
    a x ≤ halfArcLo side a b n x ∧ halfArcLo side a b n x ≤ halfArcHi side a b n x ∧
    halfArcHi side a b n x ≤ b x := by
  have hpos : 0 ≤ halfArcWidth (a x) (b x) n := by
    unfold halfArcWidth
    exact div_nonneg (div_nonneg (sub_nonneg.mpr hab) (by norm_num)) (by positivity)
  have hlen : halfArcWidth (a x) (b x) n ≤ b x - a x :=
    (div_le_self (show 0 ≤ (b x - a x)/2 by linarith) (one_le_pow₀ (by norm_num))).trans (by linarith)
  cases side <;> simp only [halfArcLo, halfArcHi] <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem halfArc_endpoints_width {X : Type*} (side : HalfArcEnd) (a b : X → ℝ) (n : ℕ) (x : X) :
    halfArcHi side a b n x - halfArcLo side a b n x = halfArcWidth (a x) (b x) n := by
  cases side <;> simp [halfArcLo, halfArcHi]

/-- The clock bound on a cut half-arc uses its own ordinary-coordinate width. -/
theorem halfArcTail_le {X : Type*} [MeasurableSpace X] (side : HalfArcEnd)
    {a b : X → ℝ} {speed : X × ℝ → ℝ} (hv : Measurable speed) (C : ℝ)
    (n : ℕ) (x : X) (hab : a x ≤ b x)
    (hb : ∀ s ∈ Ioo (a x) (b x), |speed (x,s)| ≤ C) :
    halfArcTail side a b speed n x ≤ halfArcWidth (a x) (b x) n * C := by
  obtain ⟨hlo, hord, hhi⟩ := halfArc_endpoints_order side n x hab
  have hspeed : ∀ s ∈ Ioo (halfArcLo side a b n x) (halfArcHi side a b n x), |speed (x,s)| ≤ C :=
    fun s hs => hb s ⟨hlo.trans_lt hs.1, hs.2.trans_le hhi⟩
  rw [← halfArc_endpoints_width side a b n x]
  exact clockTail_le_width C (halfArcLo side a b) (halfArcHi side a b) speed n x hord
    (clockTail_integrableOn hv _ _ C x hspeed) hspeed

/-- I1434 on either half of a measurably indexed cut interval. The speed bound is only needed
in the open parent interval. The same physical cutoff works for both halves and every parameter. -/
theorem first_endpoint_half_arc_stop {X : Type*} [MeasurableSpace X] (side : HalfArcEnd)
    (M : ℝ) (hM : 0 ≤ M) (a b : X → ℝ) (speed : X × ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hv : Measurable speed)
    (hab : ∀ x, a x ≤ b x) (hwidth : ∀ x, b x - a x ≤ 2*M)
    (hspeed : ∀ x s, s ∈ Ioo (a x) (b x) → |speed (x,s)| ≤ 1+M) :
    ∃ stop : X → ℕ, Measurable stop ∧
      (∀ n, {x | stop x = n} = {x | halfArcTail side a b speed n x ≤ 1} ∩
        ⋂ j : Fin n, {x | 1 < halfArcTail side a b speed j.val x}) ∧
      ∀ x, stop x ≤ (⌈(1+M)*M⌉₊).log2 + 1 ∧ halfArcTail side a b speed (stop x) x ≤ 1 ∧
        ∀ j < stop x, 1 < halfArcTail side a b speed j x := by
  apply measurable_first_unit_tail
  · exact measurable_clockTail (fun n => (halfArc_endpoints_measurable side ha hb n).1)
      (fun n => (halfArc_endpoints_measurable side ha hb n).2) hv
  · intro n x
    calc
      halfArcTail side a b speed n x ≤ halfArcWidth (a x) (b x) n * (1+M) :=
        halfArcTail_le side hv (1+M) n x (hab x) (hspeed x)
      _ ≤ (M / 2^n) * (1+M) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact div_le_div_of_nonneg_right (by linarith [hwidth x]) (by positivity)
      _ = _ := by ring

#print axioms halfArcTail_le
#print axioms first_endpoint_half_arc_stop

end RegularIntervalPreparation
