import RelocatedPath

/-! Specializations of the path construction in II.7.29. Existence and
containment of the indicated flow and seed arcs are geometric inputs.
No bound on the distance to the original origin is used as an input. -/
noncomputable section
open Set
namespace Tarry.PaperII

variable {E : Set Point} {d : Point → ℝ} {p q r : Point}
  {G G' : ℝ → ℝ} {I : Set ℝ} {L H C A w z a b : ℝ}

/-- A leg in the given sheet. A horizontal bridge needs only the line
segment. A characteristic needs the ODE and a z-speed bound. A regular
leg includes unit-flux seeds and bounded-coframe transverse arcs. -/
inductive Leg (E : Set Point) (d : Point → ℝ) : Point → Point → ℝ → Prop
  | horizontal {a b z K : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, (a+t*(b-a),z) ∈ E)
      (bound : |b-a| ≤ K) : Leg E d (a,z) (b,z) K
  | flow (g : Arc E d) {K : ℝ}
      (ode : ∀ t ∈ Ioo (0 : ℝ) 1, g.dy t = d (g.point t) * g.dz t)
      (bound : ∀ t ∈ Ioo (0 : ℝ) 1, |g.dz t| ≤ K) :
      Leg E d (g.point 0) (g.point 1) K
  | regular (g : Arc E d) {K : ℝ}
      (ht : ∀ t ∈ Ioo (0 : ℝ) 1, |g.dy t - d (g.point t) * g.dz t| ≤ K)
      (hz : ∀ t ∈ Ioo (0 : ℝ) 1, |g.dz t| ≤ K) :
      Leg E d (g.point 0) (g.point 1) K

theorem Leg.via (leg : Leg E d p q L) (hl : 0 ≤ L) : Via E d p q (2*L) L := by
  cases leg with
  | horizontal h bnd => exact (horizontal_bridge d h).weaken (by linarith) hl
  | flow g ode bnd => exact (g.characteristic ode bnd).weaken (by linarith) le_rfl
  | regular g ht hz => exact (g.of_components ht hz).weaken (by linarith) le_rfl

/-- A cap uses flow, horizontal travel and flow. A collar uses a bridge,
a seed arc and a transverse arc. Each parameter has been rescaled to [0,1].
The bound C*L on a component includes the change of parameter. -/
theorem cap_or_collar (reg : Regular E d C) (rel : Relocated d p C)
    (hl : 1 ≤ L) {x y : Point} (entry : Leg E d p x (C*L))
    (seed : Leg E d x y (C*L)) (final : Leg E d y q (C*L)) :
    Via E d p q (6*C*L) (3*C*L) ∧ JoinedIn E p q ∧ Ranges d q (6*C) L L := by
  have hc := reg.nonneg
  have hn := mul_nonneg hc (zero_le_one.trans hl)
  have h : Via E d p q (6*C*L) (3*C*L) :=
    (((entry.via hn).join (seed.via hn)).join (final.via hn)).weaken
      (by linarith) (by linarith)
  have step : C ≤ 6*C := by linarith
  exact ⟨h,h.joined,(h.weaken le_rfl (show 3*C*L ≤ 6*C*L by linarith)).ranges
    (reg.enlarge step) (rel.enlarge step) hl hl⟩

/-- For either moderate regime, travel to a chosen midline point and, in
the rectangular case, along the horizontal cross section to the flow foot.
Take b = G w for a tube. The last leg is a contained characteristic. -/
theorem moderate (reg : Regular E d C) (rel : Relocated d (a,z) C)
    (m : Midline E d I G G' A) (hz : z ∈ I) (hw : w ∈ I)
    (first : ∀ t ∈ Icc (0 : ℝ) 1, (a+t*(G z-a),z) ∈ E)
    (cross : ∀ t ∈ Icc (0 : ℝ) 1, (G w+t*(b-G w),w) ∈ E)
    (last : Leg E d (b,w) q (C*L))
    (hl : 1 ≤ L) (dz : |w-z| ≤ H) (ht : H ≤ C*L)
    (inCost : |G z-a| ≤ C*L) (outCost : |b-G w| ≤ C*L)
    (seedCost : A*H ≤ C*L) :
    Via E d (a,z) q (6*C*L) (2*C*L) ∧ JoinedIn E (a,z) q ∧ Ranges d q (6*C) L L := by
  have hc := reg.nonneg
  have hn := mul_nonneg hc (zero_le_one.trans hl)
  have pos := (abs_nonneg _).trans (m.residual _ hz)
  have mid := (mul_le_mul_of_nonneg_left dz pos).trans seedCost
  have joined := (m.ribbon reg hz hw first cross).join (last.via hn)
  have h : Via E d (a,z) q (6*C*L) (2*C*L) :=
    joined.weaken (by linarith) (by linarith)
  have step : C ≤ 6*C := by linarith
  exact ⟨h,h.joined,(h.weaken le_rfl (show 2*C*L ≤ 6*C*L by linarith)).ranges
    (reg.enlarge step) (rel.enlarge step) hl hl⟩

end Tarry.PaperII
