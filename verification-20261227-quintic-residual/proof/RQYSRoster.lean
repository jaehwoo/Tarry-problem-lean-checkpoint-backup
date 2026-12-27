import RQAYExtract

/-! I1631–1643. The corrected numerator is polynomial in the raw
rates and their first jets. No division is needed to prepare it. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking

namespace PaperII.RYChart.Swap

/-- Keep the nine earlier entries, plus δ′β₀−δβ₀′−δ²α₀. -/
def jointAgenda (k : ℕ) : Agenda k where
  size := 10
  entry := ![.add (.rate 0) (.intrinsic (.rate 1)),
             .sub (.rate 5) (.intrinsic (.rate 4)),
             .sub (.rate 2) (.mul (.rate 1) (.rate 4)),
             .add (.add (.rate 1) (.mul (.rate 0) (.rate 4))) (.intrinsic (.rate 2)),
             .add (.rate 3) (.intrinsic (.rate 4)),
             .sub (.rate 3) (.intrinsic (.rate 1)),
             .sub (.add (.rate 4) (.mul (.rate 1) (.rate 5))) (.intrinsic (.rate 2)),
             .add (.rate 0) (.intrinsic (.rate 2)),
             .sub (.rate 1) (.mul (.rate 2) (.rate 3)),
             .sub (.sub (.mul (.intrinsic (.rate 3)) (.rate 1))
               (.mul (.rate 3) (.intrinsic (.rate 1)))) (.mul (.mul (.rate 3) (.rate 3)) (.rate 0))]

abbrev joint (k : ℕ) (v : Fin 10) := (jointAgenda k).entry v

section Gap
variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
  {q : Fin 5 → ℝ} {M : ℝ} {j : Fin 6} (F : Chart rows c q M j)
  (i : Fin F.C.count) (T : Table (F.C.domain i) M) (t : Fin (T.n+1)) (x : Base k)

theorem joint_values (s : ℝ) :
    let R := fun (v : Fin 6) (a : ℕ) => F.val i x (jet (.rate v) a) s
    F.val i x (joint k 0) s = R 0 0 + R 1 1 ∧
    F.val i x (joint k 1) s = R 5 0 - R 4 1 ∧
    F.val i x (joint k 2) s = R 2 0 - R 1 0 * R 4 0 ∧
    F.val i x (joint k 3) s = R 1 0 + R 0 0 * R 4 0 + R 2 1 ∧
    F.val i x (joint k 4) s = R 3 0 + R 4 1 ∧
    F.val i x (joint k 5) s = R 3 0 - R 1 1 ∧
    F.val i x (joint k 6) s = R 4 0 + R 1 0 * R 5 0 - R 2 1 ∧
    F.val i x (joint k 7) s = R 0 0 + R 2 1 ∧
    F.val i x (joint k 8) s = R 1 0 - R 2 0 * R 3 0 ∧
    F.val i x (joint k 9) s = R 3 1*R 1 0-R 3 0*R 1 1-R 3 0*R 3 0*R 0 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem joint_legal (s : ℝ) (hs : s ∈ Ioo (T.left t x) (T.right t x)) (v : Fin 10) :
    (joint k v).legal (F.C.sectionMap i) c.index (pack x s) := by
  have hn : bodyRate (F.C.sectionMap i) c.index (pack x s) ≠ 0 :=
    (F.basic_legal i T t x s hs).1 0
  fin_cases v
  · exact ⟨hn,hn,hn⟩
  · exact ⟨hn,hn,hn⟩
  · exact ⟨hn,hn,hn⟩
  · exact ⟨⟨hn,hn,hn⟩,hn,hn⟩
  · exact ⟨hn,hn,hn⟩
  · exact ⟨hn,hn,hn⟩
  · exact ⟨⟨hn,hn,hn⟩,hn,hn⟩
  · exact ⟨hn,hn,hn⟩
  · exact ⟨hn,hn,hn⟩

  · exact ⟨⟨⟨⟨hn,hn⟩,hn⟩,hn,hn,hn⟩,⟨hn,hn⟩,hn⟩

theorem joint_step (s : ℝ) (hs : s ∈ Ioo (T.left t x) (T.right t x))
    (v : Fin 10) (a : ℕ) :
    HasDerivAt (F.val i x (jet (joint k v) a))
      (F.val i x (jet (joint k v) (a+1)) s * (F.arc i T t).v (x,s)) s :=
  F.jet_step i T t x s hs _ (joint_legal F i T t x s hs v) a

private theorem joint_listed (r : ℕ) (v : Fin 10) :
    ∃ m, (jointAgenda k).table r m = joint k v := by
  let p : (jointAgenda k).Index r := (.inr v,0)
  refine ⟨Fintype.equivFin _ p,?_⟩
  rw [Agenda.table, Equiv.symm_apply_apply]
  rfl

/-- The roster also lists order zero. Comparing that entry before using
the higher jets gives an estimate relative to every point, even at zeros. -/
theorem joint_relative {d₀ e₀ r : ℕ} {U : ℝ}
    (hd : F.MatchesDegree i d₀ e₀ ((jointAgenda k).table r) T)
    (hU : ClockBounds.width d₀ e₀ ≤ U) (d : Bool) (n : ℕ) (a b H : ℝ)
    (hn : n < (F.arc i T t).stop d x)
    (ha : a ∈ Icc ((F.arc i T t).lo d n x) ((F.arc i T t).hi d n x))
    (hb : b ∈ Icc ((F.arc i T t).lo d n x) ((F.arc i T t).hi d n x))
    (hab : a < b) (hH : 0 < H) (hm : (F.arc i T t).mass x a b = H) :
    ∀ v : Fin 10, ∀ y ∈ Icc a b, ∀ l ≤ r, ∀ s ∈ Icc a b,
      |F.val i x (jet (joint k v) l) s| ≤ (2*U/H)^l * (U * |F.val i x (joint k v) y|) := by
  let A := F.arc i T t
  let D := ClockBounds.width d₀ e₀
  have hD : 0 < D := ClockBounds.width_pos _ _
  have hu : 0 < U := hD.trans_le hU
  have gap := A.peeled_open hn
  have active : x ∈ T.active t := by
    by_contra hx
    change T.left t x < T.right t x at gap
    simp [Table.left,Table.right,indicator_of_not_mem hx] at gap
  have al : A.a x = T.u t.castSucc x := indicator_of_mem active _
  have ar : A.b x = T.u t.succ x := indicator_of_mem active _
  have sub : Icc a b ⊆ Ioo (A.a x) (A.b x) :=
    (Icc_subset_Icc ha.1 hb.2).trans (A.interior d n gap)
  have hL := (sub (left_mem_Icc.mpr hab.le)).1
  have hR := (sub (right_mem_Icc.mpr hab.le)).2
  have room := A.room d n x ha hb
  rw [al] at hL
  rw [ar] at hR
  rw [al,ar] at room
  intro v y hy
  have legal := fun s hs => joint_legal F i T t x s (sub hs) v
  obtain ⟨m,he⟩ := joint_listed (k := k) r v
  have cmp := F.degree_bounds i T _ hd x t a b hab.le hL hR room.1 room.2 m (by
    intro s hs
    rw [he]
    exact F.jet_domain i T t x s (sub hs) _ (legal s hs) 0)
  rw [he] at cmp
  have bound (s : ℝ) (hs : s ∈ Icc a b) :
      |F.val i x (joint k v) s| ≤ U * |F.val i x (joint k v) y| :=
    (cmp s hs y hy).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))
  have prep := F.degree_prepared i T _ hd (joint k v) r ((jointAgenda k).extra_listed r v)
  intro l hl s hs
  refine (prep t d n x a b H _ hn ha hb hab hH hm legal bound l hl s hs).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ 2*D/H by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) hH.le) l)
      (mul_nonneg hu.le (abs_nonneg _))

end Gap

variable {k r B : ℕ} {K M U : ℝ} {b : Five k} {q : Fin 5 → ℝ}

/-- The reference point may be the assigned anchor. -/
def JointJets (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base k) (r : ℕ) (U : ℝ) (e : ℕ) (I : Set ℝ) : Prop :=
  ∀ v : Fin 10, ∀ y ∈ I, ∀ l ≤ r, ∀ s ∈ I,
    |(A.F j).val h x (jet (joint k v) l) s| ≤
      (2*U/2^e)^l * (U * |(A.F j).val h x (joint k v) y|)

#print axioms joint_values
#print axioms joint_legal
#print axioms joint_step
#print axioms joint_listed
#print axioms joint_relative
end PaperII.RYChart.Swap
end
