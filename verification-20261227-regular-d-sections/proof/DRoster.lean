import Prepared

/-! Relative preparation for the three mixed rates of the regular d-chart,
I1510 and I1539–1541. All three expressions are fixed before the scale. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking

namespace PaperII.DChart

/-- In order, α + β′, γ − β_y′ and ξ − β β_y. Primes are signed clock
derivatives, taken before choosing either orientation of a sampling interval. -/
def mixedAgenda (k : ℕ) : Agenda k where
  size := 3
  entry := ![.add (.rate 0) (.intrinsic (.rate 1)),
             .sub (.rate 5) (.intrinsic (.rate 4)),
             .sub (.rate 2) (.mul (.rate 1) (.rate 4))]

abbrev mixed (k : ℕ) (v : Fin 3) := (mixedAgenda k).entry v

section Gap
variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
  {q : Fin 5 → ℝ} {M : ℝ} {j : Fin 6} (F : Chart rows c q M j)
  (i : Fin F.C.count) (T : Table (F.C.domain i) M) (t : Fin (T.n+1)) (x : Base k)

theorem mixed_values (s : ℝ) :
    let R := fun (v : Fin 6) (a : ℕ) => F.val i x (jet (.rate v) a) s
    F.val i x (mixed k 0) s = R 0 0 + R 1 1 ∧
    F.val i x (mixed k 1) s = R 5 0 - R 4 1 ∧
    F.val i x (mixed k 2) s = R 2 0 - R 1 0 * R 4 0 := ⟨rfl,rfl,rfl⟩

theorem mixed_legal (s : ℝ) (hs : s ∈ Ioo (T.left t x) (T.right t x)) (v : Fin 3) :
    (mixed k v).legal (F.C.sectionMap i) c.index (pack x s) := by
  have hn : bodyRate (F.C.sectionMap i) c.index (pack x s) ≠ 0 :=
    (F.basic_legal i T t x s hs).1 0
  fin_cases v <;> exact ⟨hn,hn,hn⟩

theorem mixed_step (s : ℝ) (hs : s ∈ Ioo (T.left t x) (T.right t x))
    (v : Fin 3) (a : ℕ) :
    HasDerivAt (F.val i x (jet (mixed k v) a))
      (F.val i x (jet (mixed k v) (a+1)) s * (F.arc i T t).v (x,s)) s :=
  F.jet_step i T t x s hs _ (mixed_legal F i T t x s hs v) a

private theorem mixed_listed (r : ℕ) (v : Fin 3) :
    ∃ m, (mixedAgenda k).table r m = mixed k v := by
  let p : (mixedAgenda k).Index r := (.inr v,0)
  refine ⟨Fintype.equivFin _ p,?_⟩
  rw [Agenda.table, Equiv.symm_apply_apply]
  rfl

/-- The roster also lists order zero. Comparing that entry before using
the higher jets gives an estimate relative to every point, even at zeros. -/
theorem mixed_relative {d₀ e₀ r : ℕ} {U : ℝ}
    (hd : F.MatchesDegree i d₀ e₀ ((mixedAgenda k).table r) T)
    (hU : ClockBounds.width d₀ e₀ ≤ U) (d : Bool) (n : ℕ) (a b H : ℝ)
    (hn : n < (F.arc i T t).stop d x)
    (ha : a ∈ Icc ((F.arc i T t).lo d n x) ((F.arc i T t).hi d n x))
    (hb : b ∈ Icc ((F.arc i T t).lo d n x) ((F.arc i T t).hi d n x))
    (hab : a < b) (hH : 0 < H) (hm : (F.arc i T t).mass x a b = H) :
    ∀ v : Fin 3, ∀ y ∈ Icc a b, ∀ l ≤ r, ∀ s ∈ Icc a b,
      |F.val i x (jet (mixed k v) l) s| ≤ (2*U/H)^l * (U * |F.val i x (mixed k v) y|) := by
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
  have legal := fun s hs => mixed_legal F i T t x s (sub hs) v
  obtain ⟨m,he⟩ := mixed_listed (k := k) r v
  have cmp := F.degree_bounds i T _ hd x t a b hab.le hL hR room.1 room.2 m (by
    intro s hs
    rw [he]
    exact F.jet_domain i T t x s (sub hs) _ (legal s hs) 0)
  rw [he] at cmp
  have bound (s : ℝ) (hs : s ∈ Icc a b) :
      |F.val i x (mixed k v) s| ≤ U * |F.val i x (mixed k v) y| :=
    (cmp s hs y hy).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))
  have prep := F.degree_prepared i T _ hd (mixed k v) r ((mixedAgenda k).extra_listed r v)
  intro l hl s hs
  refine (prep t d n x a b H _ hn ha hb hab hH hm legal bound l hl s hs).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ 2*D/H by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) hH.le) l)
      (mul_nonneg hu.le (abs_nonneg _))

end Gap

variable {k r B : ℕ} {K M U : ℝ} {b : Five k} {q : Fin 5 → ℝ}

/-- The reference point may be the assigned anchor. -/
def MixedJets (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base k) (r : ℕ) (U : ℝ) (e : ℕ) (I : Set ℝ) : Prop :=
  ∀ v : Fin 3, ∀ y ∈ I, ∀ l ≤ r, ∀ s ∈ I,
    |(A.F j).val h x (jet (mixed k v) l) s| ≤
      (2*U/2^e)^l * (U * |(A.F j).val h x (mixed k v) y|)

/-- Obtain the extra estimates on the very slot carrying the original
sampling certificate. This keeps the peeled-shell information until use. -/
theorem mixed_sample_gap (F : Family b K M r B U) (hZ : F.agenda = mixedAgenda k)
    (hk : 1 ≤ K) (i : F.Target) (x : Base k) (z u : Gp)
    (hu : ‖u‖ ≤ 1/2)
    (j : Fin 6) (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n+1))
    (d : Bool) (n e m : ℕ)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈
      (F.A i).owner (⟨j,h,.inr (t,d)⟩,some (n,some e))) :
    ∃ p w, Sampled F i x z j h t e m u p w ∧
      MixedJets (F.A i) j h x r U e (Icc (min p w) (max p w)) := by
  let A := F.A i
  let v := originalUpperAffineComp z u
  let arc := (A.F j).arc h (A.T j h) t
  have hv : v = path (A.F j) h x (v j) := owner_value _ _ x v ho.2.1
  have ht : arc.takes d x (v j) (some (n,some e)) := ho.2.2.2
  obtain ⟨s,hs,hi⟩ := owner_interval arc d n e x (v j) ht
  obtain ⟨p,w,hp,hw,hord,hm,hest⟩ := actual_slot A (F.data i) j h t d n s e ⟨x,hs⟩
  have hz := hi p w hp hw
  refine ⟨p,w,⟨hu,hv,hz,hm,hest,choose_nodes_ordered arc x p w _ e m hz hest.gap hm,?_⟩,?_⟩
  · intro a ha ha'
    have he : originalUpperAffineComp z u = path (A.F j) h x (a 0) := by rw [ha]; exact hv
    exact interval_certificate A j h t x a z u hk (hu.trans (by norm_num)) he hest.gap hm ha'
  · obtain ⟨d₀,e₀,hU,hd⟩ := (F.data i).2 j h
    rw [hZ] at hd
    have hlt : min p w < max p w := by
      split at hord
      · exact (min_le_right p w).trans_lt (hord.trans_le (le_max_left p w))
      · exact (min_le_left p w).trans_lt (hord.trans_le (le_max_right p w))
    exact mixed_relative (A.F j) h (A.T j h) t x hd hU d n _ _ _ hs.1
      ⟨le_min hp.1.1 hw.1.1,(min_le_left _ _).trans hp.1.2⟩
      ⟨hp.1.1.trans (le_max_left _ _),max_le hp.1.2 hw.1.2⟩ hlt (by positivity) hm

#print axioms mixed_values
#print axioms mixed_legal
#print axioms mixed_step
#print axioms mixed_relative
#print axioms mixed_sample_gap
end PaperII.DChart
