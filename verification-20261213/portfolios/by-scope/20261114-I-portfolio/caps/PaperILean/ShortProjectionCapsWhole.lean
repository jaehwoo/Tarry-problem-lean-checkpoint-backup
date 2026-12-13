import PaperILean.ShortProjectionCaps
import PaperILean.PriorityAssignment
import PaperILean.PolynomialFiberFormat

open Set Filter MeasureTheory MvPolynomial FirstOrder
open scoped Topology Matrix.L2OpNorm

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem measurable_height_endpoints
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {ρ : Type} [Fintype ρ] (G : Set ((ρ ⊕ Fin 2) → ℝ)) (hG : HasPolynomialSignDescription G)
    (hbound : ∀ a : projectionDomain G, ∃ R, ∀ p∈planeFiber G a.val, |p.2|≤R) :
    Measurable (fun a : projectionDomain G => sInf (heights (planeFiber G a.val))) ∧
    Measurable (fun a : projectionDomain G => sSup (heights (planeFiber G a.val))) := by
  obtain ⟨g,hg,hm,hd⟩ := exists_borel_dense_corridor_points hQE hHardt G hG
  exact endpoints_measurable (fun a : projectionDomain G => planeFiber G a.val) (fun _ p => p.2)
    (fun _ => continuous_snd.continuousOn) g hm hd (fun n => measurable_snd.comp (hg n))
    (fun a => (bounded_heights (hbound a).choose_spec).1)
    (fun a => (bounded_heights (hbound a).choose_spec).2)

private theorem measurable_assignment_label {ι α : Type*} [MeasurableSpace α]
    (labels : α → Finset ι)
    (hlabels : ∀ i, MeasurableSet {a | i∈labels a}) (tag : α → ℝ × ℝ × ℝ × ℝ × ℝ)
    (htag : Measurable tag) (i : ι) :
    ∃ assign : α → Unit ⊕ (ℝ × ℝ × ℝ × ℝ × ℝ), Measurable assign ∧
      (∀ a, i∈labels a → assign a=Sum.inr (tag a)) ∧ (∀ a, i∉labels a → assign a=Sum.inl ()) := by
  classical
  let f (a : α) := if i∈labels a then Sum.inr (tag a) else Sum.inl ()
  refine ⟨f,?_,fun a h => if_pos h,fun a h => if_neg h⟩
  exact Measurable.piecewise (hlabels i) (measurable_inr.comp htag) measurable_const

/-- The previous common assignment uses the original label, branch eligibility
and fixed corridor ordering. The normalized representative is measurable by
I770 on its chosen branch. This derives the exact Borel membership used by
the cap theorem from the selected representative and the corridor graph. -/
theorem original_corridor_label_membership_borel
    {ρ ι κ : Type*} [Fintype ρ] [DecidableEq ι] [Countable κ]
    (original : Finset ι) (C : κ → Set ((ρ ⊕ Fin 2) → ℝ))
    (hC : ∀ j, HasPolynomialSignDescription (C j))
    (a : κ) (rank : κ → ℕ)
    (rep : projectionDomain (C a) → ι → Plane) (hrep : ∀ i, Measurable (fun p => rep p i))
    (branch : projectionDomain (C a) → ι → κ → Prop)
    (hbranch : ∀ i j, MeasurableSet {p | branch p i j}) :
    ∀ i, MeasurableSet {p | i∈original ∧ FirstEligible rank
      (fun p i j => branch p i j ∧ rep p i∈planeFiber (C j) p.val) p i a} := by
  have hcell (i : ι) (j : κ) :
      MeasurableSet {p : projectionDomain (C a) | rep p i∈planeFiber (C j) p.val} := by
    have hc : MeasurableSet (C j) := by
      simpa only [← BorelSpace.measurable_eq] using hasPolynomialSignDescription_borel (hC j)
    have hm : Measurable (fun p : projectionDomain (C a) =>
        Sum.elim p.val (planarCoordinates (rep p i))) := continuous_sumElim_coordinates.measurable.comp
      (measurable_subtype_coe.prodMk (planarCoordinates_continuous.measurable.comp (hrep i)))
    exact hm hc
  intro i
  by_cases hi : i∈original
  · simp only [hi,true_and]
    exact measurableSet_firstEligible rank _ (fun i j => (hbranch i j).inter (hcell i j)) i a
  · simp [hi,MeasurableSet.empty]

def jointFieldGraph {ρ : Type*} (E : Set ((ρ ⊕ Fin 2) → ℝ))
    (d v : (ρ → ℝ) → Plane → ℝ) : Set ((ρ ⊕ Fin 4) → ℝ) :=
  {w | w ∘ Sum.inr ∈ fieldGraph (planeFiber E (w ∘ Sum.inl))
    (d (w ∘ Sum.inl)) (v (w ∘ Sum.inl))}

/-- The same two actual root-derived fields are used at every specialization.
Sign budgets do not increase after the coefficient vector is fixed. -/
theorem specialize_actual_field_graph
    {ρ : Type*} {E : Set ((ρ ⊕ Fin 2) → ℝ)} {d v : (ρ → ℝ) → Plane → ℝ}
    (B : Finset (MvPolynomial (ρ ⊕ Fin 4) ℝ)) {s D : ℕ}
    (hc : B.card≤s) (hd : ∀ p∈B,p.totalDegree≤D)
    (hB : PolynomialSignDetermined B (jointFieldGraph E d v)) (p : ρ → ℝ) :
    ∃ B' : Finset (MvPolynomial (Fin 4) ℝ), B'.card≤s ∧
      (∀ q∈B',q.totalDegree≤D) ∧ PolynomialSignDetermined B' (fieldGraph (planeFiber E p) (d p) (v p)) := by
  have he : projectionFiber (jointFieldGraph E d v) p = fieldGraph (planeFiber E p) (d p) (v p) := by
    ext w
    rfl
  rw [← he]
  exact projectionFiber_has_bounded_sign_format p B _ s D hc hd hB

/-- The original physical center is c₀ + Dℓ (x,y,z). The fixed RQ bin
bounds the inverse diagonal entries. The outer physical window therefore
bounds both planar coordinates without a compactness assumption on E. -/
theorem physical_center_bounds_outer {E : Set Plane} (normal : Plane → ℝ)
    (c₀ Dℓ : Fin 3 → ℝ) {T U : ℝ}
    (hU : 0≤U)
    (hnz : ∀ i, Dℓ i ≠ 0) (hinv : ∀ i, |(Dℓ i)⁻¹|≤U)
    (hcenter : ∀ p∈E, ∀ i, |c₀ i+Dℓ i * (![normal p,p.1,p.2] : Fin 3 → ℝ) i|≤T) :
    ∃ R, ∀ p∈E, |p.1|≤R ∧ |p.2|≤R := by
  let R := U*(T+max |c₀ 1| |c₀ 2|)
  refine ⟨R,fun p hp => ?_⟩
  let x : Fin 3 → ℝ := ![normal p,p.1,p.2]
  have hbound (i : Fin 3) (hi : |c₀ i|≤max |c₀ 1| |c₀ 2|) : |x i|≤R := by
    have hx : x i=(Dℓ i)⁻¹*((c₀ i+Dℓ i*x i)-c₀ i) := by
      rw [show c₀ i+Dℓ i*x i-c₀ i=Dℓ i*x i by ring,←mul_assoc, inv_mul_cancel₀ (hnz i),one_mul]
    rw [hx,abs_mul]
    have hn' : |c₀ i+Dℓ i*x i-c₀ i|≤T+max |c₀ 1| |c₀ 2| :=
      (abs_sub _ _).trans (add_le_add (hcenter p hp i) hi)
    exact mul_le_mul (hinv i) hn' (abs_nonneg _) hU
  exact ⟨by simpa [x] using hbound 1 (le_max_left _ _),
    by simpa [x] using hbound 2 (le_max_right _ _)⟩

def capTag (m : ℝ) (Ω : Set Plane) (F : Plane → ℝ → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let I := project Ω F '' Ω
  (midheight Ω,leftEnd I m,rightEnd I m,capLength I m,capWidth m)

structure CorridorCapAssignment {ρ ι : Type*} [DecidableEq ι]
    (P m τ Λ : ℝ) (K k Cf H sOut DOut N : ℕ)
    (E G : Set ((ρ ⊕ Fin 2) → ℝ))
    (d v : (ρ → ℝ) → Plane → ℝ) (retained : (ρ → ℝ) → Plane → Prop)
    (labels : projectionDomain G → Finset ι) (rep : projectionDomain G → ι → Plane) : Prop where
  common : ∃ F : projectionDomain G → Plane → ℝ → ℝ,
    (∀ a, PhaseCap P m τ Λ K k Cf H sOut DOut N
      (planeFiber E a.val) (planeFiber G a.val) (d a.val) (v a.val) (retained a.val)
      (F a) (labels a) (rep a)) ∧
    Measurable (fun a => capTag m (planeFiber G a.val) (F a)) ∧
    ∀ i, ∃ assign : projectionDomain G → Unit ⊕ (ℝ × ℝ × ℝ × ℝ × ℝ),
      Measurable assign ∧ (∀ a, i∈labels a → assign a=Sum.inr (capTag m (planeFiber G a.val) (F a))) ∧
        (∀ a, i∉labels a → assign a=Sum.inl ())

/-- Paper I I1045–1053. The same physical coefficient cut and corridor index
are fixed throughout. The path, projected interval, padded seed, collar and
indexed label count are derived from the actual regular branch. Given the
existing Borel corridor labels, their cap assignment uses this one common
tag with no choice depending on an anchor index. -/
theorem short_projection_caps
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (s D K : ℕ) :
    ∃ sOut DOut N : ℕ,
      ∀ {ρ ι : Type} [Fintype ρ] [DecidableEq ι]
        {P m τ M δ Λ : ℝ} {C Cf H k : ℕ},
      2≤P → 1≤m → 0<τ → τ≤m → (P^K)⁻¹*m≤τ → τ+6*m+1<M → 0≤δ →
      (P^C*δ)*(2*m)≤Real.log 2 → (P^C*δ)*m^3≤1/16 →
      ∀ (E G : Set ((ρ ⊕ Fin 2) → ℝ)), HasPolynomialSignDescription E →
        HasPolynomialSignDescription G →
      ∀ (d v : (ρ → ℝ) → Plane → ℝ),
      (univ : Set ℝ).Definable Language.ring
        (selectedFunctionGraph E (fun x => fun _ : Unit =>
          d (x ∘ Sum.inl) (planarPoint (x ∘ Sum.inr)))) →
      (∀ a, IsOpen (planeFiber E a)) →
      (∀ a p, p∈planeFiber E a → ContDiffAt ℝ 1 (d a) p) →
      ∀ (A : (ρ → ℝ) → Set Plane) (frame : (ρ → ℝ) → Plane → Fin 6 → ℝ)
        (retained : (ρ → ℝ) → Plane → Prop),
      (∀ a p, p∈planeFiber E a → retained a p) →
      (∀ a : projectionDomain G, ∃ R, ∀ p∈planeFiber E a.val, |p.1|≤R ∧ |p.2|≤R) →
      (∀ a : projectionDomain G, ∀ p∈A a.val,
        CertifiedBox P δ M C Cf (planeFiber E a.val) (d a.val) (v a.val) (frame a.val) p) →
      (∀ a : projectionDomain G, planeFiber G a.val ⊆ A a.val) →
      (∀ a : projectionDomain G, IsConnected (planeFiber G a.val)) →
      (∀ a : projectionDomain G, heightSpan (planeFiber G a.val)<τ) →
      (∀ a : projectionDomain G,
        ∃ B : Finset (MvPolynomial (Fin 4) ℝ), B.card≤s ∧
          (∀ p∈B,p.totalDegree≤D) ∧
          PolynomialSignDetermined B (fieldGraph (planeFiber E a.val) (d a.val) (v a.val))) →
      ∀ (labels : projectionDomain G → Finset ι)
        (rep : projectionDomain G → ι → Plane) (orig : ι → AffineMatrix)
        (r : projectionDomain G → ι → AffineMatrix),
      (∀ i, MeasurableSet {a | i∈labels a}) →
      (∀ a i, i∈labels a → rep a i∈planeFiber G a.val) →
      (∀ a i, i∈labels a → IsUnit (orig i).det ∧ IsUnit (r a i).det) →
      (∀ a i, i∈labels a → ‖r a i‖≤P^H ∧ ‖(r a i)⁻¹‖≤P^H) →
      (∀ a i, i∈labels a → originalAffineHomogeneousMatrix (frame a.val (rep a i)) = orig i * r a i) →
      (∀ a, OriginalPacking (labels a) orig Λ k) →
      CorridorCapAssignment P m τ Λ K k Cf H sOut DOut N E G d v retained labels rep := by
  obtain ⟨sOut,DOut,N,hphase⟩ := phase_cap hQQE hCell hHardt hQE s D K
  refine ⟨sOut,DOut,N,?_⟩
  intro ρ ι _ _ P m τ M δ Λ C Cf H k hP hm hτ hτm hcτ hM hδ hsmall hsmall₃ E G hE hG d v
    hgraph hEopen hregular A frame retained hret hbounded box hsub hconn hspan hfmt labels rep orig r
    hlabels hrep hunit hright hnormalized hpack
  let Ω (a : projectionDomain G) := planeFiber G a.val
  have hboxmem (a : projectionDomain G) (p : Plane) (hp : p∈Ω a) : p∈planeFiber E a.val :=
    (box a p (hsub a hp)).carrier_subset (box a p (hsub a hp)).mem_carrier
  have hT : 0≤2*m := by linarith
  obtain ⟨S,hS,Y,hY,hYsol,hYmem⟩ :=
    exists_measurable_semialgebraic_branch_flow hQE hHardt E hE d hgraph hEopen hregular hT
  have hIn (a : projectionDomain G) (p : Plane) (hp : p∈Ω a) : (a.val,p)∈S := by
    let B := box a p (hsub a hp)
    obtain ⟨y,hy₀,hy,_⟩ := B.signed_trajectory hP hm hδ hsmall
      B.mem_carrier (by linarith) B.buffer
    exact hYmem (a.val,p) y hy₀ (solution_mono B.carrier_subset hy)
  let use (x : {z : projectionDomain G × Plane | z.2 ∈ Ω z.1}) : S :=
    ⟨(x.val.1.val,x.val.2),hIn _ _ x.property⟩
  have huse : Measurable use :=
    (((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).comp
      measurable_subtype_coe).subtype_mk
  classical
  let F (a : projectionDomain G) (p : Plane) (t : ℝ) : ℝ :=
    if hp : p∈Ω a then Y (use ⟨(a,p),hp⟩,t) else 0
  have hF (a : projectionDomain G) (p : Plane) (hp : p∈Ω a) :
      F a p = fun t => Y (use ⟨(a,p),hp⟩,t) := by
    funext t
    exact dif_pos hp
  have hsol (a : projectionDomain G) (p : Plane) (hp : p∈Ω a) :
      F a p 0=p.1 ∧ DirectedSolution (planeFiber E a.val) (d a.val) p.2 1 (-(2*m)) (2*m) (F a p) := by
    rw [hF a p hp]
    exact hYsol (use ⟨(a,p),hp⟩)
  have hcases (a : projectionDomain G) : PhaseCap P m τ Λ K k Cf H sOut DOut N
      (planeFiber E a.val) (Ω a) (d a.val) (v a.val) (retained a.val) (F a) (labels a) (rep a) := by
    obtain ⟨B,hBc,hBd,hBf⟩ := hfmt a
    exact hphase hP hm hτ hτm hcτ hM hδ hsmall hsmall₃ (hret a.val) (hregular a.val) (hbounded a)
      (box a) (hsub a) (hconn a) (hspan a) (hsol a) hBc hBd hBf
      (labels a) (rep a) orig (r a) (hrep a) (hunit a) (hright a) (hnormalized a) (hpack a)
  have hHbound (a : projectionDomain G) : ∃ R, ∀ p∈Ω a, |p.2|≤R := by
    obtain ⟨R,hR⟩ := hbounded a
    exact ⟨R,fun p hp => (hR p (hboxmem a p hp)).2⟩
  obtain ⟨hzlo,hzhi⟩ := measurable_height_endpoints hQE hHardt G hG hHbound
  have hzmid : Measurable (fun a => midheight (Ω a)) := (hzlo.add hzhi).div_const _
  have ht : Measurable (fun x : {z : projectionDomain G × Plane | z.2∈Ω z.1} =>
      midheight (Ω x.val.1)-x.val.2.2) :=
    (hzmid.comp (measurable_fst.comp measurable_subtype_coe)).sub
      (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  let proj (a : projectionDomain G) := project (Ω a) (F a)
  have hproj : Measurable (fun x : {z : projectionDomain G × Plane | z.2∈Ω z.1} =>
      proj x.val.1 x.val.2) := by
    have heq (x : {z : projectionDomain G × Plane | z.2∈Ω z.1}) :
        proj x.val.1 x.val.2 = Y (use x, midheight (Ω x.val.1)-x.val.2.2) := by
      unfold proj project
      rw [hF _ _ x.property]
    have he : (fun x : {z : projectionDomain G × Plane | z.2∈Ω z.1} => proj x.val.1 x.val.2) =
        Y ∘ fun x => (use x, midheight (Ω x.val.1)-x.val.2.2) := funext heq
    rw [he]
    exact hY.comp (huse.prodMk ht)
  have hProjBound (a : projectionDomain G) :
      BddBelow (proj a '' Ω a) ∧ BddAbove (proj a '' Ω a) := by
    obtain ⟨R,hR⟩ := hbounded a
    have hAbs (x : ℝ) (hx : x∈proj a '' Ω a) : |x|≤R := by
      obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨hTime,_,hpath⟩ := (hcases a).time p hp
      have hW : midheight (Ω a)-p.2∈window τ := abs_le.mp (hTime.le.trans (by linarith))
      exact (hR _ (hpath _ hW).1).1
    exact ⟨⟨-R,fun x hx => (abs_le.mp (hAbs x hx)).1⟩,⟨R,fun x hx => (abs_le.mp (hAbs x hx)).2⟩⟩
  obtain ⟨g,hg,hgmem,hgdense⟩ := exists_borel_dense_corridor_points hQE hHardt G hG
  have hprojcont (a : projectionDomain G) : ContinuousOn (proj a) (Ω a) := (hcases a).projection.1
  obtain ⟨hlo,hhi⟩ := endpoints_measurable_of_joint Ω proj hproj hprojcont g hg hgmem hgdense
    (fun a => (hProjBound a).1) (fun a => (hProjBound a).2)
  have hleft : Measurable (fun a => leftEnd (proj a '' Ω a) m) := hlo.sub_const _
  have hright' : Measurable (fun a => rightEnd (proj a '' Ω a) m) := hhi.add_const _
  have hlength : Measurable (fun a => capLength (proj a '' Ω a) m) :=
    roundedDyadicScale_measurable.comp (hright'.sub hleft)
  have htag : Measurable (fun a =>
      (midheight (Ω a),leftEnd (proj a '' Ω a) m,rightEnd (proj a '' Ω a) m,
        capLength (proj a '' Ω a) m,capWidth m)) :=
    hzmid.prodMk (hleft.prodMk (hright'.prodMk (hlength.prodMk measurable_const)))
  refine ⟨F,hcases,htag,?_⟩
  exact measurable_assignment_label labels hlabels _ htag

/-- Source form of I1045–1053. A corridor inherits its actual normalized
representatives and fixed first-eligible branch rule from the existing
common cells. Borel membership is derived for every original index. The
joint graph `jointFieldGraph` uses the same actual `d` and `v = Zd` as the
certified model-box data. Scale and outer-window inputs are those of the
original fixed RQ bin and the cutoff chosen at I959. -/
theorem original_short_projection_caps
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (s D K : ℕ) :
    ∃ sOut DOut N : ℕ,
      ∀ {ρ ι κ : Type} [Fintype ρ] [DecidableEq ι] [Countable κ]
        {P m τ M δ Λ : ℝ} {C Cf H k : ℕ},
      2≤P → 1≤m → 0<τ → τ≤m → (P^K)⁻¹*m≤τ → τ+6*m+1<M → 0≤δ →
      (P^C*δ)*(2*m)≤Real.log 2 → (P^C*δ)*m^3≤1/16 →
      ∀ (E : Set ((ρ ⊕ Fin 2) → ℝ)) (corridors : κ → Set ((ρ ⊕ Fin 2) → ℝ))
        (i₀ : κ) (rank : κ → ℕ),
      HasPolynomialSignDescription E → (∀ i, HasPolynomialSignDescription (corridors i)) →
      ∀ (normal d v : (ρ → ℝ) → Plane → ℝ),
      (univ : Set ℝ).Definable Language.ring
        (selectedFunctionGraph E (fun x => fun _ : Unit =>
          d (x ∘ Sum.inl) (planarPoint (x ∘ Sum.inr)))) →
      (∀ a, IsOpen (planeFiber E a)) →
      (∀ a p, p∈planeFiber E a → ContDiffAt ℝ 1 (d a) p) →
      ∀ (A : (ρ → ℝ) → Set Plane) (frame : (ρ → ℝ) → Plane → Fin 6 → ℝ)
        (retained : (ρ → ℝ) → Plane → Prop),
      (∀ a p, p∈planeFiber E a → retained a p) →
      ∀ (c₀ Dℓ : Fin 3 → ℝ) (T U : ℝ), 0≤U →
      (∀ i, Dℓ i ≠ 0) → (∀ i, |(Dℓ i)⁻¹|≤U) →
      (∀ a p, p∈planeFiber E a → ∀ i, |c₀ i+Dℓ i * (![normal a p,p.1,p.2] : Fin 3 → ℝ) i|≤T) →
      let G := corridors i₀
      (∀ a : projectionDomain G, ∀ p∈A a.val,
        CertifiedBox P δ M C Cf (planeFiber E a.val) (d a.val) (v a.val) (frame a.val) p) →
      (∀ a : projectionDomain G, planeFiber G a.val ⊆ A a.val) →
      (∀ a : projectionDomain G, IsConnected (planeFiber G a.val)) →
      (∀ a : projectionDomain G, heightSpan (planeFiber G a.val)<τ) →
      ∀ B : Finset (MvPolynomial (ρ ⊕ Fin 4) ℝ), B.card≤s →
        (∀ p∈B,p.totalDegree≤D) → PolynomialSignDetermined B (jointFieldGraph E d v) →
      ∀ (original : Finset ι) (rep : projectionDomain G → ι → Plane) (orig : ι → AffineMatrix)
        (r : projectionDomain G → ι → AffineMatrix)
        (branch : projectionDomain G → ι → κ → Prop),
      (∀ i, Measurable (fun p => rep p i)) →
      (∀ i j, MeasurableSet {p | branch p i j}) →
      let labels (a : projectionDomain G) := @Finset.filter ι
        (fun i => FirstEligible rank (fun p i j => branch p i j ∧
          rep p i∈planeFiber (corridors j) p.val) a i i₀) (Classical.decPred _) original
      (∀ a i, i∈labels a → IsUnit (orig i).det ∧ IsUnit (r a i).det) →
      (∀ a i, i∈labels a → ‖r a i‖≤P^H ∧ ‖(r a i)⁻¹‖≤P^H) →
      (∀ a i, i∈labels a → originalAffineHomogeneousMatrix (frame a.val (rep a i)) = orig i * r a i) →
      OriginalPacking original orig Λ k →
      CorridorCapAssignment P m τ Λ K k Cf H sOut DOut N E G d v retained labels rep := by
  obtain ⟨sOut,DOut,N,h⟩ := short_projection_caps hQQE hCell hHardt hQE s D K
  refine ⟨sOut,DOut,N,?_⟩
  intro ρ ι κ _ _ _ P m τ M δ Λ C Cf H k hP hm hτ hτm hcτ hM hδ hsmall hsmall₃ E corridors
    i₀ rank hE hcorr normal d v hgraph hEopen hregular A frame retained hret
    c₀ Dℓ T U hU hDℓ hInv hcenter
  dsimp only
  intro box hsub hconn hspan B hB hBD hBgraph original rep orig r branch hrep hbranch
  let labels (a : projectionDomain (corridors i₀)) := @Finset.filter ι
    (fun i => FirstEligible rank (fun p i j => branch p i j ∧
      rep p i∈planeFiber (corridors j) p.val) a i i₀) (Classical.decPred _) original
  change (∀ a i, i∈labels a → _) → (∀ a i, i∈labels a → _) → (∀ a i, i∈labels a → _) →
    OriginalPacking original orig Λ k → CorridorCapAssignment
      P m τ Λ K k Cf H sOut DOut N E (corridors i₀) d v retained labels rep
  intro hunit hright hnormalized hpack
  classical
  have hlabels (i : ι) : MeasurableSet {p | i∈labels p} := by
    simpa only [labels,Finset.mem_filter] using
      original_corridor_label_membership_borel original corridors hcorr i₀ rank rep hrep branch hbranch i
  have hsubset (p : projectionDomain (corridors i₀)) : labels p⊆original :=
    Finset.filter_subset _ _
  have hmember (p : projectionDomain (corridors i₀)) (i : ι) (hi : i∈labels p) :
      rep p i∈planeFiber (corridors i₀) p.val :=
    (Finset.mem_filter.mp hi).2.1.2
  have hpack' (p : projectionDomain (corridors i₀)) : OriginalPacking (labels p) orig Λ k := by
    refine ⟨hpack.nonnegative,fun i hi R hR => ?_⟩
    have hsub' := Finset.filter_subset_filter
      (fun j => matrixRelativeNorm (orig i) (orig j) ≤ R ∧ matrixRelativeNorm (orig j) (orig i) ≤ R)
      (hsubset p)
    exact (show ((labels p).filter (fun j => matrixRelativeNorm (orig i) (orig j)≤R ∧
      matrixRelativeNorm (orig j) (orig i)≤R)).card ≤
      (original.filter fun j => matrixRelativeNorm (orig i) (orig j)≤R ∧
        matrixRelativeNorm (orig j) (orig i)≤R).card from Finset.card_le_card hsub' |>.trans le_rfl)
        |> fun hb => (by exact_mod_cast hb : (_:ℝ)≤_).trans (hpack.count i (hsubset p hi) R hR)
  exact h hP hm hτ hτm hcτ hM hδ hsmall hsmall₃ E (corridors i₀) hE (hcorr i₀)
    d v hgraph hEopen hregular A frame retained hret
    (fun a => physical_center_bounds_outer (normal a.val) c₀ Dℓ hU hDℓ hInv (hcenter a.val))
    box hsub hconn hspan (fun a => specialize_actual_field_graph B hB hBD hBgraph a.val)
    labels rep orig r hlabels hmember hunit hright hnormalized hpack'

end PaperI.ShortProjectionCaps
