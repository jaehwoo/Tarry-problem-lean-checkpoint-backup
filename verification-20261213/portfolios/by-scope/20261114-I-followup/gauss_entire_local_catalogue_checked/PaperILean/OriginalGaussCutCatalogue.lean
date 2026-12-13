import PaperILean.OriginalGaussCutTransportDefinable
import PaperILean.PlanarGraphRefinement

/-! The relevant lifted cut locus has an actual joint graph catalogue over
the coefficient parameters. Its witnesses are the real coordinates of a
nearby full-inner lift and its normalized disc. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussCutWitness (k : ℕ) :=
  (MonomialIndex k ⊕ Fin 6) ⊕ (Fin 2 ⊕ Fin 2)

abbrev OriginalGaussCutVariables (α : Type) := (α ⊕ Fin 2) ⊕ Fin 2

private def cutWitnessPack {α : Type} {k : ℕ}
    (x : (OriginalGaussCutVariables α ⊕ OriginalGaussCutWitness k) → ℝ)
    (η ρ : α) : OriginalGaussCutLocalInputs k → ℝ :=
  originalGaussCutLocalInput
    (fun i => x (.inr (.inl (.inl i))))
    (fun i => x (.inr (.inl (.inr i))))
    (fun i => x (.inr (.inr (.inl i))))
    (fun i => x (.inl (.inl (.inr i))))
    (fun i => x (.inl (.inr i)))
    (x (.inl (.inl (.inl η)))) (x (.inl (.inl (.inl ρ))))

private theorem cutWitnessPack_coordinates {α : Type} {k : ℕ} (η ρ : α) :
    ∃ q : OriginalGaussCutLocalInputs k →
      (OriginalGaussCutVariables α ⊕ OriginalGaussCutWitness k),
      ∀ x, cutWitnessPack x η ρ = x ∘ q := by
  refine ⟨Sum.elim
    (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl ∘ Sum.inr))
      (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inl ∘ Sum.inr))
        (Sum.inl ∘ Sum.inr)))
    (Sum.elim (fun _ => .inl (.inl (.inl η))) (fun _ => .inl (.inl (.inl ρ)))),?_⟩
  intro x
  ext i
  rcases i with ((i|i)|((i|i)|i))|(i|i) <;> rfl

def originalGaussJointRelevantCutRelation {α : Type} {k : ℕ} (n : ℕ) (ri η ρ : α)
    (cut : Set ((α ⊕ Fin 2) → ℝ)) (W : Set ((α ⊕ OriginalGaussCutWitness k) → ℝ)) :
    Set (OriginalGaussCutVariables α → ℝ) :=
  {q | q ∘ Sum.inl ∈ cut ∧
    ∃ w : OriginalGaussCutWitness k → ℝ,
      Sum.elim (q ∘ Sum.inl ∘ Sum.inl) w ∈ W ∧
      dist (w ∘ Sum.inr ∘ Sum.inl) (q ∘ Sum.inl ∘ Sum.inr) ≤ q (.inl (.inl ri))/4 ∧
      cutWitnessPack (Sum.elim q w) η ρ ∈ originalGaussCutLocalTransport k n}

theorem originalGaussJointRelevantCutRelation_definable {α : Type} [Finite α]
    {k n : ℕ} (ri η ρ : α)
    (cut : Set ((α ⊕ Fin 2) → ℝ)) (W : Set ((α ⊕ OriginalGaussCutWitness k) → ℝ))
    (hcut : (univ : Set ℝ).Definable Language.ring cut)
    (hW : (univ : Set ℝ).Definable Language.ring W) :
    (univ : Set ℝ).Definable Language.ring
      (originalGaussJointRelevantCutRelation n ri η ρ cut W) := by
  let T := OriginalGaussCutVariables α ⊕ OriginalGaussCutWitness k
  let iA : Fin 2 → T := fun j => .inr (.inr (.inl j))
  let iS : Fin 2 → T := fun j => .inl (.inl (.inr j))
  let iR : T := .inl (.inl (.inl ri))
  let rad : MvPolynomial T ℝ := MvPolynomial.C (1/4) * MvPolynomial.X iR
  let dis (j : Fin 2) : MvPolynomial T ℝ := MvPolynomial.X (iA j)-MvPolynomial.X (iS j)
  have hnear : (univ : Set ℝ).Definable Language.ring
      {x : T → ℝ | dist (x ∘ iA) (x ∘ iS) ≤ x iR/4} := by
    have H := realDefinable_finite_all
      (fun j => (realPolynomial_le_definable (dis j) rad).inter
        (realPolynomial_le_definable (-dis j) rad))
    convert H using 1
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,dis,rad,map_sub,map_neg,map_mul,
      MvPolynomial.eval_C,MvPolynomial.eval_X,Function.comp_apply]
    have he : (1/4:ℝ)*x iR=x iR/4 := by ring
    rw [he]
    constructor
    · intro h
      have hr : 0 ≤ x iR/4 := dist_nonneg.trans h
      have h' := (dist_pi_le_iff hr).mp h
      intro j
      have hh : |x (iA j)-x (iS j)| ≤ x iR/4 := by simpa only [Real.dist_eq] using h' j
      exact ⟨(abs_le.mp hh).2,by linarith only [(abs_le.mp hh).1]⟩
    · intro h
      have H j : |x (iA j)-x (iS j)| ≤ x iR/4 :=
        abs_le.mpr ⟨by linarith only [(h j).2],(h j).1⟩
      have hr : 0 ≤ x iR/4 := (abs_nonneg _).trans (H 0)
      exact (dist_pi_le_iff hr).mpr (fun j => by simpa only [Real.dist_eq] using H j)
  obtain ⟨ι,hι⟩ := cutWitnessPack_coordinates (k := k) η ρ
  have hP : (univ : Set ℝ).Definable Language.ring
      {x : T → ℝ | cutWitnessPack x η ρ ∈ originalGaussCutLocalTransport k n} := by
    simpa only [hι] using (originalGaussCutLocalTransport_definable k n).preimage_comp ι
  let j : α ⊕ OriginalGaussCutWitness k → T := Sum.elim
    (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  have hW' : (univ : Set ℝ).Definable Language.ring
      {x : T → ℝ | x ∘ j ∈ W} := hW.preimage_comp j
  refine (hcut.preimage_comp Sum.inl).inter ?_
  convert realDefinable_exists (hW'.inter (hnear.inter hP)) using 1
  ext x
  change (∃ w : OriginalGaussCutWitness k → ℝ, Sum.elim (x ∘ Sum.inl ∘ Sum.inl) w ∈ W ∧
    dist (w ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inl ∘ Sum.inr) ≤ x (.inl (.inl ri))/4 ∧
    cutWitnessPack (Sum.elim x w) η ρ ∈ originalGaussCutLocalTransport k n) ↔
      ∃ w : OriginalGaussCutWitness k → ℝ, (Sum.elim x w ∘ j ∈ W ∧
        dist (Sum.elim x w ∘ iA) (Sum.elim x w ∘ iS) ≤ Sum.elim x w iR/4 ∧
        cutWitnessPack (Sum.elim x w) η ρ ∈ originalGaussCutLocalTransport k n)
  have hj (w : OriginalGaussCutWitness k → ℝ) :
      Sum.elim x w ∘ j = Sum.elim (x ∘ Sum.inl ∘ Sum.inl) w := by
    ext i
    cases i <;> rfl
  simp only [hj,iA,iS,iR,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

theorem originalGaussJointRelevantCutRelation_exact {α : Type} {k m : ℕ}
    (ri η ρ : α) (cut : Set ((α ⊕ Fin 2) → ℝ))
    (W : Set ((α ⊕ OriginalGaussCutWitness k) → ℝ)) (p : α → ℝ)
    (F : CoefficientSpace k) (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (hR : 0 < p η) (hρ : 0 ≤ p ρ) (hr : 0 < p ri)
    (hball : 5 * p ri ≤ p η)
    (hWitness : ∀ a w, inner a w ↔ ∃ J g,
      Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ W)
    (hLocal : ∀ (J : CoefficientSpace k) (g : Fin 6 → ℝ) (a w : OriginalGaussPlane),
      Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ W →
      ∃ b : OriginalGaussPlane → OriginalGaussPlane,
        OriginalGaussRetainedBall F (m-1) outer a w (p η)
          (fun s => originalGaussRootTransport g (s-a) (b (s-a))) ∧
        (∀ q ∈ ball (0 : OriginalGaussPlane) (p η),
          b q ∈ closedBall 0 (p ρ) ∧ originalGaussParameterEquations J (m-1) (q,b q)=0 ∧
            ∀ v ∈ closedBall (0 : OriginalGaussPlane) (p ρ),
              originalGaussParameterEquations J (m-1) (q,v)=0 → v=b q)) :
    ∀ s v, v ∈ projectionFiber (originalGaussJointRelevantCutRelation (m-1) ri η ρ cut W)
      (Sum.elim p s) ↔ originalGaussRelevantCutLift F (m-1) inner outer
        (projectionFiber cut p) (p ri) s v := by
  intro s v
  have sat (a : OriginalGaussPlane) (hne : dist a s ≤ p ri/4) : s-a ∈ ball 0 (p η) := by
    rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm s a]
    linarith only [hne,hball,hr]
  have sub (a : OriginalGaussPlane) : ball a (5*p ri) ⊆ ball a (p η) :=
    ball_subset_ball hball
  change (s ∈ projectionFiber cut p ∧ _) ↔ _
  constructor
  · rintro ⟨hs,b,hw,hnear,ht⟩
    let J : CoefficientSpace k := b ∘ Sum.inl ∘ Sum.inl
    let g : Fin 6 → ℝ := b ∘ Sum.inl ∘ Sum.inr
    let a : OriginalGaussPlane := b ∘ Sum.inr ∘ Sum.inl
    let w : OriginalGaussPlane := b ∘ Sum.inr ∘ Sum.inr
    have he : Sum.elim (Sum.elim J g) (Sum.elim a w) = b := by
      ext i
      rcases i with (i|i)|(i|i) <;> rfl
    have hw' : Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ W := by
      rw [he]
      exact hw
    obtain ⟨f,hf,hrules⟩ := hLocal J g a w hw'
    have hain := (hWitness a w).mpr ⟨J,g,hw'⟩
    have ht' : originalGaussCutLocalInput J g a s v (p η) (p ρ) ∈
        originalGaussCutLocalTransport k (m-1) := ht
    have hfs := hrules (s-a) (sat a hnear)
    have heq := (originalGaussCutLocalTransport_eq_continued_root J g a s v _ _ hR hρ f
      (sat a hnear) hfs.1 hfs.2.1 hfs.2.2).mp ht'
    let b₀ := fun q => originalGaussRootTransport g (q-a) (f (q-a))
    exact ⟨hs,a,w,hain,hnear,b₀,⟨hf.1,hf.2.1.mono (sub a),fun q hq => hf.2.2 q (sub a hq)⟩,
      heq.symm⟩
  · rintro ⟨hs,a,w,hai,hnear,b,hb,hbs⟩
    obtain ⟨J,g,hw⟩ := (hWitness a w).mp hai
    obtain ⟨f,hf,hrules⟩ := hLocal J g a w hw
    let f₀ := fun q => originalGaussRootTransport g (q-a) (f (q-a))
    have heq := originalGauss_regular_sections_eqOn F (m-1) (convex_ball a (5*p ri)).isPreconnected
      (hf.2.1.mono (sub a)) hb.2.1
      (fun q hq => (hf.2.2 q (sub a hq)).1) (fun q hq => (hb.2.2 q hq).1)
      (mem_ball_self (by positivity : 0 < 5*p ri)) (hf.1.trans hb.1.symm)
    have hsp : s ∈ ball a (5*p ri) := by
      rw [mem_ball,dist_comm s a]
      linarith only [hr,hnear]
    have hfs := hrules (s-a) (sat a hnear)
    have hcut := (originalGaussCutLocalTransport_eq_continued_root J g a s v _ _ hR hρ f
      (sat a hnear) hfs.1 hfs.2.1 hfs.2.2).mpr (hbs.symm.trans (heq hsp).symm)
    exact ⟨hs,Sum.elim (Sum.elim J g) (Sum.elim a w),hw,hnear,hcut⟩

/-- One joint continuous finite catalogue for the actual relevant cut
lifts. The finite fibers come from the previously published root
bound on the original polynomial system. -/
theorem published_originalGauss_joint_cut_graph_catalogue {α : Type} [Finite α]
    {k m : ℕ} (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (ri η ρ : α)
    (cut : Set ((α ⊕ Fin 2) → ℝ)) (W : Set ((α ⊕ OriginalGaussCutWitness k) → ℝ))
    (hcut : HasPolynomialSignDescription cut) (hW : HasPolynomialSignDescription W)
    (hfinite : ∀ p ∈ cut,
      (projectionFiber (originalGaussJointRelevantCutRelation (m-1) ri η ρ cut W) p).Finite) :
    ∃ C : CylindricalFiniteGraphCover 2 cut
      (originalGaussJointRelevantCutRelation (m-1) ri η ρ cut W),
      Nonempty (PlanarGraphRefinement C) := by
  have hS := originalGaussJointRelevantCutRelation_definable (n := m-1) ri η ρ cut W
    (hasPolynomialSignDescription_definable hcut) (hasPolynomialSignDescription_definable hW)
  obtain ⟨C⟩ := published_cylindrical_finite_graph_cover hCAD hQE 2 cut _ hcut
    (hQE.finite_sign_description _ hS) hfinite
  exact ⟨C,published_planar_graph_refinement hCAD hQE C⟩

end PaperI
