import PaperILean.ShortProjectionCapsFlow
import PaperILean.PolynomialSignPullbackDegree

open Set Filter MeasureTheory MvPolynomial
open scoped Topology

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic ParabolicCollar

/-- The fixed-format graph of the actual two branch fields, with physical
input and both actual field values in the original two-dimensional chart. -/
def fieldGraph (E : Set Plane) (d v : Plane → ℝ) : Set (Fin 4 → ℝ) :=
  {w | (w 0,w 1) ∈ E ∧ w 2=d (w 0,w 1) ∧ w 3=v (w 0,w 1)}

def horizontalSeed (z : ℝ) (s : ℝ) : Plane := (s,z)

theorem horizontal_seed_graph_format {E : Set Plane} {d v : Plane → ℝ}
    {s D : ℕ} (A : Finset (MvPolynomial (Fin 4) ℝ))
    (hc : A.card≤s) (hd : ∀ p∈A,p.totalDegree≤D)
    (hG : PolynomialSignDetermined A (fieldGraph E d v))
    {a b z : ℝ} (hseed : ∀ t∈Ioo a b, horizontalSeed z t ∈ E) :
    ∃ B : Finset (MvPolynomial (Unit ⊕ Fin 4) ℝ), B.card≤s+4 ∧
      (∀ p∈B,p.totalDegree≤max D 1) ∧
      PolynomialSignDetermined B (originalSeedGraph a b (horizontalSeed z) d v) := by
  classical
  let ι := Unit ⊕ Fin 4
  let q (i : Fin 4) : MvPolynomial ι ℝ := X (Sum.inr i)
  obtain ⟨B,hB,hBD,hBS⟩ := polynomial_preimage_bounded_sign_format A (fieldGraph E d v)
    s D 1 hc hd hG q (by intro i; simp [q])
  let t : MvPolynomial ι ℝ := X (Sum.inl ())
  let p₀ : MvPolynomial ι ℝ := t-C a
  let p₁ : MvPolynomial ι ℝ := C b-t
  let p₂ : MvPolynomial ι ℝ := q 0-t
  let p₃ : MvPolynomial ι ℝ := q 1-C z
  have d₀ : p₀.totalDegree≤1 := (MvPolynomial.totalDegree_sub ..).trans (by simp [p₀,t])
  have d₁ : p₁.totalDegree≤1 := (MvPolynomial.totalDegree_sub ..).trans (by simp [p₁,t])
  have d₂ : p₂.totalDegree≤1 := (MvPolynomial.totalDegree_sub ..).trans (by simp [p₂,q,t])
  have d₃ : p₃.totalDegree≤1 := (MvPolynomial.totalDegree_sub ..).trans (by simp [p₃,q])
  have hp (w : ι → ℝ) :
      w ∈ originalSeedGraph a b (horizontalSeed z) d v ↔
        (fun i => eval w (q i)) ∈ fieldGraph E d v ∧
          0<eval w p₀ ∧ 0<eval w p₁ ∧ eval w p₂=0 ∧ eval w p₃=0 := by
    simp only [originalSeedGraph,horizontalSeed,fieldGraph,mem_setOf_eq,mem_Ioo,p₀,p₁,p₂,p₃,q,t,
      map_sub,eval_X,eval_C, sub_pos,sub_eq_zero]
    constructor
    · rintro ⟨ht,he⟩
      have he₀ := congrFun he 0
      have he₁ := congrFun he 1
      have he₂ := congrFun he 2
      have he₃ := congrFun he 3
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at he₀ he₁ he₂ he₃
      refine ⟨?_,ht.1,ht.2,he₀,he₁⟩
      rw [he₀,he₁]
      exact ⟨hseed _ ht,he₂,he₃⟩
    · rintro ⟨hg,h₀,h₁,h₂,h₃⟩
      refine ⟨⟨h₀,h₁⟩,?_⟩
      rw [h₂,h₃] at hg
      funext i
      fin_cases i
      · exact h₂
      · exact h₃
      · exact hg.2.1
      · exact hg.2.2
  refine ⟨B∪{p₀,p₁,p₂,p₃},(Finset.card_union_le ..).trans (add_le_add hB ?_),?_,?_⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (Nat.add_le_add_right
        ((Finset.card_insert_le ..).trans (by simp)) _)) _)
  · intro p hp'
    rcases Finset.mem_union.mp hp' with hb|hb
    · exact (show p.totalDegree≤D by simpa only [Nat.mul_one] using hBD p hb).trans
        (le_max_left D 1)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl
    all_goals exact (by assumption : _ ≤ 1).trans (le_max_right _ _)
  · intro x y h
    rw [hp,hp]
    have hs := hBS x y fun p hp' => h p (Finset.mem_union_left _ hp')
    have h₀ := h p₀ (Finset.mem_union_right _ (by simp))
    have h₁ := h p₁ (Finset.mem_union_right _ (by simp))
    have h₂ := h p₂ (Finset.mem_union_right _ (by simp))
    have h₃ := h p₃ (Finset.mem_union_right _ (by simp))
    exact and_congr hs (and_congr h₀.2 (and_congr h₁.2 (and_congr h₂.1 h₃.1)))

/-- The cap is the actual parabolic collar of the horizontal unit-flux seed. -/
def capPatch (a b z w : ℝ) (d v : Plane → ℝ) : Set Coordinates :=
  collarMap (horizontalSeed z) d v '' fluxRectangle a b w

structure CollarCertificate {P m c a b z : ℝ}
    (s D N K : ℕ) (E : Set Plane) (d v : Plane → ℝ) (retained : Plane → Prop) where
  containment : ∀ x∈fluxRectangle a b (c*m),
    collarPoint (horizontalSeed z) d v x ∈ E ∧ retained (collarPoint (horizontalSeed z) d v x)
  measurableSet : MeasurableSet (capPatch a b z (c*m) d v)
  area_lower : (P^(4+K+N))⁻¹*m*(b-a) ≤ volume.real (capPatch a b z (c*m) d v)
  area_upper : volume.real (capPatch a b z (c*m) d v) ≤ P^(4+K+N)*m*(b-a)
  graph_format : ∃ B : Finset (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ), B.card≤s ∧
    (∀ p∈B,p.totalDegree≤D) ∧
    PolynomialSignDetermined B (originalCollarGraph a b (c*m) (horizontalSeed z) d v)

theorem horizontal_algebraic_collar
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (s D K : ℕ) :
    ∃ sOut DOut N : ℕ, ∀ {P m δ c M : ℝ}, 2≤P → 1≤m → 0≤δ →
      0<c → c≤1 → (P^K)⁻¹≤c → 4*m<M →
      ∀ (C Cf : ℕ), (P^C*δ)*m^3≤1/16 →
      ∀ (E : Set Plane) (d v : Plane → ℝ) (frame : Plane → Fin 6 → ℝ)
        (retained : Plane → Prop), (∀ p∈E, retained p) →
      ∀ {a b z : ℝ}, a≤b →
      (∀ t∈Ioo a b, CertifiedBox P δ M C Cf E d v frame (horizontalSeed z t)) →
      ∀ A : Finset (MvPolynomial (Fin 4) ℝ), A.card≤s →
        (∀ p∈A,p.totalDegree≤D) → PolynomialSignDetermined A (fieldGraph E d v) →
        Nonempty (CollarCertificate (P:=P) (m:=m) (c:=c) (a:=a) (b:=b) (z:=z)
          sOut DOut N K E d v retained) := by
  obtain ⟨sOut,DOut,N,h⟩ := parabolic_collars_local_boxes hQQE hCell hHardt hQE
    (s+4) (max D 1) K
  refine ⟨sOut,DOut,N,?_⟩
  intro P m δ c M hP hm hδ hc hc' hK hM C Cf hsm E d v frame retained hret a b z hab
    box A hA hAD hG
  have hseed (t : ℝ) (ht : t∈Ioo a b) : horizontalSeed z t∈E :=
    (box t ht).carrier_subset (box t ht).mem_carrier
  obtain ⟨B,hB,hBD,hBS⟩ := horizontal_seed_graph_format A hA hAD hG hseed
  let box' (t : ℝ) : Set Plane := if ht : t∈Ioo a b then (box t ht).carrier else ∅
  have hbox (t : ℝ) (ht : t∈Ioo a b) :
      IsOpen (box' t) ∧ box' t⊆E ∧ horizontalSeed z t∈box' t ∧ HasACBuffer (box' t) d (horizontalSeed z t) M ∧
      (∀ p∈box' t, ContDiffAt ℝ 1 d p ∧ DifferentiableAt ℝ v p ∧ fderiv ℝ d p (d p,1)=v p ∧
          |fderiv ℝ d p (1,0)|≤P^C*δ ∧ |fderiv ℝ v p (1,0)|≤P^C*δ ∧
          |fderiv ℝ v p (d p,1)|≤P^C*δ ∧ |v p|≤P^C) ∧
      HasDerivAt (fun t => (horizontalSeed z t).1) 1 t ∧
      HasDerivAt (fun t => (horizontalSeed z t).2) 0 t ∧ 1-d (horizontalSeed z t)*0=1 ∧ |(0:ℝ)|≤1 := by
    rw [show box' t=(box t ht).carrier by exact dif_pos ht]
    exact ⟨(box t ht).isOpen_carrier,(box t ht).carrier_subset,(box t ht).mem_carrier,
      (box t ht).buffer,(box t ht).small_rates,hasDerivAt_id t,hasDerivAt_const t z,by ring,by norm_num⟩
  have hresult := h hP hm hδ hc hc' hK hM C hsm E d v retained hret
    a b a b hab (horizontalSeed z) (horizontalSeed z) (fun _ => 1) (fun _ => 0)
    id continuous_id.continuousOn (bijOn_id _) (fun _ _ => rfl) box' hbox B hB hBD hBS
  refine ⟨⟨?_,hresult.2.2.1,hresult.2.2.2.1,hresult.2.2.2.2.1,hresult.2.2.2.2.2⟩⟩
  exact fun x hx => ⟨(hresult.1 x hx).1,(hresult.1 x hx).2.1⟩

end PaperI.ShortProjectionCaps
