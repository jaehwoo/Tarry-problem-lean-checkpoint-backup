import PaperILean.CharacteristicJets
import PaperILean.GoodStripFormat

noncomputable section

namespace PaperI.Characteristic

open Set FirstOrder BoundedCharacteristic GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A signed derivative superlevel, with both time endpoints, threshold and
sign in the external coefficient block. -/
def signedJetPlane {α : Type} (G : Set (α ⊕ Fin 3 → ℝ)) :
    Set ((α ⊕ Fin 4) ⊕ Fin 2 → ℝ) :=
  {v | v (Sum.inr 1) ∈ Ioo (v (Sum.inl (Sum.inr 0))) (v (Sum.inl (Sum.inr 1))) ∧
    ∃ z : Unit → ℝ,
      Sum.elim (fun i => v (Sum.inl (Sum.inl i))) ![v (Sum.inr 0),v (Sum.inr 1),z ()] ∈ G ∧
      v (Sum.inl (Sum.inr 2)) < v (Sum.inl (Sum.inr 3)) * z ()}

theorem signedJetPlane_definable {α : Type} [Finite α]
    {G : Set (α ⊕ Fin 3 → ℝ)} (hG : RealDefinable G) :
    RealDefinable (signedJetPlane G) := by
  let T := (α ⊕ Fin 4) ⊕ Fin 2
  let e : α ⊕ Fin 3 → T ⊕ Unit := Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr ()]
  let P (i : Fin 4) : MvPolynomial (T ⊕ Unit) ℝ :=
    MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr i)))
  have hval := realDefinable_exists ((hG.preimage_comp e).inter
    (realPolynomial_lt_definable (P 2) (P 3 * MvPolynomial.X (Sum.inr ()))))
  have ht := (realCoordinate_lt_definable ((Sum.inl (Sum.inr (0 : Fin 4))) : T) (Sum.inr (1 : Fin 2))).inter
    (realCoordinate_lt_definable ((Sum.inr (1 : Fin 2)) : T) (Sum.inl (Sum.inr (1 : Fin 4))))
  convert ht.inter hval using 1
  ext v
  simp only [signedJetPlane,mem_setOf_eq,mem_Ioo,mem_inter_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro z
  have he : Sum.elim v z ∘ e = Sum.elim (fun i => v (Sum.inl (Sum.inl i)))
      ![v (Sum.inr 0),v (Sum.inr 1),z ()] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  simp only [mem_inter_iff,mem_preimage,he,mem_setOf_eq,P,MvPolynomial.eval_X,map_mul,
    Sum.elim_inl,Sum.elim_inr]

theorem signedJetPlane_realize {α : Type} (G : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (x : Plane) (u v T s z : ℝ)
    (hG : ∀ w, Sum.elim p ![x.1,x.2,w] ∈ G ↔ w = z) :
    x ∈ planeFamilyFiber (signedJetPlane G) (Sum.elim p ![u,v,T,s]) ↔
      x.2 ∈ Ioo u v ∧ T < s * z := by
  change (x.2 ∈ Ioo u v ∧ ∃ w : Unit → ℝ, Sum.elim p ![x.1,x.2,w ()] ∈ G ∧
    T < s*w ()) ↔ _
  simp only [hG]
  constructor
  · rintro ⟨hx,w,he,hw⟩
    exact ⟨hx,he ▸ hw⟩
  · exact fun ⟨hx,hz⟩ => ⟨hx,fun _ => z,rfl,hz⟩

theorem signedJetPlane_realize_on_time {α : Type} (G : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (y : ℝ → ℝ) (u v T s : ℝ) (g : ℝ → ℝ)
    (hG : ∀ t ∈ Ioo u v, ∀ w, Sum.elim p ![y t,t,w] ∈ G ↔ w = g t) (t : ℝ) :
    (y t,t) ∈ planeFamilyFiber (signedJetPlane G) (Sum.elim p ![u,v,T,s]) ↔
      t ∈ Ioo u v ∧ T < s * g t := by
  by_cases ht : t ∈ Ioo u v
  · exact signedJetPlane_realize G p (y t,t) u v T s (g t) (hG t ht)
  · exact iff_of_false (fun h => ht h.1) (fun h => ht h.1)

/-- The exact manuscript band, including nonpositive levels and its two
strict edges, expressed using the actual output of the scalar relation. -/
def scalarBandPlane {α : Type} (G : Set (α ⊕ Fin 3 → ℝ)) :
    Set ((α ⊕ Unit) ⊕ Fin 2 → ℝ) :=
  {v | ∃ z : Unit → ℝ,
    Sum.elim (fun i => v (Sum.inl (Sum.inl i))) ![v (Sum.inr 0),v (Sum.inr 1),z ()] ∈ G ∧
    v (Sum.inl (Sum.inr ())) / 2 < |z ()| ∧ |z ()| < v (Sum.inl (Sum.inr ()))}

theorem scalarBandPlane_definable {α : Type} [Finite α]
    {G : Set (α ⊕ Fin 3 → ℝ)} (hG : RealDefinable G) :
    RealDefinable (scalarBandPlane G) := by
  let T := (α ⊕ Unit) ⊕ Fin 2
  let e : α ⊕ Fin 3 → T ⊕ Unit := Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr ()]
  let ν : MvPolynomial (T ⊕ Unit) ℝ :=
    MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ())))
  let z : MvPolynomial (T ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  have hlow := (realPolynomial_lt_definable (MvPolynomial.C (1/2) * ν) z).union
    (realPolynomial_lt_definable (MvPolynomial.C (1/2) * ν) (-z))
  have hupp := (realPolynomial_lt_definable z ν).inter (realPolynomial_lt_definable (-z) ν)
  convert realDefinable_exists ((hG.preimage_comp e).inter (hlow.inter hupp)) using 1
  ext v
  simp only [scalarBandPlane,mem_setOf_eq]
  apply exists_congr
  intro w
  have he : Sum.elim v w ∘ e = Sum.elim (fun i => v (Sum.inl (Sum.inl i)))
      ![v (Sum.inr 0),v (Sum.inr 1),w ()] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  simp only [mem_inter_iff,mem_union,mem_preimage,he,mem_setOf_eq,ν,z,MvPolynomial.eval_X,
    MvPolynomial.eval_C,map_mul,map_neg,Sum.elim_inl,Sum.elim_inr,abs_eq_max_neg,
    lt_max_iff,max_lt_iff,div_eq_mul_inv,one_div,one_mul,mul_comm]

theorem scalarBandPlane_realize {α : Type} (G : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (x : Plane) (ν z : ℝ)
    (hG : ∀ w, Sum.elim p ![x.1,x.2,w] ∈ G ↔ w = z) :
    x ∈ planeFamilyFiber (scalarBandPlane G) (Sum.elim p (fun _ : Unit => ν)) ↔
      ν/2 < |z| ∧ |z| < ν := by
  change (∃ w : Unit → ℝ, Sum.elim p ![x.1,x.2,w ()] ∈ G ∧ ν/2 < |w ()| ∧ |w ()| < ν) ↔ _
  simp only [hG]
  exact ⟨fun ⟨w,h,hw⟩ => h ▸ hw,fun h => ⟨fun _ => z,rfl,h⟩⟩

theorem planeFamilyFiber_parameterLift {ρ α : Type} (e : ρ → α)
    (A : Set (ρ ⊕ Fin 2 → ℝ)) (p : α → ℝ) :
    planeFamilyFiber (parameterPlaneLift e A) p = planeFamilyFiber A (p ∘ e) :=
  parameterPlaneLift_fiber e A p

theorem parameterGraphLift_mem_time_height {ρ α : Type} (e : ρ → α)
    (G : Set (ρ ⊕ Fin 3 → ℝ)) (p : α → ℝ) (x : Plane) (z : ℝ) :
    Sum.elim p ![x.2,x.1,z] ∈ parameterGraphLift e G ↔ Sum.elim (p ∘ e) ![x.2,x.1,z] ∈ G :=
  parameterGraphLift_value e G p (x.2,x.1) z

/-- Each signed superlevel of a jointly definable scalar graph has a cut budget
uniform in the external coefficient vector, the trajectory and its length,
the threshold and the chosen time subinterval. -/
theorem published_characteristic_signedJet_plane_cuts
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (D : Set (α ⊕ Fin 2 → ℝ))
    (L G : Set (α ⊕ Fin 3 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hG : RealDefinable G) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (d : Plane → ℝ) (y g : ℝ → ℝ)
      (a b u v T s : ℝ), a ≤ u → u < v → v ≤ b →
      (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
      (∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x) →
      (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
      (∀ t ∈ Ioo u v, ∀ z, Sum.elim p ![y t,t,z] ∈ G ↔ z = g t) →
      ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ (∀ c ∈ C, c ∈ Icc a b) ∧ C.card ≤ K ∧
        frontier {t ∈ Ioo u v | T < s * g t} ⊆ C := by
  classical
  obtain ⟨K,hK⟩ := published_uniform_characteristic_pullback_cuts hCAD hCell hHardt hQE hNash
    (parameterPlaneLift Sum.inl D) (parameterGraphLift Sum.inl L) (signedJetPlane G)
    (parameterPlaneLift_definable _ hD) (parameterGraphLift_definable _ hL) (signedJetPlane_definable hG)
  refine ⟨K,?_⟩
  intro p d y g a b u v T s hau huv hvb hField hReg hODE hRep
  let q := Sum.elim p ![u,v,T,s]
  have hEq : q ∘ Sum.inl = p := rfl
  have hDomain : planeFamilyFiber (parameterPlaneLift Sum.inl D) q = planeFamilyFiber D p := by
    rw [planeFamilyFiber_parameterLift,hEq]
  have hField' (x : Plane) (hx : x ∈ planeFamilyFiber (parameterPlaneLift Sum.inl D) q) (z : ℝ) :
      Sum.elim q ![x.2,x.1,z] ∈ parameterGraphLift Sum.inl L ↔ z = d x := by
    rw [parameterGraphLift_mem_time_height,hEq]
    exact hField x (hDomain ▸ hx) z
  obtain ⟨C,ha,hb,hCard,hF⟩ := hK q d y a b (hau.trans (huv.le.trans hvb)) hField'
    (fun x hx => hReg x (hDomain ▸ hx)) (by simpa only [hDomain] using hODE)
  let E := C.filter (· ∈ Icc a b)
  refine ⟨E,Finset.mem_filter.mpr ⟨ha,le_rfl,hau.trans (huv.le.trans hvb)⟩,
    Finset.mem_filter.mpr ⟨hb,hau.trans (huv.le.trans hvb),le_rfl⟩,
    fun c hc => (Finset.mem_filter.mp hc).2,(Finset.card_filter_le _ _).trans hCard,?_⟩
  have he : {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber (signedJetPlane G) q} =
      {t ∈ Ioo u v | T < s*g t} := by
    ext t
    simp only [mem_setOf_eq,q,signedJetPlane_realize_on_time G p y u v T s g hRep t]
    exact ⟨fun h => h.2,fun h => ⟨Ioo_subset_Ioo hau hvb h.1,h⟩⟩
  rw [he] at hF
  intro t ht
  have h := closure_mono (t := Icc a b)
    (fun _ hx => Ioo_subset_Icc_self (Ioo_subset_Ioo hau hvb hx.1)) ht.1
  exact Finset.mem_filter.mpr ⟨hF ht,by simpa only [isClosed_Icc.closure_eq] using h⟩

theorem published_characteristic_band_components
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (D : Set (α ⊕ Fin 2 → ℝ))
    (L G : Set (α ⊕ Fin 3 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hG : RealDefinable G) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (d v : Plane → ℝ) (y : ℝ → ℝ)
      (I : Set ℝ) (a b ν : ℝ), a ≤ b → Ioo a b ⊆ I → I ⊆ Icc a b →
      RealizesOn G p v (planeFamilyFiber D p) →
      (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
      (∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x) →
      (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
      Finite (ConnectedComponents {t ∈ I | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}) ∧
      Nat.card (ConnectedComponents {t ∈ I | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}) ≤ K := by
  obtain ⟨K,hK⟩ := published_uniform_characteristic_pullback_cuts hCAD hCell hHardt hQE hNash
    (parameterPlaneLift Sum.inl D) (parameterGraphLift Sum.inl L) (scalarBandPlane G)
    (parameterPlaneLift_definable _ hD) (parameterGraphLift_definable _ hL) (scalarBandPlane_definable hG)
  refine ⟨2*K,?_⟩
  intro p d v y I a b ν hab hIo hI hRep hField hReg hODE
  let q := Sum.elim p (fun _ : Unit => ν)
  have hEq : q ∘ Sum.inl = p := rfl
  have hDomain : planeFamilyFiber (parameterPlaneLift Sum.inl D) q = planeFamilyFiber D p := by
    rw [planeFamilyFiber_parameterLift,hEq]
  have hField' (x : Plane) (hx : x ∈ planeFamilyFiber (parameterPlaneLift Sum.inl D) q) (z : ℝ) :
      Sum.elim q ![x.2,x.1,z] ∈ parameterGraphLift Sum.inl L ↔ z = d x := by
    rw [parameterGraphLift_mem_time_height,hEq]
    exact hField x (hDomain ▸ hx) z
  obtain ⟨C,ha,hb,hCard,hF⟩ := hK q d y a b hab hField'
    (fun x hx => hReg x (hDomain ▸ hx)) (by simpa only [hDomain] using hODE)
  let S : Set ℝ := {t ∈ I | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}
  have he : {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber (scalarBandPlane G) q} = S ∩ Ioo a b := by
    ext t
    constructor
    · rintro ⟨ht,hB⟩
      exact ⟨⟨hIo ht,(scalarBandPlane_realize G p (y t,t) ν _ (hRep _ (hODE t ht).1)).mp hB⟩,ht⟩
    · rintro ⟨⟨_,hB⟩,ht⟩
      exact ⟨ht,(scalarBandPlane_realize G p (y t,t) ν _ (hRep _ (hODE t ht).1)).mpr hB⟩
  rw [he] at hF
  have h := characteristic_pullback_components_with_endpoints hI (S := S)
    (fun _ ht => ht.1) ha hb hF
  exact ⟨h.1,h.2.trans (Nat.mul_le_mul_left _ hCard)⟩

end PaperI.Characteristic
