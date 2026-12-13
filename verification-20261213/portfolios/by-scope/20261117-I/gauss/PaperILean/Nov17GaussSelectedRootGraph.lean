import PaperILean.OriginalGaussBufferedCharts
import PaperILean.Nov17GaussWidthScalar
import PaperILean.JointSemialgebraicComponents
import Mathlib.Topology.Connected.Clopen

/-! On the open native rectangle the continuous retained regular root is an
entire connected component of the regular relation restricted to that strip.
The finite component family therefore selects its literal graph. -/

noncomputable section
namespace PaperI.GaussWidths
open Set Filter FirstOrder MvPolynomial
open scoped Topology ContDiff
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def packRoot (a w : OriginalGaussPlane) : Fin 4→ℝ := ![a 0,a 1,w 0,w 1]
private def rootBase (v : Fin 4→ℝ) : OriginalGaussPlane := ![v 0,v 1]
private def rootValue (v : Fin 4→ℝ) : OriginalGaussPlane := ![v 2,v 3]

private theorem rootBase_pack (a w : OriginalGaussPlane) : rootBase (packRoot a w)=a := by
  ext i; fin_cases i <;> rfl

private theorem rootValue_pack (a w : OriginalGaussPlane) : rootValue (packRoot a w)=w := by
  ext i; fin_cases i <;> rfl

private theorem pack_unpacked (v : Fin 4→ℝ) : packRoot (rootBase v) (rootValue v) = v := by
  ext i; fin_cases i <;> rfl

private theorem rootBase_continuous : Continuous rootBase := by
  apply continuous_pi
  intro i; fin_cases i <;> exact continuous_apply _

private theorem rootValue_continuous : Continuous rootValue := by
  apply continuous_pi
  intro i; fin_cases i <;> exact continuous_apply _

private def rootRelationFiber {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (E : Set OriginalGaussPlane) : Set (Fin 4→ℝ) :=
  {v | rootBase v∈E ∧ rootValue v∈originalGaussRegularRootSet F n (rootBase v 0) (rootBase v 1)}

/-- A retained branch of regular implicit roots is both relatively open and
relatively closed in the regular relation above its connected base. -/
private theorem selected_root_connectedComponent {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (E : Set OriginalGaussPlane) (hE : IsConnected E)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hb : ContinuousOn b E)
    (hroot : ∀ a∈E, b a∈originalGaussRegularRootSet F n (a 0) (a 1))
    (a : OriginalGaussPlane) (ha : a∈E) :
    connectedComponentIn (rootRelationFiber F n E) (packRoot a (b a)) =
      (fun t => packRoot t (b t)) '' E := by
  let A := rootRelationFiber F n E
  let imageGraph := (fun t => packRoot t (b t)) '' E
  have hAs (u : OriginalGaussPlane) (hu : u∈E) : packRoot u (b u)∈A := by
    change rootBase (packRoot u (b u))∈E ∧ rootValue (packRoot u (b u))∈_
    rw [rootBase_pack,rootValue_pack]
    exact ⟨hu,hroot u hu⟩
  have haA := hAs a ha
  have hGsub : imageGraph ⊆ A := by
    rintro _ ⟨u,hu,rfl⟩
    exact hAs u hu
  have hGraphCont : ContinuousOn (fun t => packRoot t (b t)) E := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact (continuous_apply 0).continuousOn
    · exact (continuous_apply 1).continuousOn
    · exact (continuous_apply 0).comp_continuousOn hb
    · exact (continuous_apply 1).comp_continuousOn hb
  have hGraphConn : IsConnected imageGraph := hE.image _ hGraphCont
  have hGraphMem : packRoot a (b a) ∈ imageGraph := ⟨a,ha,rfl⟩
  let T : Set A := {v | rootValue v.val = b (rootBase v.val)}
  have hTval (v : A) : v∈T ↔ v.val∈imageGraph := by
    constructor
    · intro hv
      exact ⟨rootBase v.val,v.property.1,by
        change rootValue v.val=b (rootBase v.val) at hv
        change packRoot (rootBase v.val) (b (rootBase v.val)) = v.val
        rw [← hv,pack_unpacked]⟩
    · rintro ⟨u,_,hu⟩
      change rootValue v.val=b (rootBase v.val)
      rw [← hu,rootBase_pack,rootValue_pack]
  have hbase : Continuous (fun v : A => rootBase v.val) := rootBase_continuous.comp continuous_subtype_val
  have hval : Continuous (fun v : A => rootValue v.val) := rootValue_continuous.comp continuous_subtype_val
  have hbranch : Continuous (fun v : A => b (rootBase v.val)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hb.comp hbase.continuousOn (fun v _ => v.property.1)
  have hTclosed : IsClosed T := isClosed_eq hval hbranch
  have hTopen : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    let u := rootBase v.val
    have hu : u∈E := v.property.1
    have hv' : rootValue v.val = b u := hv
    obtain ⟨c,_,_,_,hunique,hagree⟩ :=
      originalGauss_selected_local_extension F n E b u hu (hb u hu) hroot
    have hpair : Continuous (fun w : A => (rootBase w.val,rootValue w.val)) :=
      hbase.prodMk hval
    have hp : Tendsto (fun w : A => (rootBase w.val,rootValue w.val))
        (𝓝 v) (𝓝 (u,b u)) := hpair.tendsto' v _ (Prod.ext rfl hv')
    have hbp : Tendsto (fun w : A => rootBase w.val) (𝓝 v) (𝓝[E] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbase.tendsto v,Eventually.of_forall (fun w => w.property.1)⟩
    filter_upwards [hp.eventually hunique,hbp.eventually hagree] with w hw hw'
    change rootValue w.val = b (rootBase w.val)
    exact (hw (originalGaussParameterEquations_zero F n _ _ w.property.2)).trans hw'.symm
  refine subset_antisymm ?_ (hGraphConn.isPreconnected.subset_connectedComponentIn hGraphMem hGsub)
  rw [connectedComponentIn_eq_image haA]
  rintro w ⟨v,hv,rfl⟩
  apply (hTval v).1
  exact (show IsClopen T from ⟨hTclosed,hTopen⟩).connectedComponent_subset
    ((hTval ⟨_,haA⟩).2 hGraphMem) hv

theorem retained_root_contDiffOn {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (E : Set OriginalGaussPlane) (hE : IsOpen E)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hb : ContinuousOn b E)
    (hroot : ∀ a∈E, b a∈originalGaussRegularRootSet F n (a 0) (a 1)) :
    ContDiffOn ℝ ∞ b E := by
  intro a ha
  obtain ⟨c,_,hc,_,_,heq⟩ := originalGauss_selected_local_extension F n E b a ha (hb a ha) hroot
  rw [nhdsWithin_eq_nhds.mpr (hE.mem_nhds ha)] at heq
  exact (hc.congr_of_eventuallyEq heq).contDiffWithinAt

abbrev GaussStripRootFormat (β : Type) := β ⊕ Fin 4
private abbrev RootFormat (k : ℕ) (β : Type) := MonomialIndex k ⊕ GaussStripRootFormat β
private abbrev RootRead (k : ℕ) (β : Type) := RootFormat k β ⊕ Fin 4
private abbrev RootAux (k : ℕ) (β : Type) := RootRead k β ⊕ Fin 3

private def rootFormatCoordinates (k : ℕ) (β : Type) :
    ((MonomialIndex k ⊕ Fin 2) ⊕ Fin 2) → RootRead k β
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr (![0,1] i)
  | .inr i => .inr (![2,3] i)

private def stripRootCenterCoordinates (k : ℕ) (β : Type) : β ⊕ Fin 2 → RootAux k β
  | .inl i => .inl (.inl (.inr (.inl i)))
  | .inr i => .inr i.succ

private def stripRootEndpoint (k : ℕ) (β : Type) (i : Fin 4) :
    MvPolynomial (RootAux k β) ℝ := X (.inl (.inl (.inr (.inr i))))

private def stripRootDecode (k : ℕ) (β : Type) (dir : Fin 4) (i : Fin 2) :
    MvPolynomial (RootAux k β) ℝ :=
  X (.inl (.inr (![0,1] i))) - if i=planarDirectionI dir then C (planarDirectionSign dir)*X (.inr 1)
    else X (.inr 2)+X (.inr 0)

private def stripRootFamily {k : ℕ} {β : Type}
    (G : Set ((β ⊕ Fin 2)→ℝ)) (dir : Fin 4) (n : ℕ) : Set (RootRead k β→ℝ) :=
  {v | v ∘ rootFormatCoordinates k β∈originalGaussJointRegularRelation k n ∧
    ∃ t : Fin 3→ℝ,
      Sum.elim v t ∘ stripRootCenterCoordinates k β∈G ∧
      v (.inl (.inr (.inr 0)))<t 0 ∧ t 0<v (.inl (.inr (.inr 1))) ∧
      v (.inl (.inr (.inr 2)))<t 1 ∧ t 1<v (.inl (.inr (.inr 3))) ∧
      eval (Sum.elim v t) (stripRootDecode k β dir 0)=0 ∧
      eval (Sum.elim v t) (stripRootDecode k β dir 1)=0}

private theorem stripRootFamily_definable {k : ℕ} {β : Type} [Finite β]
    {G : Set ((β ⊕ Fin 2)→ℝ)} (hG : (univ : Set ℝ).Definable Language.ring G)
    (dir : Fin 4) (n : ℕ) : (univ : Set ℝ).Definable Language.ring (stripRootFamily (k:=k) G dir n) := by
  have hr := (originalGaussJointRegularRelation_definable k n).preimage_comp (rootFormatCoordinates k β)
  have hg := hG.preimage_comp (stripRootCenterCoordinates k β)
  have h0 := realPolynomial_lt_definable (stripRootEndpoint k β 0) (X (.inr 0))
  have h1 := realPolynomial_lt_definable (X (.inr 0)) (stripRootEndpoint k β 1)
  have h2 := realPolynomial_lt_definable (stripRootEndpoint k β 2) (X (.inr 1))
  have h3 := realPolynomial_lt_definable (X (.inr 1)) (stripRootEndpoint k β 3)
  have hd := (realPolynomial_zero_definable (stripRootDecode k β dir 0)).inter
    (realPolynomial_zero_definable (stripRootDecode k β dir 1))
  simpa only [stripRootFamily,stripRootEndpoint, eval_X,
    Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq] using
    hr.inter (realDefinable_exists (hg.inter (h0.inter (h1.inter (h2.inter (h3.inter hd))))))

private theorem stripRootFamily_fiber {k : ℕ} {β : Type}
    (G : Set ((β ⊕ Fin 2)→ℝ)) (dir : Fin 4) (n : ℕ) (F : CoefficientSpace k)
    (q : β→ℝ) (Γ : ℝ→ℝ) (x0 x1 y0 y1 : ℝ)
    (hΓ : ∀ y∈Ioo y0 y1, ∀ z, Sum.elim q ![y,z]∈G ↔ z=Γ y) :
    projectionFiber (stripRootFamily G dir n) (Sum.elim F (Sum.elim q ![x0,x1,y0,y1])) =
      rootRelationFiber F n (signedGaussStripReadout dir Γ '' (Ioo x0 x1 ×ˢ Ioo y0 y1)) := by
  ext v
  let p := Sum.elim F (Sum.elim q ![x0,x1,y0,y1])
  let e := Sum.elim p v
  have he : e ∘ rootFormatCoordinates k β = Sum.elim (Sum.elim F ![rootBase v 0,rootBase v 1]) (rootValue v) := by
    funext i; rcases i with (i | i) | i
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  have hc (t : Fin 3→ℝ) : Sum.elim e t ∘ stripRootCenterCoordinates k β=Sum.elim q ![t 1,t 2] := by
    funext i; rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have hd (t : Fin 3→ℝ) (i : Fin 2) :
      eval (Sum.elim e t) (stripRootDecode k β dir i)=0 ↔
        rootBase v i=if i=planarDirectionI dir then planarDirectionSign dir*t 1 else t 2+t 0 := by
    unfold stripRootDecode
    split_ifs <;> fin_cases i <;> simp [e,rootBase,sub_eq_zero]
  have hr : (e ∘ rootFormatCoordinates k β∈originalGaussJointRegularRelation k n) ↔
      rootValue v ∈ originalGaussRegularRootSet F n (rootBase v 0) (rootBase v 1) := by
    rw [he,← originalGaussJointRegularRelation_fiber]
    rfl
  constructor
  · rintro ⟨hreg,t,ht,hl,hL,hs,hS,h0,h1⟩
    have hΓt := (hΓ (t 1) ⟨hs,hS⟩ (t 2)).1 (hc t ▸ ht)
    refine ⟨⟨(t 0,t 1),⟨⟨hl,hL⟩,⟨hs,hS⟩⟩,?_⟩,hr.1 hreg⟩
    ext i
    have hi : eval (Sum.elim e t) (stripRootDecode k β dir i)=0 := by
      fin_cases i
      · exact h0
      · exact h1
    rw [(hd t i).1 hi,hΓt]
    simp [signedGaussStripReadout,signedPlanarDecode]
  · rintro ⟨⟨u,hu,huv⟩,hreg⟩
    let t : Fin 3→ℝ := ![u.1,u.2,Γ u.2]
    refine ⟨hr.2 hreg,t,?_,hu.1.1,hu.1.2,hu.2.1,hu.2.2,?_,?_⟩
    · rw [hc]
      exact (hΓ u.2 hu.2 (Γ u.2)).2 rfl
    · apply (hd t 0).2
      rw [← huv]
      simp [t,signedGaussStripReadout,signedPlanarDecode]
    · apply (hd t 1).2
      rw [← huv]
      simp [t,signedGaussStripReadout,signedPlanarDecode]

private theorem signedGaussStrip_continuousOn (dir : Fin 4) (Γ : ℝ→ℝ) (x0 x1 y0 y1 : ℝ)
    (hΓ : ContinuousOn Γ (Ioo y0 y1)) :
    ContinuousOn (signedGaussStripReadout dir Γ) (Ioo x0 x1 ×ˢ Ioo y0 y1) := by
  have hlong : ContinuousOn (fun u : ℝ × ℝ => Γ u.2) (Ioo x0 x1 ×ˢ Ioo y0 y1) :=
    hΓ.comp continuous_snd.continuousOn (fun _ h => h.2)
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i=planarDirectionI dir
  · simpa [signedGaussStripReadout,signedPlanarDecode,hi] using
      (continuous_const.mul continuous_snd : Continuous (fun u : ℝ × ℝ => planarDirectionSign dir*u.2)).continuousOn
  · simpa [signedGaussStripReadout,signedPlanarDecode,hi] using hlong.add continuous_fst.continuousOn

/-- The fixed family of actual selected Gauss root graphs. Selection uses only
the component containing one retained root, so no joint choice is required. -/
theorem fixed_actual_gauss_strip_root_graph
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    {k : ℕ} {β : Type} [Finite β]
    {G : Set ((β ⊕ Fin 2)→ℝ)} (hG : (univ : Set ℝ).Definable Language.ring G)
    (dir : Fin 4) (n : ℕ) :
    ∃ m, ∃ R : Fin m → Set (RootRead k β→ℝ),
      (∀ j, (univ : Set ℝ).Definable Language.ring (R j)) ∧
      ∀ (F : CoefficientSpace k) (q : β→ℝ) (Γ : ℝ→ℝ)
        (b : OriginalGaussPlane → OriginalGaussPlane) (x0 x1 y0 y1 : ℝ),
      let D := Ioo x0 x1 ×ˢ Ioo y0 y1
      let E := signedGaussStripReadout dir Γ '' D
      x0<x1 → y0<y1 →
      ContinuousOn Γ (Ioo y0 y1) → ContinuousOn b E →
      (∀ y∈Ioo y0 y1, ∀ z, Sum.elim q ![y,z]∈G ↔ z=Γ y) →
      (∀ a∈E, b a∈originalGaussRegularRootSet F n (a 0) (a 1)) →
      ∃ j, ∀ u∈D, ∀ x y, let a := signedGaussStripReadout dir Γ u
        Sum.elim (Sum.elim F (Sum.elim q ![x0,x1,y0,y1])) ![a 0,a 1,x,y]∈R j ↔
          ![x,y]=b a := by
  let A := stripRootFamily (k:=k) G dir n
  obtain ⟨P⟩ := published_joint_component_partition hCell hHardt hQE A
    (hQE.finite_sign_description _ (stripRootFamily_definable hG dir n))
  refine ⟨P.count,P.part,fun j => hasPolynomialSignDescription_definable (P.semialgebraic j),?_⟩
  intro F q Γ b x0 x1 y0 y1 D E hx hy hc hb hΓ hroot
  let p := Sum.elim F (Sum.elim q ![x0,x1,y0,y1])
  have hE : IsConnected E := (isConnected_Ioo hx).prod (isConnected_Ioo hy) |>.image _
    (signedGaussStrip_continuousOn dir Γ x0 x1 y0 y1 hc)
  obtain ⟨a,ha⟩ := hE.nonempty
  have hA : projectionFiber A p = rootRelationFiber F n E :=
    stripRootFamily_fiber G dir n F q Γ x0 x1 y0 y1 hΓ
  have hmem : packRoot a (b a) ∈ projectionFiber A p := by
    rw [hA]
    change rootBase (packRoot a (b a))∈E ∧ rootValue (packRoot a (b a))∈_
    rw [rootBase_pack,rootValue_pack]
    exact ⟨ha,hroot a ha⟩
  obtain ⟨j,hj⟩ := P.cover p _ hmem
  have hcomp := P.component p j _ hj
  rw [hA,selected_root_connectedComponent F n E hE b hb hroot a ha] at hcomp
  refine ⟨j,?_⟩
  intro u hu x y c
  change packRoot c ![x,y] ∈ projectionFiber (P.part j) p ↔ _
  rw [hcomp]
  constructor
  · rintro ⟨c',_,hc'⟩
    have hbase : c' = c := by simpa only [rootBase_pack] using congrArg rootBase hc'
    have hval := congrArg rootValue hc'
    simpa only [rootValue_pack,hbase] using hval.symm
  · intro e
    exact ⟨c,⟨u,hu,rfl⟩,congrArg (packRoot c) e.symm⟩

end PaperI.GaussWidths
