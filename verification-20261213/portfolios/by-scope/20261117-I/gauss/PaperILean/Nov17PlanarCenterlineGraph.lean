import PaperILean.OriginalUniformPlanarPackage
import PaperILean.JointProjectedArcGraphs

/-! Retain the original finite parameter family for the centerline of every
assigned strip. The choice of its real parameter witness is per phase. -/

noncomputable section
namespace PaperI
open Set FirstOrder MeasureTheory
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] Classical.propDecidable

def OriginalBorelStripFamily.HasCenterlineGraphFamily {Ω : Type} [MeasurableSpace Ω]
    (B : OriginalBorelStripFamily Ω) (active : Ω → Prop) : Prop :=
  ∃ (ρ : Type) (_ : Finite ρ) (G : Fin 5 → Set ((ρ ⊕ Fin 2) → ℝ)),
    (∀ j, (univ : Set ℝ).Definable Language.ring (G j)) ∧
    ∀ ω, active ω → ∃ (j : Fin 5) (p : ρ → ℝ),
      ∀ x∈Icc (B.left ω) (B.right ω), ∀ y,
        Sum.elim p ![x,y] ∈ G j ↔ y=B.graph (ω,x)

private def centerlineCoordinateMap (α : Type) : ((α ⊕ Fin 3) ⊕ Unit) → ((α ⊕ Fin 2) ⊕ Fin 2)
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr i) => if h : i.val < 2 then .inl (.inr ⟨i.val,h⟩) else .inr 0
  | .inr _ => .inr 1

private def centerlineLongFamily {α : Type} (P : Set (α → ℝ))
    (g : (α → ℝ) → ℝ → Fin 2 → ℝ) (dir : Fin 4) :
    Set (((α ⊕ Fin 2) ⊕ Fin 2) → ℝ) :=
  (fun v => v ∘ centerlineCoordinateMap α) ⁻¹'
    jointProjectedArcRelation P g (planarDirectionI dir) (planarDirectionK dir) (planarDirectionSign dir)

private theorem centerlineLongFamily_definable {α : Type} [Finite α]
    {P : Set (α → ℝ)} {g : (α → ℝ) → ℝ → Fin 2 → ℝ}
    (hg : HasPolynomialSignDescription (jointUnitPathGraph P g)) (dir : Fin 4) :
    (univ : Set ℝ).Definable Language.ring (centerlineLongFamily P g dir) :=
  (jointProjectedArcRelation_definable hg ..).preimage_comp (centerlineCoordinateMap α)

private theorem centerlineLongFamily_realize {α : Type}
    (P : Set (α → ℝ)) (g : (α → ℝ) → ℝ → Fin 2 → ℝ)
    {p : α → ℝ} (hp : p∈P) {a b : ℝ}
    (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) 
    (dir : Fin 4) (Γ : ℝ → ℝ) (hArc : SelectedOriginalPlanarArc (g p) a b dir Γ)
    (x y : ℝ) (hx : x∈Icc (planarDirectionSign dir*g p a (planarDirectionI dir))
      (planarDirectionSign dir*g p b (planarDirectionI dir))) :
    Sum.elim (Sum.elim p ![a,b]) ![x,y]∈centerlineLongFamily P g dir ↔ y=Γ x := by
  have he : Sum.elim (Sum.elim p ![a,b]) ![x,y] ∘ centerlineCoordinateMap α =
      Sum.elim (Sum.elim p ![a,b,x]) (fun _ => y) := by
    funext j
    rcases j with (j | i) | u
    · rfl
    · fin_cases i <;> rfl
    · cases u; rfl
  change (Sum.elim (Sum.elim p ![a,b]) ![x,y] ∘ centerlineCoordinateMap α) ∈
    jointProjectedArcRelation P g (planarDirectionI dir) (planarDirectionK dir) (planarDirectionSign dir) ↔ _
  rw [he,jointProjectedArcRelation_realize P g hp ha hb]
  constructor
  · rintro ⟨t,ht,htx,hty⟩
    rw [hty,htx,hArc.2.2.2.1 t ht]
  · intro h
    obtain ⟨t,ht,htx,hty⟩ := hArc.2.2.2.2 x hx
    exact ⟨t,ht,htx,h.trans hty⟩

private def centerlineConstantFamily (α : Type) : Set (((α ⊕ Fin 2) ⊕ Fin 2) → ℝ) :=
  {v | v (.inr 1)=v (.inl (.inr 0))}

private theorem centerlineConstantFamily_definable (α : Type) :
    (univ : Set ℝ).Definable Language.ring (centerlineConstantFamily α) := by
  have h := realPolynomial_zero_definable
      (MvPolynomial.X (.inr 1 : (α ⊕ Fin 2) ⊕ Fin 2) - MvPolynomial.X (.inl (.inr 0)))
  simpa [centerlineConstantFamily,sub_eq_zero] using h

private def centerlineStripFamily {α : Type} (P : Set (α → ℝ))
    (g : (α → ℝ) → ℝ → Fin 2 → ℝ) (j : Fin 5) : Set (((α ⊕ Fin 2) ⊕ Fin 2) → ℝ) :=
  if h : j.val<4 then centerlineLongFamily P g ⟨j.val,h⟩ else centerlineConstantFamily α

private theorem centerlineStripFamily_definable {α : Type} [Finite α]
    {P : Set (α → ℝ)} {g : (α → ℝ) → ℝ → Fin 2 → ℝ}
    (hg : HasPolynomialSignDescription (jointUnitPathGraph P g)) (i : Fin 5) :
    (univ : Set ℝ).Definable Language.ring (centerlineStripFamily P g i) := by
  unfold centerlineStripFamily
  split
  · exact centerlineLongFamily_definable hg _
  · exact centerlineConstantFamily_definable _

theorem OriginalPreparedJointPathFamily.component_borel_strip_family_with_graph
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {ρ : Type} [Finite ρ] {G : Set ((ρ ⊕ Fin 2) → ℝ)}
    (D : JointComponentPartition (planarBoundedBandFamily G)) (i : Fin D.count)
    {s d H N K : ℕ} {C : ℝ}
    (F : OriginalPreparedJointPathFamily.{0} univ (D.part i) s d H N C K)
    (hH : 1≤H) (hC : 1≤C)
    (a b : originalJointLargeComponentDomain D i → Fin 2 → ℝ)
    (ha : Measurable a) (hb : Measurable b)
    (haS : ∀ p, a p∈projectionFiber (D.part i) p.val)
    (hbS : ∀ p, b p∈projectionFiber (D.part i) p.val)
    (A : OriginalJointPreparedArcData
      (fun p => F.path (Sum.elim (Sum.elim p.val (a p)) (b p))) H
      (fun p => F.activeCount (Sum.elim (Sum.elim p.val (a p)) (b p)))
      (fun p => F.cuts (Sum.elim (Sum.elim p.val (a p)) (b p)))
      (fun p => originalJointComponentScale D i p.val) N C K) :
    ∃ B : OriginalBorelStripFamily (originalJointLargeComponentDomain D i),
      ∀ p, B.anchor p=a p ∧ (∀ W, B.strip p W=A.strip p W) ∧
        B.right p-B.left p=A.right p-A.left p ∧
        B.PhysicalPreparedAt N (C*(4*(H : ℝ))^N) (originalJointComponentScale D i p.val) p ∧
        originalJointComponentScale D i p.val/(4*(H : ℝ)*(K : ℝ))≤B.right p-B.left p ∧
        B.right p-B.left p≤originalJointComponentScale D i p.val ∧
        B.left p=A.left p ∧ B.right p=A.right p ∧
        ∀ x, B.graph (p,x)=A.graph ((p,A.index p),x) := by
  let q : originalJointLargeComponentDomain D i → cellChainEndpointDomain univ (D.part i) :=
    fun p => ⟨Sum.elim (Sum.elim p.val (a p)) (b p),mem_univ _,haS p,hbS p⟩
  have hq : Measurable q := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro r
    rcases r with (r | j) | j
    · exact (measurable_pi_apply r).comp measurable_subtype_coe
    · exact (measurable_pi_apply j).comp ha
    · exact (measurable_pi_apply j).comp hb
  have htime (p) : F.cuts (q p).val (A.index p)∈Icc (0:ℝ) 1 := by
    obtain ⟨γ,hγ,_⟩ := F.paths p.val (mem_univ _) (a p) (haS p) (b p) (hbS p)
    exact ((F.partition (q p).val (q p).property).all_intervals
      (by rw [← hγ]; exact γ.continuousOn) (A.index p)).1
  have href := published_joint_path_signed_coordinate_measurable hQE hHardt F.joint_graph q
    (fun p => F.cuts (q p).val (A.index p))
    (fun p => A.direction (p,A.index p)) hq A.measurable_time_left
    A.measurable_selected_direction htime
  let B : OriginalBorelStripFamily (originalJointLargeComponentDomain D i) := {
    direction := fun p => A.direction (p,A.index p)
    graph := fun v => A.graph ((v.1,A.index v.1),v.2)
    left := A.left
    right := A.right
    reference := fun p => planarDirectionSign (A.direction (p,A.index p))*
      F.path (q p).val (F.cuts (q p).val (A.index p)) (planarDirectionI (A.direction (p,A.index p)))
    anchor := a
    measurable_direction := A.measurable_selected_direction
    measurable_graph := A.measurable_selected_graph
    measurable_left := A.measurable_left
    measurable_right := A.measurable_right
    measurable_reference := href
    measurable_anchor := ha }
  refine ⟨B,?_⟩
  intro p
  have hphys := F.component_physical_derivatives D i hH hC a b haS hbS A p
  exact ⟨rfl,fun _ => rfl,rfl,⟨(A.prepared p).1,(A.prepared p).2.2.2.1,hphys.2⟩,
    A.macroscopic_length p,hphys.1,rfl,rfl,fun _ => rfl⟩

theorem OriginalPreparedJointPathFamily.common_component_strip_with_centerline
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {ρ : Type} [Finite ρ] {G : Set ((ρ ⊕ Fin 2) → ℝ)}
    (D : JointComponentPartition (planarBoundedBandFamily G)) (i : Fin D.count)
    {s d H N K : ℕ} {C : ℝ}
    (F : OriginalPreparedJointPathFamily.{0} univ (D.part i) s d H N C K)
    (hH : 2≤H) (hC : 1≤C) (hK : 0<K) :
    ∃ B : OriginalBorelStripFamily (originalJointPositiveWidthDomain ρ),
      (∀ p, (projectionFiber (D.part i) p.val).Nonempty →
        B.ComponentStripAt D i H K N (C*(4*(H : ℝ))^N) p) ∧
      B.HasCenterlineGraphFamily (fun p => (projectionFiber (D.part i) p.val).Nonempty) ∧
      (∀ p, (projectionFiber (D.part i) p.val).Nonempty →
        LipschitzOnWith 1 (fun x => B.graph (p,x)) (Icc (B.left p) (B.right p))) := by
  classical
  obtain ⟨a,b,ha,hb,hend,A,hgeom⟩ := F.large_component_strips hCAD hQE hHardt D i
  obtain ⟨BL,hBL⟩ := F.component_borel_strip_family_with_graph hQE hHardt D i (by omega) hC a b ha hb
    (fun p => (hend p).1) (fun p => (hend p).2.1) A
  obtain ⟨x,hx,_,hxS⟩ := published_original_joint_component_center hCAD hQE hHardt D i
  let large : Set (originalJointPositiveWidthDomain ρ) :=
    {p | p.val∈originalJointLargeComponentDomain D i}
  have hlarge : MeasurableSet large :=
    (published_originalJointLargeComponentDomain_measurable hQE D i).preimage measurable_subtype_coe
  let ql : large → originalJointLargeComponentDomain D i := fun p => ⟨p.val.val,p.property⟩
  have hql : Measurable ql := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let qs : (largeᶜ : Set (originalJointPositiveWidthDomain ρ)) → (((ρ ⊕ Unit) ⊕ Unit) → ℝ) :=
    fun p => p.val.val
  have hqs : Measurable qs := measurable_subtype_coe.comp measurable_subtype_coe
  let SB := originalBorelRectangle (x ∘ qs) (hx.comp hqs)
    (fun p => p.val.val (Sum.inr ())) ((measurable_pi_apply _).comp hqs)
  let LB := BL.comp ql hql
  let B := LB.glue large hlarge SB
  refine ⟨B,?_,?_,?_⟩
  rotate_left
  · refine ⟨_,inferInstance,centerlineStripFamily (cellChainEndpointDomain univ (D.part i)) F.path,
      fun j => centerlineStripFamily_definable F.joint_graph j,?_⟩
    intro p _
    by_cases hp : p∈large
    · let lp : originalJointLargeComponentDomain D i := ql ⟨p,hp⟩
      let q := Sum.elim (Sum.elim lp.val (a lp)) (b lp)
      let idx := A.index lp
      let dir := A.direction (lp,idx)
      let qin : cellChainEndpointDomain univ (D.part i) := ⟨q,mem_univ _,(hend lp).1,(hend lp).2.1⟩
      have hcontinuous : ContinuousOn (F.path q) (Icc (0:ℝ) 1) := by
        obtain ⟨γ,hγ,_⟩ := F.paths lp.val (mem_univ _) (a lp) (hend lp).1 (b lp) (hend lp).2.1
        rw [← hγ]
        exact γ.continuousOn
      have hrange := (F.partition q qin.property).all_intervals hcontinuous idx
      have hleft : B.left p=A.left lp := by
        simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp] using (hBL lp).2.2.2.2.2.2.1
      have hright : B.right p=A.right lp := by
        simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp] using (hBL lp).2.2.2.2.2.2.2.1
      let u := F.cuts q idx
      let v := F.cuts q (idx+1)
      let j : Fin 5 := ⟨dir.val,by have := dir.isLt; omega⟩
      refine ⟨j,Sum.elim q ![u,v],?_⟩
      intro t ht y
      have ht' : t∈Icc (A.left lp) (A.right lp) := by rwa [hleft,hright] at ht
      have ht'' := (A.prepared lp).2.1 ht'
      have he : B.graph (p,t)=A.graph ((lp,idx),t) := by
        simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp,idx] using
          (hBL lp).2.2.2.2.2.2.2.2 t
      have hj : j.val<4 := dir.isLt
      rw [centerlineStripFamily,dif_pos hj,he]
      exact centerlineLongFamily_realize (cellChainEndpointDomain univ (D.part i)) F.path qin.property hrange.1 hrange.2.1 dir
        (fun x => A.graph ((lp,idx),x)) (A.arcs lp idx) t y ht''
    · refine ⟨4,Sum.elim 0 ![x p.val 1,0],?_⟩
      intro y hy z
      have hconst : B.graph (p,y)=x p.val 1 := by
        simp [B,OriginalBorelStripFamily.glue,SB,originalBorelRectangle,qs,hp]
      rw [centerlineStripFamily,dif_neg (by decide),hconst]
      rfl
  · intro p _
    by_cases hp : p∈large
    · let lp : originalJointLargeComponentDomain D i := ql ⟨p,hp⟩
      let idx := A.index lp
      have hleft : B.left p=A.left lp := by
        simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp] using (hBL lp).2.2.2.2.2.2.1
      have hright : B.right p=A.right lp := by
        simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp] using (hBL lp).2.2.2.2.2.2.2.1
      have he : (fun t => B.graph (p,t))=fun t => A.graph ((lp,idx),t) := by
        funext t
        simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp,idx] using
          (hBL lp).2.2.2.2.2.2.2.2 t
      rw [he,hleft,hright]
      exact (A.arcs lp idx).2.2.1.mono (A.prepared lp).2.1
    · have he : (fun y => B.graph (p,y))=fun _ => x p.val 1 := by
        funext y
        simp [B,OriginalBorelStripFamily.glue,SB,originalBorelRectangle,qs,hp]
      rw [he]
      apply LipschitzOnWith.of_dist_le_mul
      intro y _ z _
      simp [dist_nonneg]
  intro p hne
  have hW : 0<p.val (Sum.inr ()) := p.property
  have hHr : (2 : ℝ)≤H := by exact_mod_cast hH
  have hKr : (1 : ℝ)≤K := by exact_mod_cast hK
  have hCp : 1≤C*(4*(H : ℝ))^N :=
    prepared_arc_scale_constant_ge_one hC (by linarith) N
  by_cases hp : p∈large
  · let lp : originalJointLargeComponentDomain D i := ql ⟨p,hp⟩
    rcases hBL lp with ⟨haeq,hstrip,hleneq,hprep,hlo,hhi,_,_,_⟩
    have hbanchor : B.anchor p=a lp := by simpa [B,OriginalBorelStripFamily.glue,LB,
      OriginalBorelStripFamily.comp,hp] using haeq
    have hbstrip (W : ℝ) : B.strip p W=A.strip lp W := by
      rw [OriginalBorelStripFamily.strip_glue_of_mem large hlarge LB SB p hp]
      exact hstrip W
    have hblen : B.right p-B.left p=A.right lp-A.left lp := by
      simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp] using hleneq
    have hbprep : B.PhysicalPreparedAt N (C*(4*(H : ℝ))^N)
        (originalJointComponentScale D i p.val) p := by
      simpa [B,OriginalBorelStripFamily.PhysicalPreparedAt,OriginalBorelStripFamily.glue,
        LB,OriginalBorelStripFamily.comp,hp,lp] using hprep
    refine ⟨by rw [hbanchor]; exact (hend lp).1,hbprep,?_,?_,?_⟩
    · simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp] using hlo
    · simpa [B,OriginalBorelStripFamily.glue,LB,OriginalBorelStripFamily.comp,hp,lp] using hhi
    · intro E hT ho hbounded hE hbox
      rcases hgeom lp E hT ho hbounded hE hbox with ⟨hsub,hm,harea,hlower,hcontrol⟩
      rw [hbstrip,hbanchor]
      exact ⟨hsub,hm,by rw [hblen]; exact harea,hlower,hcontrol⟩
  · let sp : (largeᶜ : Set (originalJointPositiveWidthDomain ρ)) := ⟨p,hp⟩
    have hsmall : planarFiberDiameter (D.part i) p.val≤p.val (Sum.inr ()) := by
      exact le_of_not_gt (fun h => hp ⟨p.property,h⟩)
    have hscale : originalJointComponentScale D i p.val=p.val (Sum.inr ()) := max_eq_left hsmall
    have hbanchor : B.anchor p=x p.val := by
      simp [B,OriginalBorelStripFamily.glue,SB,originalBorelRectangle,qs,hp]
    have hbstrip : B.strip p (p.val (Sum.inr ()))=
        bufferedPointRectangle ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (x p.val)) (p.val (Sum.inr ())) := by
      rw [OriginalBorelStripFamily.strip_glue_of_not_mem large hlarge LB SB p hp]
      exact originalBorelRectangle_strip _ _ _ _ sp
    have hblen : B.right p-B.left p=p.val (Sum.inr ())/2 := by
      simpa [B,OriginalBorelStripFamily.glue,SB,originalBorelRectangle,qs,hp] using
        (show (x p.val 0+p.val (Sum.inr ())/4)-(x p.val 0-p.val (Sum.inr ())/4)=
          p.val (Sum.inr ())/2 by ring)
    have hbprep : B.PhysicalPreparedAt N (C*(4*(H : ℝ))^N)
        (originalJointComponentScale D i p.val) p := by
      have hprep := originalBorelRectangle_physical (x ∘ qs) (hx.comp hqs)
        (fun p => p.val.val (Sum.inr ())) ((measurable_pi_apply _).comp hqs)
        sp p.property N (zero_le_one.trans hCp)
      rw [hscale]
      simpa [B,OriginalBorelStripFamily.PhysicalPreparedAt,OriginalBorelStripFamily.glue,
        SB,qs,hp,sp] using hprep
    have hden : (2 : ℝ)≤4*(H : ℝ)*(K : ℝ) := by nlinarith
    have hlo : p.val (Sum.inr ())/(4*(H : ℝ)*(K : ℝ))≤p.val (Sum.inr ())/2 := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ)<4*(H : ℝ)*(K : ℝ))).mpr
      nlinarith [mul_le_mul_of_nonneg_left hden p.property.le]
    refine ⟨by rw [hbanchor]; exact hxS p.val hne,hbprep,?_,?_,?_⟩
    · simpa only [hscale,hblen] using hlo
    · rw [hscale,hblen]; linarith
    · intro E hT ho hbounded hE hbox
      let coeff : ρ → ℝ := fun r => p.val (Sum.inl (Sum.inl r))
      have heq : Sum.elim (Sum.elim coeff (fun _ : Unit => p.val (Sum.inl (Sum.inr ()))))
          (fun _ : Unit => p.val (Sum.inr ()))=p.val := by
        funext r
        rcases r with (r | u) | u
        · rfl
        · cases u; rfl
        · cases u; rfl
      have hg := original_joint_small_rectangle_geometry D i coeff hT p.property ho hbounded hE hbox
        (x p.val) (by rw [heq]; exact hxS p.val hne) (by rw [heq]; exact hsmall)
      simp only [heq] at hg
      rcases hg with ⟨_,hsub,hm,harea,hcontrol⟩
      rw [hbstrip,hbanchor]
      refine ⟨hsub,hm,?_,?_,hcontrol⟩
      · rw [hblen,hscale] at *
        linarith [harea]
      · have harea0 : 0≤originalJointComponentScale D i p.val*p.val (Sum.inr ()) := by
          rw [hscale]; exact mul_nonneg hW.le hW.le
        calc
          originalJointComponentScale D i p.val*p.val (Sum.inr ())/(8*(H : ℝ)*(K : ℝ))
              ≤ originalJointComponentScale D i p.val*p.val (Sum.inr ())/4 := by
                apply div_le_div_of_nonneg_left harea0 (by norm_num)
                nlinarith
          _ = _ := harea.symm

theorem published_inputFormat_original_common_strips_with_centerline
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (s d N : ℕ) :
    ∃ Nc H K : ℕ, 2≤H ∧ 0<K ∧ ∃ C : ℝ, 1≤C ∧
      ∀ b : (Fin s → Bool × Bool) → Bool,
      ∃ D : JointComponentPartition
        (planarBoundedBandFamily (universalPolynomialBooleanSet (Fin 2) s d b)),
        D.count≤Nc ∧ ∀ i : Fin D.count,
          ∃ B : OriginalBorelStripFamily
            (originalJointPositiveWidthDomain (Fin s × (Fin 2 → Fin (d+1)))),
            (∀ p, (projectionFiber (D.part i) p.val).Nonempty →
              B.ComponentStripAt D i H K N C p) ∧
            B.HasCenterlineGraphFamily (fun p => (projectionFiber (D.part i) p.val).Nonempty) ∧
            (∀ p, (projectionFiber (D.part i) p.val).Nonempty →
              LipschitzOnWith 1 (fun x => B.graph (p,x)) (Icc (B.left p) (B.right p))) := by
  obtain ⟨Nc,sp,dp,H,hH,C,hC,K,hK,hall⟩ :=
    published_inputFormat_original_prepared_components hDD hCAD hCell hHardt hQE hPiece s d N
  refine ⟨Nc,H,K,hH,hK,C*(4*(H : ℝ))^N,
    prepared_arc_scale_constant_ge_one hC (by exact_mod_cast (show 1≤4*H by omega)) N,?_⟩
  intro b
  obtain ⟨D,hcount,hF⟩ := hall b
  refine ⟨D,hcount,?_⟩
  intro i
  obtain ⟨F⟩ := (hF i).1
  exact F.common_component_strip_with_centerline hCAD hQE hHardt.toHardtTriviality D i hH hC hK

universe u v

theorem published_inputFormat_original_planar_strip_package_with_centerline
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (s d N : ℕ) (c r : ℝ) :
    ∃ Nc H K m : ℕ, 2≤H ∧ 0<K ∧ 0<m ∧ ∃ C : ℝ, 1≤C ∧
      ∀ b : (Fin s → Bool × Bool) → Bool,
      ∃ D : JointComponentPartition (planarBoundedBandFamily (universalPolynomialBooleanSet (Fin 2) s d b)),
        D.count≤Nc ∧
        ∃ B : Fin D.count → OriginalBorelStripFamily
          (originalJointPositiveWidthDomain (Fin s × (Fin 2 → Fin (d+1)))),
        ((∀ (i : Fin D.count) p, (projectionFiber (D.part i) p.val).Nonempty →
          (B i).ComponentStripAt D i H K N C p ∧
          ∀ P : ℝ, 2≤P → P^(-c)/2≤p.val (Sum.inr ()) → (B i).RoundedComponentAt D i N (P^m) p) ∧
          (∀ i, (B i).HasCenterlineGraphFamily (fun p => (projectionFiber (D.part i) p.val).Nonempty)) ∧
          (∀ i p, (projectionFiber (D.part i) p.val).Nonempty →
            LipschitzOnWith 1 (fun x => (B i).graph (p,x)) (Icc ((B i).left p) ((B i).right p)))) ∧
        ∀ (Ω : Type u) (Λ : Type v) (active : Ω → Λ → Prop)
          (param : Ω → (Fin s × (Fin 2 → Fin (d+1))) → ℝ) (radius : Ω → ℝ)
          (point : Ω → Λ → Fin 2 → ℝ) (ω : Ω)
          (E : Set (WithLp 2 (Fin 2 → ℝ))),
          IsOpen E → Bornology.IsBounded E → 0≤radius ω →
          (WithLp.equiv 2 (Fin 2 → ℝ)) '' E=projectionFiber (universalPolynomialBooleanSet (Fin 2) s d b) (param ω) →
          (WithLp.equiv 2 (Fin 2 → ℝ)) '' E⊆planarCoordinateBox (radius ω) →
          ∀ P mass : ℝ, 2≤P →
          (∀ j, active ω j → P^(-c)≤Metric.infDist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω j)) Eᶜ) →
          (∀ u : Fin 2 → ℝ,
            {j | active ω j ∧ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω j)∈planarSquare u (P^(-c))}.Finite ∧
            ({j | active ω j ∧ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω j)∈planarSquare u (P^(-c))}.ncard : ℝ)≤P^r*mass) →
          OriginalDyadicPackingBounds D active param radius point ω m P mass := by
  classical
  obtain ⟨Nc,H,K,hH,hK,C,hC,hstrips⟩ :=
    published_inputFormat_original_common_strips_with_centerline hDD hCAD hCell hHardt hQE hPiece s d N
  obtain ⟨npack,hpack⟩ := published_originalDyadicAssigned_real_packing
    hCAD hCell.toFiniteConnectedCover hHardt.toHardtTriviality hQE hMono s (originalUniversalPlanarDegree s d) c r
  obtain ⟨ncount,_,hcount⟩ := originalDyadicComponentAssigned_repaired_count.{u,v,0} c Nc
  obtain ⟨a,m,hmin,hmpos,hpowers⟩ := original_uniform_strip_rounding_powers H K N (npack+ncount) C c hH hK hC
  have hpm : npack≤m := (Nat.le_add_right npack ncount).trans hmin
  have hcm : ncount≤m := (Nat.le_add_left ncount npack).trans hmin
  refine ⟨Nc,H,K,m,hH,hK,hmpos,C,hC,?_⟩
  intro b
  obtain ⟨D,hD,hB⟩ := hstrips b
  choose B hB using hB
  refine ⟨D,hD,B,⟨?_,fun i => (hB i).2.1,fun i => (hB i).2.2⟩,?_⟩
  · intro i p hp
    refine ⟨(hB i).1 p hp,?_⟩
    intro P hP hwidth
    rcases hpowers P hP with ⟨hcQ,hdQ,hpiQ,hcomp⟩
    have hs := hcomp (p.val (Sum.inr ())) (originalJointComponentScale D i p.val) hwidth (le_max_left _ _)
    exact ((hB i).1 p hp).rounded_of_comparisons hH hK hC (one_le_pow₀ (by linarith : 1≤P)) hs.2 hs.1 hcQ hdQ hpiQ
  · intro Ω Λ active param radius point ω E ho hb hT hE hbox P mass hP hbuffer hlocal
    have hP1 : 1≤P := by linarith
    have hP0 : 0<P := by linarith
    have hmass := original_square_density_nonnegative (active ω)
      (fun j => (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω j)) (P^(-c)) P r mass hP0
      (fun u => (hlocal u).2)
    obtain ⟨hfinite,hcard⟩ := hcount D hD active param radius point ω E ho hT hE hbox P hP hbuffer
    refine ⟨?_,hfinite,original_count_enlarge_power hP1 hcm hcard,?_⟩
    · intro j hj
      exact original_planar_assignment_exists_unique D active param radius point ω j ho hT hE hbox
        (Real.rpow_pos_of_pos hP0 (-c)) (hbuffer j hj) hj
    intro k i
    obtain ⟨A,hAc,hAd,hA⟩ := originalUniversalPlanar_fiber_format s d b (param ω)
    rw [← hE] at hA
    obtain ⟨hI,hIcard⟩ := hpack D active param radius point ω E A hAc hAd hA ho hb hT hE hbox P mass hP hmass hbuffer hlocal k i
    refine ⟨hI,hIcard.trans ?_,?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 hpm) hmass)
          (roundedDyadicScale_pos _).le) (roundedDyadicScale_pos _).le
    · exact (le_max_right _ _).trans (le_roundedDyadicScale _)
    · exact (originalDyadicAssigned_piece_diameter D active param radius point ω k i).trans (le_roundedDyadicScale _)

end PaperI
