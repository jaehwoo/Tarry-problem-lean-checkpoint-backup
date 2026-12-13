import PaperILean.CommonNullNarrow

/-! The actual enlarged horizontal cap seed and its original-box buffer. -/

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps PaperI.ParabolicCollar

noncomputable section

theorem cap_horizontal_seed_boxes {P m τ M δ Λ : ℝ} {K k Cf H sOut DOut N C : ℕ}
    {ι : Type} [DecidableEq ι] {E A Ω : Set Plane} {d v : Plane → ℝ} {retained : Plane → Prop}
    {F : Plane → ℝ → ℝ} {labels : Finset ι} {rep : ι → Plane} {frame : Plane → Fin 6 → ℝ}
    (hP : 2≤P) (hm : 1≤m) (hτ : 0<τ) (hτm : τ≤m) (hM : τ+6*m+1<M) (hδ : 0≤δ)
    (hsmall : (P^C*δ)*(2*m)≤Real.log 2) (hreg : ∀ p∈E,ContDiffAt ℝ 1 d p)
    (hΩ : Ω⊆A) (hconn : IsConnected Ω) (hbound : ∃ R,∀ p∈E,|p.1|≤R ∧ |p.2|≤R)
    (box : ∀ p∈A,CertifiedBox P δ M C Cf E d v frame p)
    (cap : PhaseCap P m τ Λ K k Cf H sOut DOut N E Ω d v retained F labels rep) :
    let I := project Ω F '' Ω
    ∀ x∈Icc (leftEnd I m) (rightEnd I m),
      Nonempty (CertifiedBox P δ (M-τ-m) C Cf E d v frame (horizontalSeed (midheight Ω) x)) := by
  dsimp only
  intro x hx
  let I := project Ω F '' Ω
  let z := midheight Ω
  obtain ⟨R,hR⟩ := hbound
  have hBnd (u : ℝ) (hu : u∈I) : |u|≤R := by
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨hTime,_,hs⟩ := cap.time p hp
    have hW : z-p.2∈window τ := abs_le.mp (hTime.le.trans (by linarith))
    exact (hR _ (hs _ hW).1).1
  have hLo : BddBelow I := ⟨-R,fun u hu => (abs_le.mp (hBnd u hu)).1⟩
  have hHi : BddAbove I := ⟨R,fun u hu => (abs_le.mp (hBnd u hu)).2⟩
  obtain ⟨_,_,_,hNear⟩ := padded_interval (hconn.nonempty.image (project Ω F)) cap.projection.2
    hLo hHi (show 0<m by linarith)
  obtain ⟨u,hu,hxu⟩ := hNear x hx
  obtain ⟨p,hp,rfl⟩ := hu
  let B := box p (hΩ hp)
  obtain ⟨y,hy₀,hy,hUnspent⟩ := B.signed_trajectory hP hm hδ hsmall B.mem_carrier
    (by linarith) B.buffer
  let t := z-p.2
  obtain ⟨hpTime,hp₀,hpSol⟩ := cap.time p hp
  have ht : t∈window τ := abs_le.mp (hpTime.le.trans (by linarith))
  have hsub : window τ⊆window (2*m) := fun _ ht => abs_le.mp ((abs_le.mpr ht).trans (by linarith))
  have hSol : DirectedSolution E d p.2 1 (-τ) τ y := by
    intro r hr
    exact ⟨B.carrier_subset (hy _ (hsub hr)).1,(hy _ (hsub hr)).2.mono hsub⟩
  have hCompare := signed_solution_unique hτ.le hreg hSol hpSol (hy₀.trans hp₀.symm) ht
  have he : point y p.2 t = horizontalSeed z (project Ω F p) := by
    apply Prod.ext
    · exact hCompare
    · change p.2+(z-p.2)=z
      ring
  have hMem : horizontalSeed z (project Ω F p) ∈ B.carrier := by
    rw [← he]
    simpa only [point,directedPoint,one_mul] using (hy _ (hsub ht)).1
  have hBuf := (hUnspent _ (hsub ht))
  rw [he] at hBuf
  have hTau : HasACBuffer B.carrier d (horizontalSeed z (project Ω F p)) (M-τ) :=
    buffer_mono_size (by linarith [abs_le.mpr ht]) hBuf
  have hReach := horizontal_reach (d:=d) (p:=horizontalSeed z (project Ω F p))
    (q:=horizontalSeed z x) rfl hxu
  obtain ⟨hx',hBuf'⟩ := buffer_after_reach B.isOpen_carrier hMem hTau
    (by linarith : 0≤m) (by linarith : m≤M-τ) hReach
  exact ⟨⟨B.carrier,B.isOpen_carrier,B.carrier_subset,hx',hBuf',B.small_rates,B.frame_comparison⟩⟩

end

end PaperI.CommonNullAssignment
