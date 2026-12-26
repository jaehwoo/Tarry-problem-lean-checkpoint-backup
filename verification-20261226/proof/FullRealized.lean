import FullDomains
import PinnedModels
import AllLifted

/-! I909–927. Uniform over the finite set of orders. The same
coefficient-preserving specialization gives the complete geometric
family and the entries of the original, possibly repeated keys. -/
noncomputable section
namespace PaperI.Incidence
open Set Metric FullParentCore FullParentCore.Planar BoundedCharacteristic GaussNull OriginalNets
open CommonNullAssignment ThinSource CollarH3
open scoped Classical ContDiff

def parametersAt {k : ℕ} (F : CoefficientSpace k) (ℓ : Fin 3 → ℝ)
    (H a : ℝ) (lo hi : Fin 3 → ℝ) (δ R : ℝ) : Params k :=
  Sum.elim F (Sum.elim (Sum.elim (rqPhysicalData ℓ H a lo hi) (fun _ => δ)) (fun _ => R))

theorem params_coeff {k : ℕ} (F : CoefficientSpace k) (ℓ : Fin 3 → ℝ)
    (H a : ℝ) (lo hi : Fin 3 → ℝ) (δ R : ℝ) :
    parametersAt F ℓ H a lo hi δ R ∘ Sum.inl = F := rfl

def SheetPlan.Full {k m : ℕ} (S : SheetPlan k m) (e b D B defect N : ℕ) : Prop :=
  1 ≤ S.Ca ∧ 1 ≤ S.Cp ∧
  ∀ {C : ℕ} {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
    (X : BinDomain d ℓ labels P Λ fixed),
    let H := P^S.L
    let a := H⁻¹
    let lo := fun i => a*d i
    let hi := fun i => H*d i
    let n := m-1
    let δ := (P^(S.K+(defect+11)))⁻¹
    let T := coreRQCoordinateCeiling P (d 0/4) (S.L+6)
    let Ws := coreSafeThresholds k X.frame H T (1+P^5) 1 a S.Cp lo hi
    let Wo := coreOuterEnlargement Ws (P^S.G)⁻¹ lo
    let Q := quantifiedSplitCoreRelation n 0 X.frame Ws H T (P^5) δ (rqCoreSource k X.frame H a lo hi)
    δ ≤ (P^defect)⁻¹ ∧ 0 < Wo.pivot ∧
    OriginalNullLocalScaleInput P P 1 (P^5) δ (1/4) 2 (1/4) 0 3 1 1 0 (S.K+4) 2 1 ∧
    HasCoreBorelRoots Q n 0 X.frame Ws H (P^5) ∧
    ∀ F : CoefficientSpace k,
      let p := parametersAt F ℓ H a lo hi δ (20*(1+P^5))
      let I := Entries n p
      let g : I → Frame := fun i => i.val.1
      (∀ (j : ↥labels) (w : ChartWitness e b D C B N P (normalizedState ℓ F (fixed j.val))),
        w.root.m = m → NullChartAt w.actual.graph 0 (P^b) ((P^e)⁻¹) →
        let z := originalUpperAffineComp (fixed j.val) w.nullLift
        ‖w.nullLift‖ ≤ H ∧ ∃ (c : S.Color) (γ : ℝ), marked S.colors c p z γ) ∧
      ∃ Z : I → Box (S.colors.data F) (20*(1+P^5)),
        Buffered F n 0 X.frame Wo H (P^5) δ S.Ca S.Cp (1/2) a
          (P^(2*(S.L+6)+5)) (P^(S.K+4)*δ) (P^((S.L+6)+2)) g Z ∧
        (∀ i, (Z i).gamma = i.val.2) ∧
        ∀ c : S.Color, centers S.colors c p = core Z c ∧
          envelope S.colors c p = outer Z c ∧
          EqOn (tagFrame (S.colors.data F) c) (glued Z c) (envelope S.colors c p) ∧
          NullSheetData m F (outer Z c) (fun x => glued Z c x 2) (slope Z c)
            P S.bound S.bound ∧
          ContDiffOn ℝ ∞ (slope Z c) (outer Z c) ∧
          ContDiffOn ℝ ∞ (PaperII.QuarticConnection.nullRate (slope Z c)) (outer Z c) ∧
          (∀ x ∈ closure (core Z c), x ∈ outer Z c ∧ HasACBuffer (outer Z c) (slope Z c) x (P^5)) ∧
          ∀ x ∈ outer Z c, Rates (slope Z c) x (P^(S.K+4)*δ) (P^((S.L+6)+2))

theorem simultaneous_full {k e b D B : ℕ}
    (hp : ∀ m, 2 ≤ m → m ≤ k/2 →
      ∃ S : SheetPlan k m, ∀ defect, ∃ M, ∀ N, M ≤ N → S.Full e b D B defect N) :
    ∃ S : ∀ m : Orders k, SheetPlan k m.val,
      ∀ defect R : ℕ, ∃ N : ℕ, R ≤ N ∧
        ∀ N' ≥ N, ∀ m, (S m).Full e b D B defect N' := by
  have h (m : Orders k) :=
    hp m.val (Finset.mem_Icc.mp m.property).1 (Finset.mem_Icc.mp m.property).2
  choose S hS using h
  refine ⟨S,?_⟩
  intro defect R
  choose M hM using fun m => hS m defect
  refine ⟨max R (Finset.univ.sup M),le_max_left _ _,?_⟩
  intro N hN m
  exact hM m N (le_trans (Finset.le_sup (f:=M) (Finset.mem_univ m))
    ((le_max_right _ _).trans hN))

theorem null_full_uniform {k B e b D : ℕ} (hB : 2 ≤ B)
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness) :
    ∃ S : ∀ m : Orders k, SheetPlan k m.val,
      ∀ defect R : ℕ, ∃ N : ℕ, R ≤ N ∧
        ∀ N' ≥ N, ∀ m, (S m).Full e b D B defect N' := by
  obtain ⟨L,hL⟩ := null_all_lifted (k:=k) (e:=e) (b:=b) (D:=D) hB hIFT hCauchy hQE hPlain
  apply simultaneous_full
  intro m hm hk
  have hn : 1 ≤ m-1 := by omega
  obtain ⟨A⟩ := palette_exists k hn hCell hHardt hQE hPath
  obtain ⟨Ca,Cp,ha,hp,K,G,run⟩ := hL m hm hk
  obtain ⟨M₀,h₀⟩ := run 0
  have hG : L+2 ≤ G := by
    apply gap_of_bin
    intro d ℓ labels P Λ fixed X
    exact (h₀ (C:=0) (N:=M₀) le_rfl X).2.1
  obtain ⟨a₀,hwin⟩ := sheet_bounds k L hp
  obtain ⟨l,hjet⟩ := sheets_on_buffer k a₀
  refine ⟨⟨L,K,G,Ca,Cp,l,A⟩,?_⟩
  intro defect
  obtain ⟨M,hM⟩ := run defect
  refine ⟨M,?_⟩
  intro N hN
  refine ⟨ha,hp,?_⟩
  intro C d ℓ labels P Λ fixed X H a lo hi n δ T Ws Wo Q
  obtain ⟨hd,hw,hscale,hroots,hf⟩ := hM (C:=C) hN X
  refine ⟨hd,hw,hscale,hroots,?_⟩
  intro F p I g
  have hreg := palette_covers (F:=F) (q:=0) (Q:=X.frame) (H:=H) (W:=Wo) A hn hw
  have hp1 := one_le_two.trans X.base
  have hp5 := pow_nonneg (zero_le_one.trans hp1) 5
  have hR : 0 < 20*(1+P^5) := by linarith only [hp5]
  have seed (z : Frame) (γ : ℝ) : admissible n p z γ ↔
      CoreInitialPhysical F 0 X.frame z H a lo hi ∧
      ∃ V : CoreModelDatum k, V.gamma = γ ∧ CoreOriginalInnerAt V F n H δ z :=
    innerSeed_mem n ℓ X.diagonal_pos H a lo hi δ F z γ
  have hall (i : I) := (seed (g i) i.val.2).mp i.property
  choose V hγ hiV using fun i => (hall i).2
  have hbox (i : I) :
      ∃ (f : Fin 3 → ℝ) (r s : OriginalComplexNullParameters → ℂ),
        CoreOriginalInnerAt (V i) F n H δ (g i) ∧
        OriginalModelBoxResult (originalUpperCoefficientPullback F (g i)) (V i).phase n 2
          (V i).r (V i).B (V i).gamma H (1+P^5) δ Ca Cp (1/2)
          (originalModelBoxPhysicalCenter 0 X.frame (g i))
          (originalModelBoxPhysicalFrame X.frame (g i)) f a r s ∧
        ∀ x, originalFrameModelParameters (V i).gamma (g i) x ∈ ball 0 (20*(1+P^5)) →
          let z := originalFrameModelChart (g i) (V i).r (V i).B (V i).gamma r s x
          CoreOuterFrame F n 0 X.frame Wo H z ∧ |z 3-g i 3| ≤ P^(2*(L+6)+5) ∧
            originalFrameRateControl (g i) (V i).gamma s x (P^(K+4)*δ) (P^((L+6)+2)) := by
    obtain ⟨f,r,s,hmod,houter⟩ := ((hf F).2 (g i) (hall i).1 (V i) (hiV i)).2
    exact ⟨f,r,s,hiV i,hmod,houter⟩
  obtain ⟨Z,hZ,he⟩ := model_family_pinned (g:=g) (A.data F) V hn (one_le_pow₀ hp1)
    hp5 hreg hbox
  have hg (i : I) : (Z i).gamma = i.val.2 := (he i).trans (hγ i)
  refine ⟨?_,Z,hZ,hg,?_⟩
  · intro j w ho hs z
    obtain ⟨hsize,hphys,T',ht'⟩ := (hf F).1 j w ho hs
    have hz := (seed z T'.gamma).mpr ⟨hphys,T',rfl,ht'⟩
    let i : I := ⟨(z,T'.gamma),hz⟩
    refine ⟨hsize,(Z i).color,T'.gamma,hz,?_⟩
    have hb := (Z i).test hR
    rw [hZ.anchor i,hg i] at hb
    exact hb
  · intro c
    obtain ⟨hπ,hs⟩ := hwin X.frame T lo hi hG X.base
    obtain ⟨hdata,hslope,hrate,hbuf⟩ := hjet hm hk X.base (le_refl l) hπ hs hZ c
    obtain ⟨hc,ho,ht⟩ := domain_exact A p Z hn rfl hR hZ.anchor hg c
    exact ⟨hc,ho,ht,hdata,hslope,hrate,hbuf,hZ.rates c⟩

#print axioms null_full_uniform
end PaperI.Incidence
