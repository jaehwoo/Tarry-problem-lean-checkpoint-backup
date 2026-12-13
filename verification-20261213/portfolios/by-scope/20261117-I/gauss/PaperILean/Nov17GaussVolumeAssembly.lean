import PaperILean.Nov17GaussVolumeGrid
import PaperILean.Nov17GaussVolumeTagData
import PaperILean.Nov17GaussVolumeFromTags

/-! Finite native tags and simultaneous Gauss chart incidence accounting. -/

noncomputable section

namespace PaperI.GaussVolume

open Filter MeasureTheory Set OrderMSlice OrderMIncidence OriginalHaarWindowMeasures
open GaussAtlas GaussScaleConversion
open BinaryExternalJetTransport (Tangent)
open scoped ENNReal Topology

def chartCatalogue (k : ℕ) (hk : 1≤2*k) (w : Bool) (Q L W c B ε : ℝ) : Finset (GaussData (2*k)) :=
  if w then finiteGaussStripCatalogue (2*k) hk Q L W c B ε
  else finiteGaussPrefixCatalogue k (2*k) hk Q L W c B ε

def invertibleChartCatalogue {k : ℕ} (cat : Finset (GaussData (2*k))) : Finset (GaussData (2*k)) := by
  classical
  exact cat.filter (fun d => ∃ R : Tangent ≃L[ℝ] Tangent,
    fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent))

abbrev NativeTag {k : ℕ} (cat : Finset (GaussData (2*k))) :=
  {d // d∈invertibleChartCatalogue cat}

theorem NativeTag.exists_reference {k : ℕ} {cat : Finset (GaussData (2*k))} (d : NativeTag cat) :
    ∃ R : Tangent ≃L[ℝ] Tangent, fixedGaussReference (2*k) d.val = (R : Tangent →L[ℝ] Tangent) := by
  classical
  have hd := d.property
  unfold invertibleChartCatalogue at hd
  exact (Finset.mem_filter.mp hd).2

def NativeTag.reference {k : ℕ} {cat : Finset (GaussData (2*k))} (d : NativeTag cat) :
    Tangent ≃L[ℝ] Tangent := d.exists_reference.choose

theorem NativeTag.reference_eq {k : ℕ} {cat : Finset (GaussData (2*k))} (d : NativeTag cat) :
    fixedGaussReference (2*k) d.val = (d.reference : Tangent →L[ℝ] Tangent) :=
  d.exists_reference.choose_spec

theorem NativeTag.mem_catalogue {k : ℕ} {cat : Finset (GaussData (2*k))} (d : NativeTag cat) :
    d.val∈cat := by
  classical
  have hd := d.property
  unfold invertibleChartCatalogue at hd
  exact (Finset.mem_filter.mp hd).1

def NativeTag.of_mem {k : ℕ} {cat : Finset (GaussData (2*k))} {d : GaussData (2*k)}
    (hd : d∈cat) (R : Tangent ≃L[ℝ] Tangent)
    (hR : fixedGaussReference (2*k) d=(R : Tangent →L[ℝ] Tangent)) : NativeTag cat := by
  classical
  refine ⟨d,?_⟩
  unfold invertibleChartCatalogue
  exact Finset.mem_filter.mpr ⟨hd,⟨R,hR⟩⟩

theorem NativeTag.of_mem_reference {k : ℕ} {cat : Finset (GaussData (2*k))} {d : GaussData (2*k)}
    (hd : d∈cat) (R : Tangent ≃L[ℝ] Tangent)
    (hR : fixedGaussReference (2*k) d=(R : Tangent →L[ℝ] Tangent)) :
    (NativeTag.of_mem hd R hR).reference=R := by
  apply ContinuousLinearEquiv.ext
  funext x
  have he := (NativeTag.of_mem hd R hR).reference_eq.symm.trans hR
  exact DFunLike.congr_fun he x

theorem NativeTag.centered {k : ℕ} {hk : 1≤2*k} {w : Bool} {Q L W c B ε : ℝ}
    (d : NativeTag (chartCatalogue k hk w Q L W c B ε)) : fixedGaussSeed k (2*k) d.val 0=0 := by
  have h := d.mem_catalogue
  cases w with
  | false =>
    apply finiteGaussPrefixCatalogue_centered
    exact h
  | true =>
    apply finiteGaussStripCatalogue_centered
    exact h

theorem nativeTag_card_bound {k : ℕ} (cat : Finset (GaussData (2*k))) :
    Fintype.card (NativeTag cat)≤cat.card := by
  classical
  rw [Fintype.card_coe]
  unfold invertibleChartCatalogue
  exact Finset.card_filter_le _ _

theorem chartCatalogue_count {k : ℕ} (hk : 1≤2*k) (b A : ℕ) {P Q B L W : ℝ}
    (hP : 2≤P) (hQ : 0≤Q) (hB : 0≤B) (hQP : Q≤P^b) (hBP : B≤P^b)
    (hW : 1≤W) (hWL : W≤L) (w : Bool) :
    let ε := (P^A)⁻¹
    let c := ε/2
    (Fintype.card (NativeTag (chartCatalogue k hk w Q L W c B ε)):ℝ)≤
      P^(2+(b+A+3)*(2*k+4))*(L/W)^(if w then 2*(k:ℝ) else (k:ℝ)) := by
  intro ε c
  have hP1 : 1≤P := by linarith
  have hL : 0<L := (by linarith : 0<W).trans_le hWL
  have hK : 0<L/W := div_pos hL (by linarith)
  have hC : (Fintype.card (NativeTag (chartCatalogue k hk w Q L W c B ε)):ℝ)≤
      ((chartCatalogue k hk w Q L W c B ε).card:ℝ) := by exact_mod_cast nativeTag_card_bound _
  refine hC.trans ?_
  cases w with
  | false =>
    simp only [chartCatalogue,Bool.false_eq_true,if_false,Real.rpow_natCast]
    refine (finiteGaussPrefixCatalogue_count_power k (2*k) hk b A hP hQ hB hQP hBP hW hWL).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_right₀ hP1
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  | true =>
    have he : 2*(k:ℝ)=((2*k:ℕ):ℝ) := by norm_num
    simp only [chartCatalogue,if_true,he,Real.rpow_natCast]
    exact finiteGaussStripCatalogue_count_power (2*k) hk b A hP hQ hB hQP hBP hW hWL

def gaussRawBoxWidth (k m : ℕ) (w : Bool) (L W : ℝ) : ℝ :=
  if w then L^(-G k m-Delta k m+2*(k:ℝ))*W^(-G k m+Delta k m+(k:ℝ)^2)
  else L^(-G k m+(k:ℝ))*W^(-G k m+(k:ℝ)*((k:ℝ)+1))

theorem gaussRawBoxWidth_pos (k m : ℕ) (w : Bool) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    0<gaussRawBoxWidth k m w L W := by
  cases w <;> simp [gaussRawBoxWidth] <;> positivity

/-- The fixed symbolic prefactors incurred by the ordinary coefficient area
formula, the rectangular row box, and the Gauss point area. -/
def gaussMassCost (k j b d h f p : ℕ) : ℕ :=
  4*k.factorial^4+4*j+h+f+d+(b+1)*(dimension k-4)+p

theorem gauss_numeric_tag_mass {k j b d h f p N : ℕ} {P U K : ℝ} {a candidate mass : ℝ≥0∞}
    (hP : 2≤P) (hU : 0≤U)
    (hN : (N:ℝ)≤P^f) (hA : candidate≤a*ENNReal.ofReal (P^p*K))
    (hmass : mass≤(ENNReal.ofReal (4*(k.factorial:ℝ)^4*(P^j)^4)*
      ENNReal.ofReal (P^h)*(N:ℝ≥0∞)*ENNReal.ofReal (P^d))*
      ENNReal.ofReal ((2*P^b)^(dimension k-4)*U)*candidate) :
    mass≤ENNReal.ofReal (P^(gaussMassCost k j b d h f p)*(U*K))*a := by
  have hP0 : 0≤P := by linarith
  have hP1 : 1≤P := by linarith
  let q := 4*k.factorial^4
  have hq : (4*(k.factorial:ℝ)^4)≤P^q := by
    have hqCast : (q:ℝ)=4*(k.factorial:ℝ)^4 := by dsimp [q]; norm_num
    rw [← hqCast]
    exact (by exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le : (q:ℝ)≤2^q).trans
      (pow_le_pow_left₀ (by norm_num) hP _)
  have hJ : 4*(k.factorial:ℝ)^4*(P^j)^4≤P^(q+4*j) := by
    rw [pow_add, show 4*j=j*4 by omega, pow_mul P j 4]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have hBox : (2*P^b)^(dimension k-4)*U≤P^((b+1)*(dimension k-4))*U := by
    rw [pow_mul P (b+1), pow_succ P b]
    apply mul_le_mul_of_nonneg_right _ hU
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have hNE : (N:ℝ≥0∞)≤ENNReal.ofReal (P^f) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hN
  calc
    _ ≤ (ENNReal.ofReal (P^(q+4*j))*ENNReal.ofReal (P^h)*
        ENNReal.ofReal (P^f)*ENNReal.ofReal (P^d)) *
        ENNReal.ofReal (P^((b+1)*(dimension k-4))*U)*(a*ENNReal.ofReal (P^p*K)) :=
      hmass.trans (by gcongr)
    _ = (ENNReal.ofReal (P^(q+4*j))*ENNReal.ofReal (P^h)*
        ENNReal.ofReal (P^f)*ENNReal.ofReal (P^d) *
        ENNReal.ofReal (P^((b+1)*(dimension k-4))*U)*ENNReal.ofReal (P^p*K))*a := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      change _ = P^(q+4*j+h+f+d+(b+1)*(dimension k-4)+p)*(U*K)
      simp only [pow_add P]
      ring

theorem gauss_candidate_ratio (e C : ℕ) {P L W : ℝ}
    (hP : 2≤P) (hW : 1≤W) (hWL : W≤L) :
    let a₀ := ENNReal.ofReal (L*W/(2*P^C))
    volume (gaussIncidenceCandidate ((2*P^e+2)*L))≤a₀*ENNReal.ofReal (P^(2*e+C+7)*(L/W)) := by
  intro a₀
  have hP1 : 1≤P := by linarith
  have hP0 : 0<P := by linarith
  have hW0 : 0<W := by linarith
  have hL0 : 0<L := hW0.trans_le hWL
  have hP2 : (4:ℝ)≤P^2 := by
    exact (show (4:ℝ)=(2:ℝ)^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hP _)
  have he : 1≤P^e := one_le_pow₀ hP1
  have hR : 2*P^e+2≤P^(e+2) := by
    rw [pow_add P e 2]
    calc
      _ ≤ P^e*4 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hP2 (by positivity)
  have hπ : Real.pi≤P^2 := Real.pi_le_four.trans hP2
  rw [gaussIncidenceCandidate_volume (by positivity)]
  change _ ≤ ENNReal.ofReal (L*W/(2*P^C))*ENNReal.ofReal (P^(2*e+C+7)*(L/W))
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hQ : Real.pi*((2*P^e+2)*L)^2≤P^(2*e+6)*L^2 := by
    rw [show 2*e+6=2+(e+2)*2 by omega, pow_add P 2, pow_mul P (e+2), mul_pow, mul_assoc]
    exact mul_le_mul hπ
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR _) (by positivity))
      (by positivity) (by positivity)
  refine hQ.trans ?_
  have hRatio : L*W/(2*P^C)*(P^(2*e+C+7)*(L/W)) = P^(2*e+6)*L^2*(P/2) := by
    rw [show 2*e+C+7=(2*e+6)+C+1 by omega, pow_add P ((2*e+6)+C) 1, pow_add P (2*e+6) C, pow_one]
    have hC : P^C≠0 := pow_ne_zero _ hP0.ne'
    field_simp [hW0.ne',hC]
    <;> ring
  rw [hRatio]
  exact le_mul_of_one_le_right (by positivity) (by linarith)

/-- Exact majority split after all selected endpoints have been placed in their
literal finite native readout boxes. -/
theorem gauss_volume_with_native_chart_membership
    {k m : ℕ} (hk : 6≤k) (hm : 2≤m) (hmk : m≤k/2)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (b₀ A j b d h p : ℕ) :
    ∃ C : ℕ, ∀ {P Q Bref L W : ℝ}, 2≤P → 0≤Q → 0≤Bref → Q≤P^b₀ → Bref≤P^b₀ →
      1≤W → W≤L →
    let ε := (P^A)⁻¹
    let c := ε/2
    let Tag := fun w => NativeTag (chartCatalogue k (by omega) w Q L W c Bref ε)
    let hk' : m+1≤k := by omega
    ∀ (E : Set (CoefficientSpace k)) (good : Set (PhysicalCoordinates k))
      (chosen : Bool → Set (PhysicalCoordinates k)) (a₀ : ℝ≥0∞),
      a₀≠0 → a₀≠∞ →
      (∀ F∈E, a₀≤(volume : Measure Center) {v | (F,v)∈good}) →
    ∀ (candidate : Set Center), MeasurableSet candidate →
      volume candidate≤a₀*ENNReal.ofReal (P^p*(L/W)) →
    ∀ (window : Set (CoefficientSpace k)), MeasurableSet window →
      (∀ J g₀, subgroupHaar .H (orbitCosetWindow .H window J g₀ true)≤ENNReal.ofReal (P^h)) →
      (∀ q∈good, ∃ (g : Fin 6→ℝ) (w : Bool) (tag : Tag w), q∈chosen w ∧ q.2=![g 0,g 5] ∧
        (∀ i, originalUpperCoefficientPullback q.1 g (rowIndex .gauss hm hk' i)=0) ∧
        q.2∈candidate ∧ q.1∈window ∧
        (splitCoefficients (rowIndex .gauss hm hk') (originalUpperCoefficientPullback q.1 g)).1 ∈
          gaussFixedTagDomain hm hk' hmk w tag.val tag.reference (P^b) (P^d)⁻¹ (P^j) L W) →
    ∃ Eg Ew : Set (CoefficientSpace k), Eg∪Ew=E ∧
      (∀ F∈Eg, ∃ v, (F,v)∈chosen false) ∧ (∀ F∈Ew, ∃ v, (F,v)∈chosen true) ∧
      volume Eg≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaGrid k))) ∧
      volume Ew≤ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaWeighted k m))) := by
  obtain ⟨N,hN⟩ := gaussFixedTag_uniform_fibers hm (by omega) hmk hCell hHardt hQE
  let massCost := gaussMassCost k j b d h N p
  let countCost := 2+(b₀+A+3)*(2*k+4)
  let commonCost := max massCost countCost
  refine ⟨2*commonCost+1,?_⟩
  intro P Q Bref L W hP hQ hBr hQP hBP hW hWL ε c Tag hk' E good chosen a₀ ha haTop hGood candidate hCand
    hRatio window hWin hHaar hEndpoints
  let image (w : Bool) (tag : Tag w) :=
    gaussFixedTagImage hm hk' hmk w tag.val tag.reference (P^b) (P^d)⁻¹ (P^j) L W candidate window
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hW0 : 0<W := by linarith
  have hL0 : 0<L := hW0.trans_le hWL
  have hK0 : 0<L/W := div_pos hL0 hW0
  have hNum : (N:ℝ)≤P^N := by
    exact (by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le : (N:ℝ)≤2^N).trans
      (pow_le_pow_left₀ (by norm_num) hP _)
  have hTag (w : Bool) : (Fintype.card (Tag w):ℝ)≤P^commonCost*(L/W)^(if w then 2*(k:ℝ) else (k:ℝ)) := by
    apply (chartCatalogue_count (by omega) b₀ A hP hQ hBr hQP hBP hW hWL w).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (le_max_right _ _)) (by positivity)
  let selected (w : Bool) (tag : Tag w) := image w tag ∩ chosen w
  have hCover : good⊆(⋃ i,selected false i)∪(⋃ i,selected true i) := by
    intro q hq
    obtain ⟨g,w,t,hCh,hpt,hrows,hC,hWin',hU⟩ := hEndpoints q hq
    have hi : q∈image w t := by
      rcases q with ⟨F,v⟩
      change v=![g 0,g 5] at hpt
      subst v
      exact gaussTagIncidence_forward (rowIndex .gauss hm hk') F g _ _ _ hrows hU hC hWin'
    cases w
    · exact Or.inl (mem_iUnion.mpr ⟨t,hi,hCh⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨t,hi,hCh⟩)
  have hMass (w : Bool) (tag : Tag w) :
      volume (image w tag)≤ENNReal.ofReal (P^commonCost*(gaussRawBoxWidth k m w L W*(L/W)))*a₀ := by
    have hcenter := NativeTag.centered tag
    have hδ : 0<(P^d)⁻¹ := inv_pos.mpr (pow_pos hP0 _)
    have hM := gaussFixedTag_joint_measure hm hk' hmk w tag.val tag.reference hcenter (P^b) (P^d)⁻¹
      (P^j) L W hδ (by positivity) candidate hCand window hWin (volume candidate) le_rfl
      (ENNReal.ofReal (P^h)) hHaar N (hN w tag.val tag.reference hcenter (P^b) (P^d)⁻¹ (P^j) L W hδ)
    rw [inv_inv,gaussVolumeBoxOnFree_volume hk hm hk' hmk w (by positivity) hL0 hW0] at hM
    have hRaw : (if w then L^(-GaussExponentMargins.G k m-GaussExponentMargins.Delta k m+2*(k:ℝ))*
          W^(-GaussExponentMargins.G k m+GaussExponentMargins.Delta k m+(k:ℝ)^2)
        else L^(-GaussExponentMargins.G k m+(k:ℝ))*W^(-GaussExponentMargins.G k m+(k:ℝ)*((k:ℝ)+1))) =
        gaussRawBoxWidth k m w L W := rfl
    rw [hRaw] at hM
    have hU := gaussRawBoxWidth_pos k m w hL0 hW0
    refine (gauss_numeric_tag_mass hP hU.le hNum hRatio hM).trans ?_
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (le_max_left _ _)) (mul_nonneg hU.le hK0.le)
  have hMass' (w : Bool) (tag : Tag w) := (measure_mono (inter_subset_left : selected w tag⊆image w tag)).trans (hMass w tag)
  let Eg := E∩{F | a₀/2≤(volume : Measure Center) {v | (F,v)∈good∩⋃ i,selected false i}}
  let Ew := E∩{F | a₀/2≤(volume : Measure Center) {v | (F,v)∈good∩⋃ i,selected true i}}
  obtain ⟨hEq,hEg,hEw⟩ := gauss_majority_volume_of_fixed_tag_mass hk hm (by omega) hP hW hWL commonCost
    E good a₀ ha haTop hGood (selected false) (selected true) hCover (hTag false) (hTag true)
    (hMass' false) (hMass' true)
  have hUse (w : Bool) (F : CoefficientSpace k)
      (hF : a₀/2≤(volume : Measure Center) {v | (F,v)∈good∩⋃ i,selected w i}) :
      ∃ v, (F,v)∈chosen w := by
    have hM : (volume : Measure Center) {v | (F,v)∈good∩⋃ i,selected w i}≠0 :=
      ((ENNReal.half_pos ha).trans_le hF).ne'
    obtain ⟨v,hv⟩ := nonempty_of_measure_ne_zero hM
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv.2
    exact ⟨v,hi.2⟩
  exact ⟨Eg,Ew,hEq,(fun F hF => hUse false F hF.2),(fun F hF => hUse true F hF.2),hEg,hEw⟩

end PaperI.GaussVolume
