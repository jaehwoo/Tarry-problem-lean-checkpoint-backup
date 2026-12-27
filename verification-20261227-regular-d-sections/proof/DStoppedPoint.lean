import DThreshold

/-! I1502–1514 and II806–812. Use the actual closed ordinary slot for the
suprema, and evaluate the normalized rates at any point of that slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.OriginalPiecePacking PaperI.ShellAssembly PaperI.RegularSectionDifferential
open PaperI.RegularArcExpressions PaperI.CorrectionMotion PaperI.RegularJointOrbit
open scoped Topology
namespace PaperII.DChart

variable {K M : ℝ} {b : Five 4} {q : Fin 5 → ℝ}

def rateSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 4) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
  (2:ℝ)^e * sSup ((fun y => |slotRate A j h x y i|) '' I)

def mixedSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 4) (e : ℕ) (I : Set ℝ) (i : Fin 3) :=
  (2:ℝ)^e * sSup ((fun y => |extrasAt A j h x y i|) '' I)

private theorem span_of_bound {g : ℝ → ℝ} {y B H : ℝ} {I : Set ℝ} (hy : y ∈ I)
    (hH : 0 ≤ H) (hg : ∀ s ∈ I, |g s| ≤ B*|g y|) :
    Span B H (g y) (H*sSup ((fun s => |g s|) '' I)) := by
  let S := (fun s => |g s|) '' I
  have hu : B*|g y| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact hg s hs
  have hm : |g y| ∈ S := ⟨y,hy,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) hH,?_⟩
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) hH

variable {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count} {t : Fin ((A.T j h).n+1)}
    {x : Base 4} {r e : ℕ} {U B : ℝ} {I : Set ℝ}

theorem AllJets.rate_span (ha : AllJets A j h x r U e I) (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (i : Fin 6) :
    Span B ((2:ℝ)^e) (slotRate A j h x y i) (rateSpan A j h x e I i) := by
  apply span_of_bound (g:=fun s => slotRate A j h x s i) hy (by positivity)
  intro s hs
  have hb := ha.rates i y hy 0 (Nat.zero_le _) s hs
  rw [pow_zero,one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))

theorem AllJets.mixed_span (ha : AllJets A j h x r U e I) (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (i : Fin 3) :
    Span B ((2:ℝ)^e) (extrasAt A j h x y i) (mixedSpan A j h x e I i) := by
  apply span_of_bound (g:=fun s => extrasAt A j h x s i) hy (by positivity)
  intro s hs
  have hb := ha.mixed i y hy 0 (Nat.zero_le _) s hs
  rw [pow_zero,one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))

private theorem controlled_sheet (A : Sheet b K M q) (x : Base 4) (j : Fin 6)
    (hK : 1 ≤ K) : Controlled (A.F j) x (Wbound 4 b.1 K) := by
  intro g hg
  have hi : Inside b.2 b.1.index.succAbove (2*K) (atFrame (Sum.elim x g)) :=
    (A.sub j hg).1.2
  have hs : Inside b.2 b.1.index.succAbove (2*K)
      (augmentedPullback ((augmentedStateCoordinates 4).symm x) g) := by
    simpa only [atFrame,Function.comp_def,Sum.elim_inl,Sum.elim_inr] using hi
  have hk := zero_lt_one.trans_le hK
  unfold Wbound
  rw [add_mul,one_mul]
  exact ⟨fun i l => (inverse_entry hs i l).trans (le_add_of_nonneg_right (by positivity)),
    fun i => (omitted_entry hs.1 (b.2 i) b.1.index).trans (le_add_of_nonneg_left (by positivity))⟩

theorem signed_rate_bound (hest : SlotEstimate A j h t x r U e I) (hK : 1 ≤ K)
    (y : ℝ) (hy : y ∈ I) (i : Fin 6) : |slotRate A j h x y i| ≤ 1+5*(Wbound 4 b.1 K)^2 := by
  let g := path (A.F j) h x
  have hm := hest.gap hy
  have he : g =ᶠ[𝓝 y] sheetPath A j h x := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
    exact indicator_of_mem (((A.T j h).range t (A.F j).hM x).2.2 s hs) _
  have hh := sheet_body_bound (A.F j) h (A.T j h) t x (wbound_ge 4 b.1 hK)
    (controlled_sheet A x j hK) hm
  have h1 := (norm_le_pi_norm (originalAffineBodyCoordinates (g y) (deriv g y)) i).trans hh
  rw [Real.norm_eq_abs,he.self_of_nhds,he.deriv_eq] at h1
  rw [slotRate,hest.rate y hy,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (hest.clock y hy))).mpr h1

theorem AllJets.stopped_point (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hb : b.1.index = 3) (hK : 1 ≤ K)
    (hr : 1 ≤ r) (hU0 : 0 ≤ U)
    (hB : let C := 1+5*(Wbound 4 b.1 K)^2
          C + C^2 + 2*U^2*C ≤ B)
    (y : ℝ) (hy : y ∈ I)
    (hsig : 1 ≤ B*|slotRate A j h x y 0| ∨ 1 ≤ B*|slotRate A j h x y 5| ∨
      1 ≤ B*|extrasAt A j h x y 2|) :
    StoppedPoint B ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y) := by
  let a := slotRate A j h x y
  let v := extrasAt A j h x y
  let p := ratePrime A j h x y
  let C := 1+5*(Wbound 4 b.1 K)^2
  let H := (2:ℝ)^e
  have hC : 0 ≤ C := by unfold C; positivity
  have h0 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have h1 : 0 < H := zero_lt_one.trans_le h0
  have h2 : 0 ≤ 2*U^2*C := by positivity
  have h3 : C + C^2 + 2*U^2*C ≤ B := hB
  have h4 : 0 ≤ C^2 := sq_nonneg C
  have haz (i : Fin 6) : |a i| ≤ C := signed_rate_bound hest hK y hy i
  have hp (i : Fin 6) : H * |p i| ≤ 2*U^2*C := by
    have hpi := ha.rates i y hy 1 hr y hy
    rw [pow_one] at hpi
    calc
      _ ≤ H * ((2*U/H)*(U*C)) := mul_le_mul_of_nonneg_left
        (hpi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (haz i) hU0)
          (by positivity))) h1.le
      _ = _ := by field_simp; ring
  have hp' (i : Fin 6) : |p i| ≤ 2*U^2*C :=
    (le_mul_of_one_le_left (abs_nonneg _) h0).trans (hp i)
  have hv0 : v 0 = a 0 + p 1 := rfl
  have hv1 : v 1 = a 5 - p 4 := rfl
  have hv2 : v 2 = a 2 - a 1*a 4 := rfl
  refine ⟨?_,fun i => (haz i).trans (by linarith only [h3,h4,h2]),?_,?_,?_,hsig⟩
  · rw [← hb]
    exact hest.normalized y hy
  · intro i
    change |v i| ≤ B
    fin_cases i
    · change |v 0| ≤ B
      rw [hv0]
      exact (abs_add_le _ _).trans (by linarith only [haz 0,hp' 1,h3,h4])
    · change |v 1| ≤ B
      rw [hv1]
      exact (abs_sub _ _).trans (by linarith only [haz 5,hp' 4,h3,h4])
    · change |v 2| ≤ B
      rw [hv2]
      have hm : |a 1*a 4| ≤ C^2 := by
        rw [abs_mul,sq]
        exact mul_le_mul (haz 1) (haz 4) (abs_nonneg _) hC
      exact (abs_sub _ _).trans (by linarith only [haz 2,hm,h3,h2])
  · change H*|a 0 - v 0| ≤ B
    rw [hv0,sub_add_cancel_left,abs_neg]
    linarith only [hp 1,hC,h3,h4]
  · change H*|a 5 - v 1| ≤ B
    rw [hv1,sub_sub_cancel]
    linarith only [hp 4,hC,h3,h4]

#print axioms AllJets.rate_span
#print axioms AllJets.mixed_span
#print axioms signed_rate_bound
#print axioms AllJets.stopped_point
end PaperII.DChart
