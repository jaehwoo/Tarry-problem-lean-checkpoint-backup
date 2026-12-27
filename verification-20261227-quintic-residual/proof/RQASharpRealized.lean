import RQMarginCore
import RQACubicReady
import RQAConvert
import RQASum
import RQATransport
import DTagScale
import RQAUnion

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart

variable {B H σ : ℝ}

theorem signed_spacing {L : ℝ} (h5 : B^5 ≤ L) (hB : 8 ≤ B) (hH : B ≤ H) (hs : σ*σ = 1) :
    0 < L ∧ 0 < H/L ∧ H/L*4 ≤ H/2 ∧ 8*(H/L)*B^2 ≤ B⁻¹*H ∧ |σ*(H/L)| = H/L := by
  have b : 1 ≤ B := by linarith
  have h : 0 < H := by linarith
  have b0 : 0 < B := by linarith
  have h8 := (hB.trans (le_self_pow₀ b (by decide : 5 ≠ 0))).trans h5
  have l0 : 0 < L := by linarith only [h8]
  have h8' : 8*B^3 ≤ L := by
    calc
      _ ≤ B*B^3 := by gcongr
      _ = B^4 := by ring
      _ ≤ _ := (pow_le_pow_right₀ b (by decide : 4 ≤ 5)).trans h5
  refine ⟨l0,div_pos h l0,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ l0 (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left h8 h.le]
  · rw [← mul_div_assoc,div_mul_eq_mul_div,inv_mul_eq_div,div_le_div_iff₀ l0 b0]
    nlinarith only [mul_le_mul_of_nonneg_left h8' h.le]
  · have he : |σ| = 1 := by
      rw [← sq] at hs
      rcases sq_eq_one_iff.mp hs with h'|h' <;> simp [h']
    rw [abs_mul,he,one_mul,abs_of_pos (div_pos h l0)]

#print axioms signed_spacing


theorem choose_exponents (k : Model → ℕ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ ∀ P : ℝ, 2 ≤ P → 8 ≤ P^n ∧
      ∀ c, (P^n)⁻¹ ≤ ((P^(k c))⁻¹)^2/16384 := by
  let m := Finset.univ.sup k
  let n := max n₀ (m*2+14)
  have hn : m*2+14 ≤ n := le_max_right _ _
  refine ⟨n,le_max_left _ _,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  constructor
  · calc
      (8:ℝ) = 2^3 := by norm_num
      _ ≤ P^3 := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ P^n := pow_le_pow_right₀ h1 (by omega)
  intro c
  have hk : k c ≤ m := Finset.le_sup (f:=k) (Finset.mem_univ c)
  have h : (P^(k c))^2*16384 ≤ P^n := by
    calc
      _ ≤ (P^(k c))^2*P^14 := mul_le_mul_of_nonneg_left
        ((by norm_num : (16384:ℝ) ≤ 2^14).trans (pow_le_pow_left₀ (by norm_num) hP _))
        (sq_nonneg _)
      _ ≤ P^n := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h1 (by omega)
  rw [inv_pow,div_eq_mul_inv,← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h

theorem absorb_a (E : ℝ) (n : ℕ) :
    ∃ s : ℕ, ∀ P : ℝ, 2 ≤ P →
      16 * (P^E*((P^n)^4800)^6) * ((P^n)^12)^13 ≤ P^s := by
  obtain ⟨e,he⟩ := exists_nat_ge E
  refine ⟨4 + (e + n*4800*6) + n*12*13,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  have hE : P^E ≤ P^e := (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq
    (Real.rpow_natCast P e)
  have hc : (16:ℝ) ≤ P^4 := by
    exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hP _)
  rw [pow_add,pow_add,pow_add,pow_mul P (n*4800),pow_mul P n 4800,
    pow_mul P (n*12),pow_mul P n 12]
  gcongr

#print axioms choose_exponents
#print axioms absorb_a
end PaperII.RAChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart

open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)

def Realized (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 5) :=
  PathInput H K B p σ J ∧ σ*σ = 1 ∧ Valid B p

def band (H K B : ℝ) (g : RefRates) (σ : ℝ) : Set (CoefficientSpace 5) :=
  {J | ∃ p, Realized H K B p σ J ∧ large H B p = large H B g ∧
    index (p.U H) = index (g.U H) ∧ index (p.W H) = index (g.W H)}

variable {H K B P σ β : ℝ} {n : ℕ}

def Transfers (n : ℕ) (P β : ℝ) (k : Model → ℕ) :=
  ∀ (c : Model) (Δ : ℝ) (p : Tuple (c.m-1)), Signed c (k c) n P Δ p → Alternative 5 P Δ β p

theorem make_frames (c : Model) (k : Model → ℕ) (g : RefRates) (L G : ℝ)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hH : B ≤ H)
    (hs : σ*σ = 1) (hl : B^5 ≤ L)
    (hk : ∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384) (ht : Transfers n P β k)
    (hready : ∀ p, Valid B p → large H B p = large H B g →
      g.U H ≤ 2*p.U H → g.W H ≤ 2*p.W H → Ready c p (σ*(H/L)) B (G/B^4800)) :
    Frames (c.m-1) P K β (B^4800) G H (g.U H) (g.W H) (B^6) (band H K B g σ) := by
  obtain ⟨_,h1,h2,h3,_⟩ := signed_spacing hl hB hH hs
  refine ⟨fun i => σ*(H/L)*((i.val:ℝ)+1),?_⟩
  rintro J ⟨p,⟨hp,_,hv⟩,he,hu,hw⟩
  have u (r : RefRates) : 1 ≤ r.U H := le_max_left _ _
  have v (r : RefRates) : 1 ≤ r.W H := le_max_left _ _
  have ready := hready p hv he (twice (u g) (u p) hu.symm) (twice (v g) (v p) hw.symm)
  obtain ⟨l,h,hw',hd,hh⟩ := convert_path c (k c) n hP hB (by linarith : 1 ≤ H) hn (hk c)
    (u g) (v g) (twice (u p) (u g) hu) (twice (v p) (v g) hw) h1 h2 h3 hp hv ready
  exact ⟨l,h,hw',ht c _ _ hd,hh⟩

theorem band_frames (k : Model → ℕ) (g : RefRates)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hH : B ≤ H) (hs : σ*σ = 1)
    (hk : ∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384) (ht : Transfers n P β k) :
    Frames (if large H B g then 2 else 3) P K β (B^4800)
      (if large H B g then H^47*(g.U H)^90*(g.W H)^53 else H^130)
      H (g.U H) (g.W H) (B^6) (band H K B g σ) := by
  have h : 1 ≤ H := by linarith
  cases he : large H B g
  · have hl : B^5 ≤ B^24 := pow_le_pow_right₀ (by linarith) (by decide)
    refine make_frames .Pa k g (B^24) (H^130) hP hB hn hH hs hl hk ht ?_
    intro p hv hq _ _
    exact parabolic_ready hB h hv (hq.trans he) (signed_spacing hl hB hH hs).2.2.2.2
  · refine make_frames .Ce k g (B^5) (H^47*(g.U H)^90*(g.W H)^53)
      hP hB hn hH hs le_rfl hk ht ?_
    intro p hv hq hu hw
    exact cubic_ready hB h hv (hq.trans he) (signed_spacing le_rfl hB hH hs).2.2.2.2
      (le_max_left _ _) (le_max_left _ _) hu hw

#print axioms make_frames
#print axioms band_frames
end PaperII.RAChart
end

/-! II1228–1273. Select all exponents before the level and the family.
A single representative supplies the scale in each occupied band. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart

theorem regime {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H) (g : RefRates) :
    if large H B g then H ≤ g.U H * g.W H else g.U H * g.W H ≤ B^12*H := by
  split
  next he =>
    simp [large] at he
    exact (le_mul_of_one_le_left (by linarith : 0 ≤ H) (one_le_pow₀ hB)).trans he.le
  next he => simpa [large] using he

theorem sharp_realized (hTable : PaperII.RChart.CorrectTable) (f n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ∀ {P H : ℝ} {Y : Set (CoefficientSpace 5)},
      2 ≤ P → P^n ≤ H → (∀ J ∈ Y, ∃ p σ, Realized H (P^f) (P^n) p σ J) →
      coefficientMeasure 5 Y ≤ ENNReal.ofReal (P^s * H^(-(89:ℝ))) := by
  obtain ⟨k,hk⟩ := all_margins hTable
  obtain ⟨n,hn,hn'⟩ := choose_exponents k n₀
  obtain ⟨t,ht⟩ := signed_transport n
  obtain ⟨E,_,he⟩ := volume_union f t (n*6)
  obtain ⟨s,hs⟩ := absorb_a E n
  refine ⟨n,s,hn,?_⟩
  intro P H Y hP hH hY
  obtain ⟨hB,hk'⟩ := hn' P hP
  have hb : 1 ≤ P^n := by linarith
  have h0 := zero_lt_one.trans_le (hb.trans hH)
  have h := hb.trans hH
  have hK : (P^f : ℝ) ≤ P^(f:ℝ) := by rw [Real.rpow_natCast]
  have ht' : Transfers n P t k := fun c Δ p =>
    ht P t hP le_rfl c (k c) Δ p (hk c)
  obtain ⟨m,g,σ,hr,hcard,hcov⟩ := finite_grouping Y (Realized H (P^f) (P^n))
    (large H (P^n)) (fun p => p.U H) (fun p => p.W H) hY
    (fun _ _ _ hz => ⟨hz.2.1,bounded hB h hz.2.2⟩)
  have h6 := hB.trans (le_self_pow₀ hb (by decide : 6 ≠ 0))
  have hc : ((P^n)^6)^80 ≤ (P^n)^4800 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb (by decide)
  refine (he (Y:=Y) Finset.univ (fun i => large H (P^n) (g i)) (fun i => (g i).U H)
    (fun i => (g i).W H) (fun i => band H (P^f) (P^n) (g i) (σ i))
    hP (by positivity) hK h6 (pow_mul P n 6).symm.le hc h (one_le_pow₀ hb (n:=12))
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _) (fun i _ => regime hb h (g i))
    ?_ hcard ?_).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hs P hP) (by positivity)))
  · intro i _
    obtain ⟨_,_,hσ,_⟩ := hr i
    exact band_frames k (g i) hP hB rfl hH hσ hk' ht'
  · simpa only [Finset.mem_univ,Set.iUnion_true] using hcov

#print axioms regime
#print axioms sharp_realized
end PaperII.RAChart
end
