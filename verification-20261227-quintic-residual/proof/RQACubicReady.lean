import VSection
import RQAParab
import RQSigned
import TRescale

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.RAChart

def Centre (c : Model) (δ a d e f : ℝ) : Prop :=
  (c = .Pa ∧ a = 2 ∧ |d| ≤ δ ∧ e = 1 ∧ |f| ≤ 1) ∨
  (c = .Ce ∧ a = 1 ∧ d = 1 ∧ |e| ≤ δ ∧ f = 1)

theorem node_mem (c : Model) (i : Fin c.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have hm : c.m ≤ 5 := by cases c <;> decide
  have hi : i.val ≤ 4 := by omega
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩

theorem normalize (c : Model) {a D E F δ ε : ℝ} {g : ℝ → Gp} {d e f : ℝ → ℝ}
    (he : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 < δ) (hsmall : δ ≤ ε^2/16384)
    (hz : g 0 = 0) (hg : System g a d e f) (hc : Centre c δ a D E F)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, Rel δ (d t) D ∧ Rel δ (e t) E ∧ Rel δ (f t) F) :
    Close c ε 8 (fun i => g i.val) := by
  have h2 : 544*δ ≤ ε := by nlinarith only [hsmall,h1,he,hδ]
  have hd : δ ≤ 1 := by linarith
  have hone {x : ℝ} (hx : Rel δ x 1) : |x-1| ≤ δ := by
    simpa only [DChart.Rel,abs_one,mul_one] using hx
  rcases hc with ⟨rfl,rfl,hD,rfl,hF⟩ | ⟨rfl,rfl,rfl,hE,rfl⟩
  · intro i
    obtain ⟨h0,hb',hc',hd',he',hf⟩ := parab_flow hδ hz hg (by
      intro t ht
      obtain ⟨x,y,z⟩ := hb t ht
      exact ⟨(x.bound hd).trans (by linarith only [hD]),hone y,
        (z.bound hd).trans (by linarith only [hF])⟩) _ (node_mem .Pa i)
    exact ⟨by simpa only [h0,sub_self,abs_zero] using he.le,
      hb'.trans (by linarith only [hsmall,hδ]),hc'.trans h2,
      hd'.trans (by linarith only [hsmall,hδ]),he'.trans (by linarith only [h2,hδ]),hf⟩
  · intro i j
    obtain ⟨h0,hb',hc',hd',he',hf⟩ := cubic_flow hδ hd hz hg (by
      intro t ht
      obtain ⟨x,y,z⟩ := hb t ht
      exact ⟨hone x,(y.bound hd).trans (by linarith only [hE]),hone z⟩) _ (node_mem .Ce i)
    fin_cases j <;> simp [modelStates,modelStatesQ,normalizedStateQ,h0] <;>
      linarith only [he,h2,hδ,hb',hc',hd',he',hf]

#print axioms node_mem
#print axioms normalize
end PaperII.RAChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.RAChart

open PaperII.FChart (fInverse)

def Ready (c : Model) (p : RefRates) (w B Δ : ℝ) :=
  ∃ x y z : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    Centre c B⁻¹ (w*y/x) (w*z/y*p.d) (w/y*p.e) (w/z*p.f) ∧ Δ*2^90 ≤ |c.factor x y z|

theorem rescaled_velocity {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (w d e f : ℝ) :
    diagonalState (fInverse x y z) ![w,0,0,w*d,w*e,w*f] =
      ![w*y/x,0,0,w*z/y*d,w/y*e,w/z*f] := by
  ext i
  fin_cases i <;> simp [diagonalState,fInverse] <;> field_simp <;> ring

theorem rescaled_flow (c : Model) (g : ℝ → Gp) (d e f : ℝ → ℝ) (w : ℝ)
    {x y z ε B : ℝ} {p : RefRates} (he : 0 < ε) (h1 : ε ≤ 1)
    (hB : 0 < B) (hsmall : B⁻¹ ≤ ε^2/16384)
    (h0 : g 0 = 0)
    (hg : System g w (fun t => w*d t) (fun t => w*e t) (fun t => w*f t))
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : Centre c B⁻¹ (w*y/x) (w*z/y*p.d) (w/y*p.e) (w/z*p.f))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, Rel B⁻¹ (d t) p.d ∧ Rel B⁻¹ (e t) p.e ∧ Rel B⁻¹ (f t) p.f) :
    ∃ h : Fin c.m → Gp, Close c ε 8 h ∧ ∀ i, diagonalState ![x,y,z] (h i) = g i.val := by
  let G := fun t => diagonalState (fInverse x y z) (g t)
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  have hn (i : Fin 3) : fInverse x y z i ≠ 0 := inv_ne_zero (hs i)
  have hG : G 0 = 0 := by
    ext i
    fin_cases i <;> simp [G,h0,diagonalState]
  have hv : System G (w*y/x) (fun t => w*z/y*d t) (fun t => w/y*e t) (fun t => w/z*f t) := by
    intro t ht
    have hh := diagonal_deriv _ hn (hg t ht)
    rw [rescaled_velocity hx hy hz] at hh
    exact hh
  refine ⟨fun i => G i.val,normalize c he h1 (inv_pos.mpr hB) hsmall hG hv hc ?_,?_⟩
  · intro t ht
    obtain ⟨hd,he',hf⟩ := hb t ht
    exact ⟨hd.mul _,he'.mul _,hf.mul _⟩
  · exact fun i => diagonalState_inverse_reverse _ hs (g i.val)

#print axioms rescaled_velocity
#print axioms rescaled_flow
end PaperII.RAChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.RAChart

variable {H B w U W : ℝ} {p : RefRates}
theorem parab_gain (hB : 8 ≤ B) (hH : 0 < H) (he : 1 ≤ B*|p.e|)
    (hw : |w| = H/B^24) :
    H^130/B^4800 * 2^90 ≤ |w^2*p.e/2|^46 * |w*p.e|^38 := by
  have b : 1 ≤ B := by linarith
  have hbp := zero_lt_one.trans_le b
  have hp : (2:ℝ)^136*(B^24)^130*B^84 ≤ B^4800 := by
    calc
      _ ≤ B^136*(B^24)^130*B^84 := by gcongr; linarith
      _ = B^3340 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_div,abs_mul,abs_mul,abs_pow,hw,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  let R := ((H/B^24)^2*|p.e|/2)^46*(H/B^24*|p.e|)^38
  change _ ≤ R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ H^130*2^90*(B*|p.e|)^84 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ he)
    _ = R*(2^136*(B^24)^130*B^84) := by
      unfold R
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by unfold R; positivity)

theorem cubic_gain (hB : 8 ≤ B) (hH : 0 < H) (hU : 1 ≤ U) (hW : 1 ≤ W)
    (hu : U ≤ 2*p.u H) (hv : W ≤ 2*p.w H)
    (hw : |w| = H/B^5) :
    H^47*U^90*W^53/B^4800 * 2^90 ≤
      |w^3*p.d*p.f|^47*|w^2*p.d*p.f|^43/|w*p.f|^37 := by
  have b : 1 ≤ B := by linarith
  have hbp := zero_lt_one.trans_le b
  have hf : 0 < |p.f| := pos_of_mul_pos_right
    (show 0 < H*|p.f| by unfold RefRates.w at hv;linarith only [hv,hW]) hH.le
  have hp : (2:ℝ)^233*(B^5)^190 ≤ B^4800 := by
    calc
      _ ≤ B^233*(B^5)^190 := by gcongr;linarith
      _ = B^1183 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  simp only [abs_mul,abs_pow,hw]
  let R := ((H/B^5)^3*|p.d| * |p.f|)^47*((H/B^5)^2*|p.d| * |p.f|)^43/(H/B^5*|p.f|)^37
  change _ ≤ R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ H^47*(2*p.u H)^90*(2*p.w H)^53*2^90 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hU) hu 90)
          (pow_nonneg hH.le 47)) (pow_le_pow_left₀ (zero_le_one.trans hW) hv 53)
          (pow_nonneg (zero_le_one.trans hW) 53)
          (mul_nonneg (pow_nonneg hH.le 47) (pow_nonneg (zero_le_one.trans (hU.trans hu)) 90)))
        (pow_nonneg (by norm_num) 90)
    _ = R*(2^233*(B^5)^190) := by unfold R RefRates.u RefRates.w;field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp
      (div_nonneg (mul_nonneg (pow_nonneg (by positivity) 47) (pow_nonneg (by positivity) 43))
        (pow_nonneg (by positivity) 37))
#print axioms parab_gain
#print axioms cubic_gain
end PaperII.RAChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.RAChart

variable {H B w U W : ℝ} {p : RefRates}

def large (H B : ℝ) (p : RefRates) := if p.U H * p.W H ≤ B^12*H then false else true

theorem bounded (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p) :
    p.U H ≤ B*H ∧ p.W H ≤ B*H := by
  have h : 1 ≤ B*H := one_le_mul_of_one_le_of_one_le (by linarith) hH
  rw [mul_comm] at h ⊢
  have b : 0 ≤ H := by linarith
  exact ⟨max_le h (mul_le_mul_of_nonneg_left hv.1 b),max_le h (mul_le_mul_of_nonneg_left hv.2.2.1 b)⟩

theorem parabolic_ready (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p)
    (hs : large H B p = false) (hw : |w| = H/B^24) :
    Ready .Pa p w B (H^130/B^4800) := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have h : 0 < H := by linarith
  have he := hv.2.2.2
  have e : 0 < |p.e| := pos_of_mul_pos_right (zero_lt_one.trans_le he) b0.le
  have en := abs_pos.mp e
  have wn := abs_pos.mp (hw.symm ▸ (show 0 < H/B^24 by positivity) : 0 < |w|)
  have hW : 1 ≤ p.W H := le_max_left _ _
  have W0 := zero_lt_one.trans_le hW
  have hd : B * (p.W H * |p.d|) ≤ B^24 * |p.e| := by
    simp [large] at hs
    apply le_of_mul_le_mul_left _ (show 0 < B*H by positivity)
    calc
      _ = B^2 * (p.u H * p.W H) := by unfold RefRates.u; ring
      _ ≤ B^2 * (B^12*H) := by
        have hu : p.u H ≤ p.U H := le_max_right _ _
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu W0.le).trans hs) (by positivity)
      _ = B^14*H := by ring
      _ ≤ B^24*H := by exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
      _ ≤ B^24*H*(B*|p.e|) := le_mul_of_one_le_right (by positivity) he
      _ = _ := by ring
  have hx : w^2*p.e/2 ≠ 0 := by positivity
  have hy : w*p.e ≠ 0 := by positivity
  have hz : p.W H/B^24 ≠ 0 := by positivity
  refine ⟨_,_,_,hx,hy,hz,Or.inl ⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · field_simp; ring
  · rw [show w*(p.W H/B^24)/(w*p.e)*p.d = p.W H*p.d/(B^24*p.e) by field_simp; ring,
        abs_div,abs_mul,abs_mul,abs_of_pos W0,abs_of_pos (show 0 < B^24 by positivity),
        ← one_div,div_le_div_iff₀ (by positivity) b0,one_mul,mul_comm _ B]
    exact hd
  · field_simp
  · rw [abs_mul,abs_div,hw,abs_of_pos (show 0 < p.W H /B^24 by positivity),
        div_div_div_cancel_right₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ W0,one_mul]
    exact le_max_right _ _
  · rw [factorPa hx hy hz]
    exact parab_gain hB h he hw

#print axioms bounded
#print axioms parabolic_ready
end PaperII.RAChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.RAChart

variable {H B w U W : ℝ} {p : RefRates}

theorem cubic_ready (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p)
    (hs : large H B p = true) (hw : |w| = H/B^5)
    (hU : 1 ≤ U) (hW : 1 ≤ W) (hu : U ≤ 2*p.U H) (hv' : W ≤ 2*p.W H) :
    Ready .Ce p w B (H^47*U^90*W^53/B^4800) := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have h : 0 < H := by linarith
  have wn := abs_pos.mp (hw.symm ▸ (show 0 < H/B^5 by positivity) : 0 < |w|)
  obtain ⟨h1,h2⟩ := bounded hB hH hv
  simp [large] at hs
  have hle : B*H ≤ B^12*H := mul_le_mul_of_nonneg_right (le_self_pow₀ b (by decide)) h.le
  have a : 1 ≤ p.u H := by
    by_contra! q
    rw [RefRates.U,max_eq_left q.le,one_mul] at hs
    exact (not_le_of_gt hs) (h2.trans hle)
  have c : 1 ≤ p.w H := by
    by_contra! q
    rw [RefRates.W,max_eq_left q.le,mul_one] at hs
    exact (not_le_of_gt hs) (h1.trans hle)
  rw [RefRates.U,max_eq_right a] at hs hu
  rw [RefRates.W,max_eq_right c] at hs hv'
  have d := pos_of_mul_pos_right (zero_lt_one.trans_le a : 0 < H*|p.d|) h.le
  have f := pos_of_mul_pos_right (zero_lt_one.trans_le c : 0 < H*|p.f|) h.le
  have dn := abs_pos.mp d
  have fn := abs_pos.mp f
  have he : |p.e| *B*(B^5) ≤ H*|p.d| * |p.f| := by
    apply le_of_mul_le_mul_right _ h
    calc
      _ ≤ B*B*B^5*H := by have he' := hv.2.1;gcongr
      _ = B^7*H := by ring
      _ ≤ B^12*H := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
      _ ≤ p.u H*p.w H := hs.le
      _ = _ := by unfold RefRates.u RefRates.w; ring
  have hx : w^3*p.d*p.f ≠ 0 := by positivity
  have hy : w^2*p.d*p.f ≠ 0 := by positivity
  have hz : w*p.f ≠ 0 := by positivity
  refine ⟨_,_,_,hx,hy,hz,Or.inr ⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [show w/(w^2*p.d*p.f)*p.e = p.e/(w*p.d*p.f) by field_simp; ring,
        abs_div,abs_mul,abs_mul,hw,← one_div,div_le_div_iff₀ (by positivity) b0,one_mul,
        div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact he
  · field_simp
  · rw [factorCe hx hy hz]
    exact cubic_gain hB h hU hW hu hv' hw

#print axioms cubic_ready
end PaperII.RAChart
end
