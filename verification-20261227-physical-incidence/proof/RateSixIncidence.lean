import RateSixAnchor
import AnchorDom
/-! II5166–5170. The pointwise common assignment is used before
the fixed original anchor is selected. V is the largest positive rate.
Both sums retain the same label family, volumes and nonnegative weights. -/
noncomputable section
open scoped ENNReal Classical
open PaperI MeasureTheory Finset
namespace PaperII.RateSix

variable {κ : Type} [Fintype κ] {vol : κ → ℝ}
  {sel : CoefficientSpace 6 → κ → Prop} {U : Set (CoefficientSpace 6)}
  {p η D M V W : ℝ}

theorem incidence (hp : 1 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 513/4)
    (hv : ∀ j, 0 < vol j) (E : Data vol sel U D M V W) :
    PaperII.Anchors.Dominated vol sel U p (price p η * (M*D)^(p-1) * (W*V)) := by
  intro b hb
  let q := (1+η)*(p-1)
  let x := fun j => b j * vol j
  let H := fun j => envelope (E.bin j) q
  let G := (geo (1/(2*(p-1))))^(p-1)*(M*D)^(p-1)
  let A := geo (1/2) * (geo (513/4-q) * geo (1/4))
  let Y := fun j => b j ^ p * vol j ^ (p - (chi 6 : ℝ))
  have hD := E.hD
  have hM := E.hM
  have hW := E.hW
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one E.hV
  have hx (j) : 0 ≤ x j := mul_nonneg (hb j) (hv j).le
  have hx' (j) : 0 ≤ (x j)^p := Real.rpow_nonneg (hx j) _
  have hY (j) : 0 ≤ Y j := mul_nonneg (Real.rpow_nonneg (hb j) _) (Real.rpow_nonneg (hv j).le _)
  have hG : 0 ≤ G := by
    have hh : 0 < 1/(2*(p-1)) := by
      have : 0 < p-1 := by linarith
      positivity
    exact mul_nonneg (Real.rpow_nonneg (geo_pos hh).le _) (Real.rpow_nonneg (mul_nonneg hM hD) _)
  have hA : 0 ≤ A := by
    have hh : 0 < 513/4-q := sub_pos.mpr hq
    exact (mul_pos (geo_pos (by norm_num : (0:ℝ)<1/2))
      (mul_pos (geo_pos hh) (geo_pos (by norm_num : (0:ℝ)<1/4)))).le
  have hF : ∀ F ∈ U,
      (ENNReal.ofReal (∑ j, if sel F j then b j * vol j else 0))^p ≤
        ENNReal.ofReal G * ∑ j, ENNReal.ofReal ((x j)^p) * H j F := by
    intro F hF
    obtain ⟨a,r,n,t,hc,hpack,hbin⟩ := E.assign F hF
    let s := (univ : Finset κ).filter (sel F)
    have hpw := pointwise (η := η) s a r n x hp hη hM hD hx hc hpack
    have he : (∑ j, if sel F j then b j * vol j else 0) = ∑ j ∈ s, x j :=
      (sum_filter (sel F) x).symm
    rw [he, ENNReal.ofReal_rpow_of_nonneg (sum_nonneg (fun i _ => hx i)) (by linarith)]
    apply le_trans (ENNReal.ofReal_le_ofReal hpw)
    have hpos (j : κ) : 0 ≤ charge q (r (a j)) (n (a j)) :=
      mul_nonneg (factor_pos _ _).le (factor_pos _ _).le
    rw [ENNReal.ofReal_mul hG,
      ENNReal.ofReal_sum_of_nonneg (s := s) (fun j _ => mul_nonneg (hx' j) (hpos j))]
    apply mul_le_mul_left'
    refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (sel F) univ))
    refine sum_le_sum fun j hj => ?_
    rw [ENNReal.ofReal_mul (hx' j)]
    exact mul_le_mul_left' (covered (E.bin j) q (r (a j)) (n (a j)) (t (a j)) F (hbin j hj)) _
  let f (F : CoefficientSpace 6) := ENNReal.ofReal G * ∑ j, ENNReal.ofReal ((x j)^p) * H j F
  have hf : Measurable f := measurable_const.mul (Finset.measurable_sum _
    (fun j _ => measurable_const.mul (envelope_meas (E.bin j) q)))
  refine ⟨f,hf,hF,?_⟩
  unfold f
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_sum univ (f := fun j F => ENNReal.ofReal ((x j)^p)*H j F)
      (fun j _ => measurable_const.mul (envelope_meas (E.bin j) q))]
  have hanchor (j) :
      (∫⁻ F, ENNReal.ofReal ((x j)^p)*H j F ∂coefficientMeasure 6) ≤
        ENNReal.ofReal ((W*V*A)*Y j) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hz : 0 ≤ W*V*(vol j)^(-(chi 6 : ℝ)) :=
      mul_nonneg (mul_nonneg hW hV.le) (Real.rpow_nonneg (hv j).le _)
    refine (mul_le_mul_left' (anchor hz hq (E.bound j)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (hx' j)]
    congr 1
    change (b j * vol j)^p * (W*V*(vol j)^(-(chi 6 : ℝ))*A) =
      W*V*A*(b j^p * vol j ^ (p-(chi 6 : ℝ)))
    rw [Real.mul_rpow (hb j) (hv j).le,sub_eq_add_neg p (chi 6 : ℝ),Real.rpow_add (hv j)]
    ring
  apply le_trans (mul_le_mul_left' (sum_le_sum (fun j _ => hanchor j)) _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg hW hV.le) hA) (hY j)),← mul_sum,← ENNReal.ofReal_mul hG]
  apply le_of_eq
  congr 1
  change G * (W*V*A*∑ j, Y j) = price p η * (M*D)^(p-1)*(W*V)*∑ j,Y j
  unfold G A price q
  ring

#print axioms incidence
end PaperII.RateSix
