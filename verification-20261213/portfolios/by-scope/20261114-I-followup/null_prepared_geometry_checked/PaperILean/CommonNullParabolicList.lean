import PaperILean.CommonNullGraphOperations

/-! The actual scalar fields, four seed fields, and reciprocal determinant
are prepared as a single finite list in the actual longitudinal coordinate. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.GoodStrips PaperI.Preparation
open PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def parabolicBaseMap (a b D V : ℝ → ℝ) (q : Plane) : Plane :=
  (a q.1+D q.1*q.2+V q.1*q.2^2/2,b q.1+q.2)

def parabolicJacobian (α D V : ℝ → ℝ) (b : ℝ → ℝ) (q : Plane) : ℝ :=
  1 + ((deriv D q.1 - deriv b q.1 * V q.1)/α q.1)*q.2 +
    (deriv V q.1/α q.1)*q.2^2/2

abbrev ParabolicFieldIndex (ι : Type) := ι ⊕ Fin 5

def parabolicFields {ι : Type} (F : ι → Plane → ℝ) (a b D V α : ℝ → ℝ) (d₀ y₀ z₀ : ℝ) :
    ParabolicFieldIndex ι → Plane → ℝ :=
  Sum.elim (fun i q => F i (parabolicBaseMap a b D V q))
    ![fun q => a q.1-d₀*b q.1-y₀,fun q => b q.1-z₀,
      fun q => D q.1-d₀,fun q => V q.1, fun q => (parabolicJacobian α D V b q)⁻¹]

theorem parabolic_input_fields_smooth {ι : Type} {F : ι → Plane → ℝ} {a b D V α : ℝ → ℝ}
    {lo hi w : ℝ} {E : Set Plane}
    (hA : ContDiffOn ℝ ∞ a (Ioo lo hi)) (hB : ContDiffOn ℝ ∞ b (Ioo lo hi))
    (hD : ContDiffOn ℝ ∞ D (Ioo lo hi)) (hV : ContDiffOn ℝ ∞ V (Ioo lo hi))
    (hα : ContDiffOn ℝ ∞ α (Ioo lo hi)) (hn : ∀ z∈Ioo lo hi,α z≠0)
    (hJ : ∀ q∈Ioo lo hi ×ˢ Ioo (-w) w, parabolicJacobian α D V b q ≠ 0)
    (hF : ∀ i,ContDiffOn ℝ ∞ (F i) E)
    (hmap : MapsTo (parabolicBaseMap a b D V) (Ioo lo hi ×ˢ Ioo (-w) w) E)
    (d₀ y₀ z₀ : ℝ) :
    ∀ i,ContDiffOn ℝ ∞ (parabolicFields F a b D V α d₀ y₀ z₀ i) (Ioo lo hi ×ˢ Ioo (-w) w) := by
  let S := Ioo lo hi ×ˢ Ioo (-w) w
  have hcomp {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo lo hi)) :
      ContDiffOn ℝ ∞ (fun q : Plane => g q.1) S := hg.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)
  have ha := hcomp hA
  have hb := hcomp hB
  have hd := hcomp hD
  have hv := hcomp hV
  have hal := hcomp hα
  have hn' (q : Plane) (hq : q∈S) : α q.1≠0 := hn _ hq.1
  have hDeriv : ∀ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo lo hi) → ContDiffOn ℝ ∞ (deriv g) (Ioo lo hi) :=
    fun g hg => ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hg).2
  have hb' := hcomp (hDeriv b hB)
  have hd' := hcomp (hDeriv D hD)
  have hv' := hcomp (hDeriv V hV)
  have ht : ContDiffOn ℝ ∞ (fun q : Plane => q.2) S := contDiff_snd.contDiffOn
  have ht₂ := ht.pow 2
  have hMap : ContDiffOn ℝ ∞ (parabolicBaseMap a b D V) S :=
    ((ha.add (hd.mul ht)).add ((hv.mul ht₂).div_const 2)).prodMk (hb.add ht)
  have hJdiff : ContDiffOn ℝ ∞ (parabolicJacobian α D V b) S :=
    (contDiffOn_const.add (((hd'.sub (hb'.mul hv)).div hal hn').mul ht)).add
      ((((hv'.div hal hn').mul ht₂)).div_const 2)
  intro i
  rcases i with i | j
  · exact (hF i).comp hMap hmap
  · fin_cases j
    · exact (ha.sub (contDiffOn_const.mul hb)).sub contDiffOn_const
    · exact hb.sub contDiffOn_const
    · exact hd.sub contDiffOn_const
    · exact hv
    · exact hJdiff.inv hJ

theorem parabolic_seed_widths_from_amplitudes {a b D V : ℝ → ℝ} {s t d₀ L C R : ℝ}
    {j : ℕ} (hj : 0<j) (hL : 1≤L) (hC : 0≤C) (hR : 0≤R)
    (ha : ContDiffAt ℝ j a s) (hb : ContDiffAt ℝ j b s)
    (hd : ContDiffAt ℝ j D s) (hv : ContDiffAt ℝ j V s)
    (ht : |t|≤R) (h0 : |d₀|≤R*L)
    (hAmpA : |iteratedDeriv j a s|≤C*L^2 / L^j)
    (hAmpB : |iteratedDeriv j b s|≤C*L / L^j)
    (hAmpD : |iteratedDeriv j D s|≤C*L / L^j)
    (hAmpV : |iteratedDeriv j V s|≤C / L^j) :
    |iteratedDeriv j (centeredCollarA a b D V s t d₀) 0|≤(1+2*R+R^2/2)*C*L^2/L^j ∧
    |iteratedDeriv j (centeredCollarB b s) 0|+|iteratedDeriv j (centeredCollarD D V s t d₀) 0|≤
        (2+R)*C*L/L^j ∧
    |iteratedDeriv j (centeredCollarV V s) 0|≤C/L^j := by
  have hLP : 0<L^j := pow_pos (by linarith) _
  have hL₀ : 0≤L := by linarith
  have hLL : L≤L^2 := by nlinarith only [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hLL' : 1≤L^2 := hL.trans hLL
  obtain ⟨hA,hB,hD,hV⟩ := centered_collar_higher_jet hj ha hb hd hv (t:=t) (d₀:=d₀)
  have hD' : |t*iteratedDeriv j D s|≤R*(C*L/L^j) := by
    rw [abs_mul]
    exact mul_le_mul ht hAmpD (abs_nonneg _) hR
  have hV' : |(t^2/2)*iteratedDeriv j V s|≤(R^2/2)*(C/L^j) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤t^2/2)]
    have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at h
    exact mul_le_mul (div_le_div_of_nonneg_right h (by norm_num)) hAmpV (abs_nonneg _) (by positivity)
  have hB' : |d₀*iteratedDeriv j b s|≤(R*L)*(C*L/L^j) := by
    rw [abs_mul]
    exact mul_le_mul h0 hAmpB (abs_nonneg _) (by positivity)
  have htrD : R*(C*L/L^j)≤R*(C*L^2/L^j) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLL hC) hLP.le) hR
  have htrV : (R^2/2)*(C/L^j)≤(R^2/2)*(C*L^2/L^j) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_mul_of_one_le_right hC hLL') hLP.le) (by positivity)
  have hApp : |t*iteratedDeriv j V s|≤R*(C*L/L^j) := by
    rw [abs_mul]
    exact mul_le_mul ht (hAmpV.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right hC hL) hLP.le))
      (abs_nonneg _) hR
  refine ⟨?_,?_,hV ▸ hAmpV⟩
  · rw [hA]
    have h := (abs_sub _ (d₀*iteratedDeriv j b s)).trans
      (add_le_add_right ((abs_add _ ((t^2/2)*iteratedDeriv j V s)).trans
        (add_le_add_right (abs_add (iteratedDeriv j a s) (t*iteratedDeriv j D s)) _)) _)
    refine h.trans ((add_le_add (add_le_add (add_le_add hAmpA (hD'.trans htrD)) (hV'.trans htrV)) hB').trans_eq ?_)
    ring
  · rw [hB,hD]
    calc
      _ ≤ |iteratedDeriv j b s| + (|iteratedDeriv j D s| + |t*iteratedDeriv j V s|) :=
        add_le_add_left (abs_add ..) _
      _ ≤ _ := (add_le_add hAmpB (add_le_add hAmpD hApp)).trans_eq (by ring)

end

end PaperI.CommonNullAssignment
