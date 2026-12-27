import RQYGrouped
import DTagScale

/-! II1228–1273. The full cubic and mixed branches use the same
lower determinant price for the last summation. Keep the choice of
branch among the two signs so that the levels remain common. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.RYChart.Swap

def PhysicalSamples (P K β D H R V W M : ℝ) (J : CoefficientSpace 5) (level : ℝ) : Prop :=
  ∃ h : Tuple 3, Window K J h ∧ Alternative 5 P (H^98*W^9/D) β h ∧ h 0 = 0 ∧
    ∀ i : Fin 3, Inside H R V W M (h i.succ) ∧
      |h i.succ 1-level*((i.val:ℝ)+1)| ≤ 1/2

variable {P K β D H R V W M B C level R' V' W' : ℝ} {J : CoefficientSpace 5}

theorem lower_price {p q : ℝ} {h : Tuple 3} (hp : p ≤ q) (hh : Alternative 5 P q β h) :
    Alternative 5 P p β h := by
  rcases hh with ⟨r,hr⟩|⟨h',⟨r,hr⟩,hc⟩
  · exact Or.inl ⟨r,hp.trans hr⟩
  · exact Or.inr ⟨h',⟨r,hp.trans hr⟩,hc⟩

theorem doubled {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : index (2*u) = index (2*v)) : u ≤ 2*v ∧ 2*v ≤ 4*u := by
  have hx : 1 ≤ 2*u := by linarith
  have hy : 1 ≤ 2*v := by linarith
  exact ⟨by linarith only [twice hx hy he],by linarith only [twice hy hx he.symm]⟩

theorem PhysicalSamples.retarget (hs : PhysicalSamples P K β D H R V W M J level)
    (hD : 0 < D) (hC : 4^9*D ≤ C) (hH : 1 ≤ H) (hM : 0 ≤ M) (hB : M ≤ B)
    (hR : 1 ≤ R) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hR' : 1 ≤ R') (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (hr : index (2*R) = index (2*R')) (hv : index (2*V) = index (2*V'))
    (hw : index (2*W) = index (2*W')) :
    PhysicalSamples P K β C H (2*R') (2*V') (2*W') B J level := by
  obtain ⟨h,hwin,halt,h0,hbox⟩ := hs
  have hu := (doubled hR hR' hr).1
  have hh := (doubled hV hV' hv).1
  obtain ⟨hz,hw'⟩ := doubled hW hW' hw
  refine ⟨h,hwin,lower_price ?_ halt,h0,?_⟩
  · have hc : 0 < C := lt_of_lt_of_le (by positivity) hC
    rw [div_le_div_iff₀ hc hD]
    calc
      _ ≤ H^98*(4*W)^9*D := by gcongr
      _ = H^98*W^9*(4^9*D) := by ring
      _ ≤ _ := by gcongr
  have hb : 0 ≤ B := hM.trans hB
  intro i
  obtain ⟨⟨a,b,c,d,e,f⟩,he⟩ := hbox i
  exact ⟨⟨a.trans (by gcongr),b.trans (by gcongr),c.trans (by gcongr),
    d.trans (by gcongr),e.trans (by gcongr),f.trans (by gcongr)⟩,he⟩

#print axioms lower_price
#print axioms doubled
#print axioms PhysicalSamples.retarget

end PaperII.RYChart.Swap
end

/-! The selector here prices both branches by the mixed lower bound.
The actual model is retained in the auxiliary tag for the level. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.RYChart.Swap

variable {P K β D H R V W M B C : ℝ}

theorem doubled_width (hB : 8 ≤ B) (hH : 1 ≤ H) (h : 1 ≤ R ∧ R ≤ B*H) :
    1 ≤ 2*R ∧ 2*R ≤ B^100*H := by
  have hp : 1 ≤ B := by linarith
  have hb : 2*B ≤ B^2 := by nlinarith
  exact ⟨by linarith [h.1],calc
    _ ≤ 2*(B*H) := mul_le_mul_of_nonneg_left h.2 (by norm_num)
    _ = 2*B*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (pow_le_pow_right₀ hp (by norm_num)))
      (by positivity)⟩

theorem doubled_select (hB : 8 ≤ B) (hH : 1 ≤ H) (hrv : R*V ≤ B*H)
    (hvw : B^9 ≤ V*W/H) :
    select (B^2) (B^2) (B^2) 1 H (2*R) (2*V) (2*W) 0 = .swapMixed := by
  have hp : 1 ≤ B := by linarith
  have hlt : 2*R*(2*V) < B^2*H := by
    have hh : 4*B < B^2 := by nlinarith
    linarith only [hrv,mul_lt_mul_of_pos_right hh (by positivity : 0 < H)]
  have hle : B^2*H ≤ 2*V*(2*W) := by
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp
      (by norm_num : 2 ≤ (9:ℕ))) (by positivity : 0 ≤ H)
    linarith only [hu,(le_div_iff₀ (by positivity : 0 < H)).mp hvw,
      show 0 ≤ B^2*H by positivity]
  simp [select,not_le.mpr hlt,hle]

theorem physical_frames {ι : Type} (J : ι → CoefficientSpace 5)
    (r : ι → Bool × Bool) (R V W : ι → ℝ) (levels : Bool × Bool → ℝ)
    (hB : 8 ≤ B) (hH : 1 ≤ H) (hD : 0 < D) (hC : 4^9*D ≤ C)
    (hM : 0 ≤ M) (hm : M ≤ B^100)
    (hu : ∀ i, 1 ≤ R i) (hv : ∀ i, 1 ≤ V i) (hw : ∀ i, 1 ≤ W i)
    (hrv : ∀ i, R i*V i ≤ B*H) (hvw : ∀ i, B^9 ≤ V i*W i/H)
    (hs : ∀ i, PhysicalSamples P K β D H (R i) (V i) (W i) M (J i) (levels (r i))) (i : ι) :
    let U := fun i => 2*R i
    let V' := fun i => 2*V i
    let W' := fun i => 2*W i
    let q := select (B^2) (B^2) (B^2) 1 H (U i) (V' i) (W' i) 0
    let f := tag (B^2) (B^2) (B^2) 1 H r U V' W' (fun _ => 0)
    Frames (additional q) P K β C (gain H (U i) (V' i) (W' i) 0 q)
      H (U i) (V' i) (W' i) (B^100) (cutAxis q)
      (group (fun j => {J j}) f (f i)) := by
  intro U V' W' q f
  have hq : q = .swapMixed := doubled_select hB hH (hrv i) (hvw i)
  rw [hq]
  refine ⟨fun j => levels (r i)*((j.val:ℝ)+1),?_⟩
  rintro phase ⟨k,he,hk⟩
  change phase = J k at hk
  subst phase
  have hr : r k = r i := congrArg Prod.fst he
  have keyeq := congrArg Prod.snd he
  have h1 : index (2*R k) = index (2*R i) := congrArg (fun v => v.2.1) keyeq
  have h2 : index (2*V k) = index (2*V i) := congrArg (fun v => v.2.2.1) keyeq
  have h3 : index (2*W k) = index (2*W i) := congrArg (fun v => v.2.2.2.1) keyeq
  obtain ⟨h,hwin,halt,hzero,hbox⟩ := (hs k).retarget hD hC hH hM hm
    (hu k) (hv k) (hw k) (hu i) (hv i) (hw i) h1 h2 h3
  refine ⟨h,hwin,halt,?_,?_⟩
  · rw [hzero,norm_zero];positivity
  intro j
  rw [hr] at hbox
  exact ⟨(hbox j).1,(hbox j).2.trans (by norm_num)⟩

#print axioms doubled_width
#print axioms doubled_select
#print axioms physical_frames

end PaperII.RYChart.Swap
end

/-! The same two signs and the three dyadic widths fix the four
samples' common level windows. Sum over the occupied groups. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.RYChart.Swap

theorem physical_budget (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ, ∀ {P K B D H M d : ℝ} (levels : Bool × Bool → ℝ)
      (Y : Set (CoefficientSpace 5)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → 0 < D → D ≤ P^c →
    0 ≤ M → M ≤ B^100 → 0 < d → d ≤ 1 → H ≤ P^e/d → 1 ≤ H →
    (∀ J ∈ Y, ∃ R V W, (1 ≤ R ∧ R ≤ B*H) ∧ (1 ≤ V ∧ V ≤ B*H) ∧
      (1 ≤ W ∧ W ≤ B*H) ∧ R*V ≤ B*H ∧ B^9 ≤ V*W/H ∧
      ∃ signs, PhysicalSamples P K β D H R V W M J (levels signs)) →
    coefficientMeasure 5 Y ≤ ENNReal.ofReal ((PaperII.Quartic.budget P d)^s * H^(-(73:ℝ))) := by
  let u := n*100
  let v := u*40+c+18
  obtain ⟨s,hs⟩ := ordinary_budget f β u v e
  refine ⟨s,?_⟩
  intro P K B D H M d levels Y hP hK hk hB hb hD hd hM hm hd₀ hd₁ hmax hH hw
  have hbp : 1 ≤ B := by linarith
  have hpp : 1 ≤ P := by linarith
  have h8 : 8 ≤ B^100 := hB.trans (le_self_pow₀ hbp (by norm_num))
  have h100 : B^100 ≤ P^u := by
    rw [show u = n*100 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by linarith) hb _
  have hC : (B^100)^40 ≤ P^v := by
    refine (pow_le_pow_left₀ (by positivity) h100 _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hpp (by unfold v; omega)
  have hC' : 4^9*D ≤ P^v := by
    calc
      _ ≤ P^18*P^c := mul_le_mul
        ((by norm_num : (4:ℝ)^9 ≤ 2^18).trans (pow_le_pow_left₀ (by norm_num) hP _))
        hd hD.le (by positivity)
      _ ≤ _ := by rw [← pow_add];exact pow_le_pow_right₀ hpp (by unfold v;omega)
  choose R V W h using fun i : ↥Y => hw i.1 i.2
  choose signs hz using fun i => (h i).2.2.2.2.2
  have hR := fun i => (h i).1
  have hV := fun i => (h i).2.1
  have hW := fun i => (h i).2.2.1
  have hL : 1 ≤ B^2 := one_le_pow₀ hbp
  have hA : B^2 ≤ B^100 := pow_le_pow_right₀ hbp (by norm_num)
  have hsub : Y ⊆ ⋃ i : ↥Y, ({i.val} : Set (CoefficientSpace 5)) :=
    fun J hJ => Set.mem_iUnion.mpr ⟨⟨J,hJ⟩,rfl⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  exact hs signs (fun i => 2*R i) (fun i => 2*V i) (fun i => 2*W i) (fun i => {i.val})
    hP hK hk h8 h100 hC le_rfl hd₀ hd₁ hmax hH hL le_rfl le_rfl hA hA
    (fun i => doubled_width hB hH (hR i)) (fun i => doubled_width hB hH (hV i))
    (fun i => doubled_width hB hH (hW i))
    (physical_frames Subtype.val signs R V W levels hB hH hD hC' hM hm
      (fun i => (hR i).1) (fun i => (hV i).1) (fun i => (hW i).1)
      (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2.1) hz)

#print axioms physical_budget

end PaperII.RYChart.Swap
end
