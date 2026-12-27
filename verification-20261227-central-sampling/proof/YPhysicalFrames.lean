import YPhysical

/-! The selector here prices both branches by the mixed lower bound.
The actual model is retained in the auxiliary tag for the level. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.YChart.Swap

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

theorem physical_frames {ι : Type} (J : ι → CoefficientSpace 4)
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

end PaperII.YChart.Swap
