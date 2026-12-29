import HLFVolume
import HLASum

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

variable {A D F M C H U W B L R q : ℝ} {x y E : Gp}
def Tube (A D F M C : ℝ) (x : Gp) : Prop :=
  |x 0| ≤ C*A ∧ |x 1| ≤ C*(A*D) ∧ |x 2| ≤ C*(A*M) ∧
    |x 3| ≤ C*D ∧ |x 4| ≤ C*M ∧ |x 5| ≤ C*F

theorem tube_bounded (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F) (hm : 1 ≤ M)
    (hx : ‖x‖ ≤ C) : Tube A D F M C x := by
  have h (i : Fin 6) {t : ℝ} (ht : 1 ≤ t) : |x i| ≤ C*t :=
    ((norm_le_pi_norm x i).trans hx).trans
      (le_mul_of_one_le_right ((norm_nonneg x).trans hx) ht)
  have had := one_le_mul_of_one_le_of_one_le ha hd
  exact ⟨h 0 ha, h 1 had, h 2 (one_le_mul_of_one_le_of_one_le ha hm),
    h 3 hd, h 4 hm, h 5 hf⟩

theorem tube_mul (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F)
    (hm : D*F ≤ M) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hx : Tube A D F M L x) (hy : Tube A D F M R y) :
    Tube A D F M (prodCost L R) (originalUpperAffineComp x y) := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',b',c',d',e',f'⟩ := hy
  have sum {s t w : ℝ} (hw : 0 ≤ w) (hs : |s| ≤ L*w) (ht : |t| ≤ R*w) :
      |s+t| ≤ prodCost L R*w := by
    refine (abs_add_le _ _).trans ((add_le_add hs ht).trans ?_)
    unfold prodCost
    rw [add_mul,add_mul]
    exact le_add_of_nonneg_right (by positivity)
  have pair {s t u v : ℝ} (hu : 0 ≤ u) (hs : |s| ≤ L*u) (ht : |t| ≤ R*v) :
      |s*t| ≤ L*R*(u*v) := by
    rw [abs_mul]
    exact (mul_le_mul hs ht (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have triple {s t u w : ℝ} (hw : 0 ≤ w) (hs : |s| ≤ L*w) (ht : |t| ≤ R*w)
      (hu : |u| ≤ L*R*w) : |s+t+u| ≤ prodCost L R*w := by
    have h := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hs ht)) hu)
    unfold prodCost
    linarith only [h,show 0 ≤ L*R*w by positivity]
  have hm' := (one_le_mul_of_one_le_of_one_le hd hf).trans hm
  have hw : A*D*F ≤ A*M := by rw [mul_assoc]; gcongr
  refine ⟨sum (by positivity) a a',triple (by positivity) b b' (pair (by positivity) a d'),
    ?_,sum (by positivity) d d',triple (by positivity) e e' ((pair (by positivity) d f').trans
      (mul_le_mul_of_nonneg_left hm (by positivity))),
    sum (by positivity) f f'⟩
  have h := (abs_add_le _ _).trans (add_le_add c c')
  have h' := (abs_add_le _ _).trans (add_le_add h (pair (by positivity) a e'))
  refine ((abs_add_le _ _).trans (add_le_add h' ((pair (by positivity) b f').trans
    (mul_le_mul_of_nonneg_left hw (by positivity))))).trans_eq ?_
  unfold prodCost
  ring

#print axioms tube_bounded
#print axioms tube_mul
end PaperII.LAChart
end

/-! Round d and f first. The roundoff in f changes the desired e,
and both translation errors subsequently enter the target for c. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

variable {H U W M C : ℝ}

theorem fixed_a_mesh (hH : 1 ≤ H) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hm : U*W ≤ M) (hc : 1 ≤ C) (q : ℝ) :
    ∃ S : Finset Gp, (S.card : ℝ) ≤ 3888*C^5 * (H^2*U^2*W*M^2) ∧
      (∀ g ∈ S, g 0 = q) ∧ ∀ x, Tube H U W M C x → x 0 = q → Near S x := by
  have hm1 := (one_le_mul_of_one_le_of_one_le hu hw).trans hm
  have hb := one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hH hu)
  have ht := one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hH hm1)
  have hd := one_le_mul_of_one_le_of_one_le hc hu
  have he := one_le_mul_of_one_le_of_one_le hc hm1
  have hf := one_le_mul_of_one_le_of_one_le hc hw
  obtain ⟨Sb,nB,rb⟩ := axis (M:=2*(C*(H*U))) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nC,rc⟩ := axis (M:=4*(C*(H*M))) (by positivity) one_pos (by linarith)
  obtain ⟨Sd,nD,rd⟩ := axis (zero_le_one.trans hd) one_pos hd
  obtain ⟨Se,nE,re⟩ := axis (M:=2*(C*M)) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nF,rf⟩ := axis (zero_le_one.trans hf) one_pos hf
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![q,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
  refine ⟨(Sb ×ˢ Sc ×ˢ Sd ×ˢ Se ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul nB (mul_le_mul nC (mul_le_mul nD
      (mul_le_mul nE nF (by positivity) (by positivity)) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x ⟨a,b,c,d,e,f⟩ rfl
  obtain ⟨d',hd',dd,md⟩ := rd _ d
  obtain ⟨f',hf',df,_⟩ := rf _ f
  have hau : C*H ≤ C*(H*U) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hu) (by positivity)
  have hum : U ≤ M := (le_mul_of_one_le_right (by positivity) hw).trans hm
  have he' : C*U ≤ C*M := mul_le_mul_of_nonneg_left hum (by positivity)
  have corr {s t u R A : ℝ} (hs : |s| ≤ R) (ht : |t| ≤ A) (hu : |u| ≤ 1) (ha : A ≤ R) :
      |s-t*u| ≤ 2*R := by
    have h : |t*u| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (ht.trans ha)
    exact (abs_sub _ _).trans (by linarith only [hs,h])
  obtain ⟨e',he'',de,_⟩ := re _ (corr e md df he')
  obtain ⟨b',hb',db,mb⟩ := rb _ (corr b a dd hau)
  have hbm : C*(H*U) ≤ C*(H*M) := by gcongr
  have hraw := corr c a de (hau.trans hbm)
  obtain ⟨c',hc',dc,_⟩ := rc _ (show |x 2-x 0*(x 4-d'*(x 5-f')-e')-b'*(x 5-f')| ≤ 4*(C*(H*M)) by
    simpa only [show (4:ℝ) = 2*2 by norm_num, mul_assoc] using
      corr hraw mb df (mul_le_mul_of_nonneg_left hbm (by norm_num : (0:ℝ) ≤ 2)))
  refine ⟨g (b',c',d',e',f'), Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨hb',hc',hd',he'',hf'⟩),
    ![0,x 1-x 0*(x 3-d')-b',x 2-x 0*(x 4-d'*(x 5-f')-e')-b'*(x 5-f')-c',
      x 3-d',x 4-d'*(x 5-f')-e',x 5-f'],?_,?_⟩
  · funext i
    fin_cases i <;> simp [g,originalUpperAffineComp]; ring
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [db,dc,dd,de,df]

#print axioms fixed_a_mesh
end PaperII.LAChart
end

/-! A bounded left factor is conjugated through the fixed-a box. No
additional parameter is charged for that factor. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

variable {P K β G t B H U W C : ℝ} {m : ℕ} {Y : Set (CoefficientSpace 11)}

theorem fixed_cover (hH : 1 ≤ H) (hu : 1 ≤ U) (hw : 1 ≤ W) (hb : 1 ≤ B)
    (hC : 1 ≤ C) (hcost : 3888*(orderedFactor B)^5 ≤ C) (ht : orderedRadius B ≤ P^t)
    (hG : 0 < G) (hh : Frames m P K β C G H U W B Y) :
    LFChart.SampleCover m P K t β C G (H^2*U^2*W*(max H (U*W))^2) 1 Y := by
  let M := max H (U*W)
  have hM : 1 ≤ M := hH.trans (le_max_left _ _)
  have hcap : U*W ≤ M := le_max_right _ _
  have hb' := zero_le_one.trans hb
  have hc : 1 ≤ orderedFactor B := by
    unfold orderedFactor prodCost
    exact hb.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (by positivity)) (by positivity)) (by positivity))
  obtain ⟨levels,hf⟩ := hh
  choose S hn hs nr using fun i => fixed_a_mesh hH hu hw hcap hc (levels i)
  let N := H^2*U^2*W*M^2
  have hn0 : 0 ≤ N := by unfold N; positivity
  refine ⟨hG,hn0,zero_le_one,{0},⌊C*N⌋₊,fun _ => S,?_,
    Nat.floor_le (by positivity),?_,?_⟩
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using hC
  · intro _ i
    apply Nat.le_floor
    exact (hn i).trans (mul_le_mul_of_nonneg_right hcost hn0)
  intro J hJ
  obtain ⟨l,p,hwin,halt,hl,hp,hbox⟩ := hf J hJ
  have hR : B ≤ orderedRadius B := le_add_of_nonneg_right (by unfold prodCost; positivity)
  refine ⟨0,Finset.mem_singleton_self _,p,hwin,⟨hp.trans (hR.trans ht),?_⟩,halt⟩
  intro i
  obtain ⟨x,y,⟨a,b,c,d,e,f,hq⟩,hy,he⟩ := hbox i
  have hx : Tube H U W M B x := ⟨a,b,c,d,e,f⟩
  have h₁ := tube_mul hH hu hw hcap hb' hb' (tube_bounded hH hu hw hM hl) hx
  have h₂ := tube_bounded hH hu hw hM (originalUpperAffineInv_norm_bound l B hb' hl)
  have h₃ := tube_mul hH hu hw hcap (by unfold prodCost; positivity) (by positivity) h₁ h₂
  have h₄ : originalUpperAffineComp (originalUpperAffineComp l x)
      (originalUpperAffineInv l) 0 = levels i := by
    simp [originalUpperAffineComp,originalUpperAffineInv,hq]
  obtain ⟨g,hg,u,hgu,hou⟩ := nr i _ h₃ h₄
  refine ⟨g,hg,originalUpperAffineComp u (originalUpperAffineComp l y),?_,
    ((prod_bound hou (prod_bound hl hy)).trans (le_add_of_nonneg_left hb')).trans ht⟩
  rw [he,← originalUpperAffineComp_assoc g u,← hgu,
    originalUpperAffineComp_assoc (originalUpperAffineComp l x),
    ← originalUpperAffineComp_assoc (originalUpperAffineInv l) l,
    (originalUpperAffineComp_inv l).1,zero_comp]

#print axioms fixed_cover
end PaperII.LAChart
end

/-! Cost in the original coefficient space with two or three additional nodes. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

open PaperII.LFChart (Law sample_volume)
private theorem net_polynomials {W : ℝ} (h : 8 ≤ W) :
    orderedRadius W ≤ W^11 ∧
    orderedFactor W ≤ W^11 ∧ 3888 ≤ W^11 := by
  have h1 : 1 ≤ W := by linarith
  have hp (i : ℕ) (hi : i ≤ 7) : W^i ≤ W^7 := pow_le_pow_right₀ h1 hi
  have hw : 3888 ≤ W^4 :=
    (by norm_num : (3888:ℝ) ≤ 8^4).trans (pow_le_pow_left₀ (by norm_num) h 4)
  have h11 : 3888*W^7 ≤ W^11 := (mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ W^7)).trans_eq (by rw [← pow_add])
  have h0 := one_le_pow₀ (n:=7) h1
  have hW : W ≤ W^7 := by simpa only [pow_one] using hp 1 (by decide)
  unfold orderedRadius orderedFactor prodCost
  refine ⟨?_,?_,?_⟩ <;> linarith only [h11,h0,hW,hp 2 (by decide),
    hp 3 (by decide),hp 4 (by decide),hp 5 (by decide),hp 6 (by decide)]


theorem common_law (a t β : ℝ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ r, r = 2 ∨ r = 3 → Law a t β E r := by
  obtain ⟨x,hx,X⟩ := real_mixed 11 2 a t β
  obtain ⟨y,_,Z⟩ := real_mixed 11 3 a t β
  refine ⟨max x y,hx.trans (le_max_left _ _),?_⟩
  intro r hr P K Δ n nets hP hK hk hΔ hn S hs
  have hb (z : ℝ) (hz : z ≤ max x y) :
      ENNReal.ofReal (P^z * Δ⁻¹) * (n : ℝ≥0∞)^r ≤
      ENNReal.ofReal (P^(max x y) * Δ⁻¹) * (n : ℝ≥0∞)^r := by
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hz) (by positivity))
  rcases hr with rfl|rfl
  · exact (X P K Δ n nets hP hK hk hΔ hn S hs).trans (hb _ (le_max_left _ _))
  · exact (Z P K Δ n nets hP hK hk hΔ hn S hs).trans (hb _ (le_max_right _ _))


theorem price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {m : ℕ} {P K C G H U W B : ℝ} {Y : Set (CoefficientSpace 11)},
      (m = 2 ∨ m = 3) → 2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^80 ≤ C →
      0 < G → 1 ≤ H → 1 ≤ U → 1 ≤ W → Frames m P K β C G H U W B Y →
      coefficientMeasure 11 Y ≤ ENNReal.ofReal (P^E*C^6 * (G⁻¹ * (H^2*U^2*W*(max H (U*W))^2)^m)) := by
  obtain ⟨E,hE,he⟩ := common_law f (↑(n*11:ℕ)) β
  refine ⟨E,hE,?_⟩
  intro m P K C G H U W B Y hm hP hK hk hB hb hc hG hH hu hw h
  have h1 : 1 ≤ B := by linarith
  have hC := (one_le_pow₀ h1).trans hc
  obtain ⟨hrad,hfac,hmul⟩ := net_polynomials hB
  have hcost : 3888*(orderedFactor B)^5 ≤ C := by
    have : 0 ≤ orderedFactor B := by unfold orderedFactor prodCost; positivity
    calc
      _ ≤ B^11*(B^11)^5 := by gcongr
      _ ≤ B^80 := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := hc
  have hrad' : orderedRadius B ≤ P^((n*11:ℕ):ℝ) := by
    rw [Real.rpow_natCast,pow_mul]
    exact hrad.trans (pow_le_pow_left₀ (by positivity) hb _)
  have hh := fixed_cover hH hu hw h1 hC hcost hrad' hG h
  simpa only [mul_one] using sample_volume (by omega) (he m hm) hP hK hk hC hh

#print axioms net_polynomials
#print axioms common_law
#print axioms price
end PaperII.LAChart
end

/-! II1592–1633. The estimate holds uniformly for an arbitrary finite
cover, including repetitions of the displacement indices up to the
stated multiplicity. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

open PaperII.DChart (index)
open MeasureTheory

theorem volume_union (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {ι : Type} {P K C H B D : ℝ} {Y : Set (CoefficientSpace 11)}
      (S : Finset ι) (large : ι → Bool) (U W : ι → ℝ) (V : ι → Set (CoefficientSpace 11)),
      2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^80 ≤ C → 1 ≤ H → 1 ≤ D →
      (∀ i ∈ S, 1 ≤ U i) → (∀ i ∈ S, 1 ≤ W i) →
      (∀ i ∈ S, if large i then H ≤ U i * W i else U i * W i ≤ D*H) →
      (∀ i ∈ S, Frames (if large i then 2 else 3) P K β C
        (if large i then H^744*(U i)^1017*(W i)^750 else H^1726) H (U i) (W i) B (V i)) →
      (∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) →
      Y ⊆ ⋃ i ∈ S, V i →
      coefficientMeasure 11 Y ≤ ENNReal.ofReal (16 * (P^E*C^6) * D^13 * H^(-(1139:ℝ))) := by
  obtain ⟨E,hE,he⟩ := price f β n
  refine ⟨E,hE,?_⟩
  intro ι P K C H B D Y S large U W V hP hK hk hB hb hc hH hD hu hw hr hF hm hy
  have hp : 0 < P := by linarith
  let cost := fun i => P^E*C^6 * Weight H (U i) (W i) (large i)
  have hn (i) (hi : i ∈ S) : 0 ≤ cost i := by
    have h1 := hu i hi
    have h2 := hw i hi
    unfold cost Weight
    split <;> positivity
  have hprice (i) (hi : i ∈ S) :
      coefficientMeasure 11 (V i) ≤ ENNReal.ofReal (cost i) := by
    have h1 := hu i hi
    have h2 := hw i hi
    have hg : 0 < (if large i then H^744*(U i)^1017*(W i)^750 else H^1726) := by split <;> positivity
    exact he (m:=if large i then 2 else 3) (by split <;> simp) hP hK hk hB hb hc hg
      hH h1 h2 (hF i hi)
  refine (measure_mono hy).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hprice).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal (weight_sum S large U W cost hH hD (by positivity)
    hu hw hr (fun _ _ => le_rfl) hm)

#print axioms volume_union
end PaperII.LAChart
end
