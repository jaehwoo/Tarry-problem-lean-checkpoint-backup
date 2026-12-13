import PaperILean.CommonNullFinalTypes

noncomputable section
namespace PaperI.CommonNullAssignment.OriginalRibbonBandResult
open Set ModerateCorridor BoundedCharacteristic
private abbrev Plane := BoundedCharacteristic.Plane
variable {ι : Type} [DecidableEq ι] {k N N' e rt cp fs fd : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {E : Set Plane} {c d v : Plane → ℝ}
    {retain : Plane→Prop} {labels : Finset ι} {rep : ι→Plane} {fixed : ι→Fin 6→ℝ}
    {route : CertificateRoute} {tag : ℝ×ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B N e rt cp fs fd E c d v retain labels rep fixed route tag)

/-- Use a shorter derivative roster on precisely the same physical patch,
indexed labels, assigned dimensions, and prepared good set. -/
def truncate (hN : N'≤N) :
    OriginalRibbonBandResult F P Λ U B N' e rt cp fs fd E c d v retain labels rep fixed route tag := by
  let T := Q.certificate
  let O : ModerateCertificate P e N' (P^(max rt cp)) Q.a Q.b Q.w Q.h Q.cR Λ Q.l Q.r Q.core
      E c d labels rep fixed :=
    { T.original with
      vertical := fun h => ⟨fun x hx => ⟨fun j hj hJ => ((T.original.vertical h).1 x hx).1 j hj
        (by omega),((T.original.vertical h).1 x hx).2⟩,(T.original.vertical h).2⟩
      wide := fun h => ⟨(T.original.wide h).1,fun x hx => ⟨fun j hj hJ =>
        ((T.original.wide h).2.1 x hx).1 j hj (by omega),((T.original.wide h).2.1 x hx).2⟩,
        (T.original.wide h).2.2⟩ }
  let T' : JointRibbonCertificate P Λ (P^(max rt cp)) e N' (a:=Q.a) (b:=Q.b) (w:=Q.w)
      (h:=Q.h) (cP:=Q.cR) Q.l Q.r E Q.core c d v retain labels rep fixed _ _ :=
    { original := O
      prepared := {T.prepared with scalar_jets := fun q hq n i j hij => T.prepared.scalar_jets q hq n i j (hij.trans hN)}
      actual_patch := T.actual_patch
      seed_tall := fun h q hq => ⟨fun j hj hJ => (T.seed_tall h q hq).1 j hj (by omega),
        (T.seed_tall h q hq).2⟩
      seed_wide := fun h q hq => ⟨fun j hj hJ => (T.seed_wide h q hq).1 j hj (by omega),
        (T.seed_wide h q hq).2⟩
      fixed_area := T.fixed_area }
  exact { Q with
    certificate := T'
    tag_eq := Q.tag_eq
    longitudinal_eq := Q.longitudinal_eq
    transverse_eq := Q.transverse_eq
    format := Q.format
    actual_route := Q.actual_route }

theorem truncate_scale (hN : N'≤N) : (Q.truncate hN).scale=Q.scale := rfl

theorem truncate_good (hN : N'≤N) :
    (Q.truncate hN).certificate.prepared.goodParam=Q.certificate.prepared.goodParam := rfl

end PaperI.CommonNullAssignment.OriginalRibbonBandResult
