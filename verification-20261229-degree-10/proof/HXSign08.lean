import HXPerm
import HXColumn08
import HXBundle

namespace PaperII.Finite10.C08
open PaperII.Finite78.LU (P reduced)
open PaperII.Finite10.LU
open PaperII.Finite9.Signed (acts)
private theorem block0 : checkSlice (fun j => good A L U piv mask j = true) 0 := by
  unfold checkSlice
  decide +kernel
#print axioms block0
private theorem block1 : checkSlice (fun j => good A L U piv mask j = true) 1 := by
  unfold checkSlice
  decide +kernel
#print axioms block1
private theorem block2 : checkSlice (fun j => good A L U piv mask j = true) 2 := by
  unfold checkSlice
  decide +kernel
#print axioms block2
private theorem block3 : checkSlice (fun j => good A L U piv mask j = true) 3 := by
  unfold checkSlice
  decide +kernel
#print axioms block3
private theorem block4 : checkSlice (fun j => good A L U piv mask j = true) 4 := by
  unfold checkSlice
  decide +kernel
#print axioms block4
private theorem block5 : checkSlice (fun j => good A L U piv mask j = true) 5 := by
  unfold checkSlice
  decide +kernel
#print axioms block5
private theorem block6 : checkSlice (fun j => good A L U piv mask j = true) 6 := by
  unfold checkSlice
  decide +kernel
#print axioms block6
private theorem block7 : checkSlice (fun j => good A L U piv mask j = true) 7 := by
  unfold checkSlice
  decide +kernel
#print axioms block7
private theorem block8 : checkSlice (fun j => good A L U piv mask j = true) 8 := by
  unfold checkSlice
  decide +kernel
#print axioms block8
private theorem block9 : checkSlice (fun j => good A L U piv mask j = true) 9 := by
  unfold checkSlice
  decide +kernel
#print axioms block9
private theorem block10 : checkSlice (fun j => good A L U piv mask j = true) 10 := by
  unfold checkSlice
  decide +kernel
#print axioms block10
private theorem block11 : checkSlice (fun j => good A L U piv mask j = true) 11 := by
  unfold checkSlice
  decide +kernel
#print axioms block11
private theorem block12 : checkSlice (fun j => good A L U piv mask j = true) 12 := by
  unfold checkSlice
  decide +kernel
#print axioms block12
private theorem block13 : checkSlice (fun j => good A L U piv mask j = true) 13 := by
  unfold checkSlice
  decide +kernel
#print axioms block13
private theorem block14 : checkSlice (fun j => good A L U piv mask j = true) 14 := by
  unfold checkSlice
  decide +kernel
#print axioms block14
private theorem block : ∀ j, (fun j => good A L U piv mask j = true) j :=
  assemble (test := fun j => good A L U piv mask j = true) block0 block1 block2 block3 block4 block5 block6 block7 block8 block9 block10 block11 block12 block13 block14
#print axioms block
private def start : ℕ := 0x11c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
private def target : ℕ := 0xb22e860304b5240aa2e4f13c8c63307b3f9082c4833acc34250e428ea40d013dd044087c38d0f3f4fc3ecfa3e491414f63d4f43cd13440f03bcee3b4ec42d063a4e63a0e7395143fcf8390e21b8c925c8f430d138489204a92e11740057380882c0c233511348bd37cc831c5c18d1841cce470c02fc66328bc2ed1b454d52dcad310b42cd1a434cf2bcae2d8ac2ad16358c52a08011c6a2151234cbe378841781a0f09a464d8374962549b23092368d4370412349322c8a364d036c8616c9e21c8235ccb29c7e1f4a12607f28ca60985827c8e0b8a22944d1649c1c46d280a41a4682506b1949d1e864188991c8611e45f174761bc5a1e02a1187419c3e1dc420a0701383d1584a124751b055114441cc50150400fc52130530ec181444b0e8480ac4f0e4430c4360e0320b4350dc2f0a4340943309c240c01408c2c0582207c1d0702106c19080170541e0381304810030110340f0280b0240801c06010030140200400

private theorem idDigits : ∀ i : Fin 285, PackedPerm.digit start i = i.val := by decide +kernel
private theorem endDigits : ∀ i : Fin 285, PackedPerm.digit target i = (piv i).val := by decide +kernel
private theorem folded : steps.foldl PackedPerm.step start = target := by decide +kernel
private theorem swaps : ∀ j, acts steps j = piv j :=
  PackedPerm.verify steps piv start target idDigits endDigits folded

#print axioms idDigits
#print axioms endDigits
#print axioms folded
#print axioms swaps

theorem ordered : (reduced A : Matrix (Fin 285) (Fin 285) _).det =
    ((700572*6^2145 : ℕ) : ZMod P) := by
  exact signed (A := A) (s := 2145) (r := 700572) L U mask piv steps (by decide +kernel)
    (fun j => (capacities j).2.2.2) block (by decide +kernel) swaps (by decide +kernel)
#print axioms ordered
end PaperII.Finite10.C08
