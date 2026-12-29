import HXPerm
import HXColumn03
import HXBundle

namespace PaperII.Finite10.C03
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
private def target : ℕ := 0x11c46d1a3691746518365143611328ca243916454d6440d543cd727d09284a0421121d89e1cd01444d442cd3428d1339033489c4090d1d47231cfa4307426c6f3e4d041452144952fcf02750433cc83f09a324fb41c501386a3c9061c470300f132cfe3344f12c6439cca3f4cc3186c2e0e613493118361b8333d0ae36c981a4f34003530cba3a4ff25cc12e4e8124f60d0c51145c374c43d499128b72c0dc308bc3ac962408a2bca5250bb3a86d24488204a43e0920b8b237c210808c16c543dc8f22cb1378be3b46b2248329cbd3b031194822988e2d0531302d0f8e1234b33806818c801e4ef19c852a4321885d1e0ee198842a01f0782a1dcb638c4717c37048110647b394b5388481787a390872ac44104562b4862a82f100552b0611f4100fc391fc601f030060381f8431601d0a4231684215c1c0a0221642c0ec08034130f42b0e83c06c2509c1a0902603c1505c0e050160180a030070240b008030140400400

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
    ((860374*6^2145 : ℕ) : ZMod P) := by
  exact signed (A := A) (s := 2145) (r := 860374) L U mask piv steps (by decide +kernel)
    (fun j => (capacities j).2.2.2) block (by decide +kernel) swaps (by decide +kernel)
#print axioms ordered
end PaperII.Finite10.C03
