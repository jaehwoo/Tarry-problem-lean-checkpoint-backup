import HXPerm
import HLColumn22
import HLBundle

namespace PaperII.Finite11.C22
open PaperII.Finite78.LU (P reduced)
open PaperII.Finite11.LU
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
private theorem block15 : checkSlice (fun j => good A L U piv mask j = true) 15 := by
  unfold checkSlice
  decide +kernel
#print axioms block15
private theorem block16 : checkSlice (fun j => good A L U piv mask j = true) 16 := by
  unfold checkSlice
  decide +kernel
#print axioms block16
private theorem block17 : checkSlice (fun j => good A L U piv mask j = true) 17 := by
  unfold checkSlice
  decide +kernel
#print axioms block17
private theorem block18 : checkSlice (fun j => good A L U piv mask j = true) 18 := by
  unfold checkSlice
  decide +kernel
#print axioms block18
private theorem block19 : checkSlice (fun j => good A L U piv mask j = true) 19 := by
  unfold checkSlice
  decide +kernel
#print axioms block19
private theorem block20 : checkSlice (fun j => good A L U piv mask j = true) 20 := by
  unfold checkSlice
  decide +kernel
#print axioms block20
private theorem block21 : checkSlice (fun j => good A L U piv mask j = true) 21 := by
  unfold checkSlice
  decide +kernel
#print axioms block21
private theorem block22 : checkSlice (fun j => good A L U piv mask j = true) 22 := by
  unfold checkSlice
  decide +kernel
#print axioms block22
private theorem block23 : checkSlice (fun j => good A L U piv mask j = true) 23 := by
  unfold checkSlice
  decide +kernel
#print axioms block23
private theorem block24 : checkSlice (fun j => good A L U piv mask j = true) 24 := by
  unfold checkSlice
  decide +kernel
#print axioms block24
private theorem block25 : checkSlice (fun j => good A L U piv mask j = true) 25 := by
  unfold checkSlice
  decide +kernel
#print axioms block25
private theorem block26 : checkSlice (fun j => good A L U piv mask j = true) 26 := by
  unfold checkSlice
  decide +kernel
#print axioms block26
private theorem block27 : checkSlice (fun j => good A L U piv mask j = true) 27 := by
  unfold checkSlice
  decide +kernel
#print axioms block27
private theorem block28 : checkSlice (fun j => good A L U piv mask j = true) 28 := by
  unfold checkSlice
  decide +kernel
#print axioms block28
private theorem block29 : checkSlice (fun j => good A L U piv mask j = true) 29 := by
  unfold checkSlice
  decide +kernel
#print axioms block29
private theorem block30 : checkSlice (fun j => good A L U piv mask j = true) 30 := by
  unfold checkSlice
  decide +kernel
#print axioms block30
private theorem block31 : checkSlice (fun j => good A L U piv mask j = true) 31 := by
  unfold checkSlice
  decide +kernel
#print axioms block31
private theorem block32 : checkSlice (fun j => good A L U piv mask j = true) 32 := by
  unfold checkSlice
  decide +kernel
#print axioms block32
private theorem block : ∀ j, (fun j => good A L U piv mask j = true) j :=
  assemble (test := fun j => good A L U piv mask j = true) block0 block1 block2 block3 block4 block5 block6 block7 block8 block9 block10 block11 block12 block13 block14 block15 block16 block17 block18 block19 block20 block21 block22 block23 block24 block25 block26 block27 block28 block29 block30 block31 block32
#print axioms block
private def start : ℕ := 0x16a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a5254851d465154450d42505404fd3e4f53c4ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
private def target : ℕ := 0xc13e4fa3ed093b8b14ad2f420f7245264d0e93895c4392a4dd56560f03b55748d515414f548655014a531495215d51d4550d425054b4fd3e54d245113a4e5384ed614d5364f5654c1325792e4b52c4c5594a4ec4f16249527551224cce14854d2e92857cb9335465996a2c84120cbb44d034295a5a4e33f11058d68320f33d50443d024054e59ce73f90b56d64398fd22106414f43d914580f13c8ff5551c480eb3a8e83e1182f0e44311b47ce037cc33bd172bcb04011a478b416092395112a88a15916474b7348623310731cc634515378c2338c02fcd52b4ca44919374b8324a82d4cf2ccc4434da370ae2f4ac2acc52a4b6358d936c681f4821f8be2249734cd829c8d2686e278d72549632cd42989023c5d26cd022c8c27ca3294862148424ca220081270a12907c1ec6021ca00fc6d2609d1e85b2503b1fc991e44a2386a1a4761e0661c463190741dc3e1ac5e17c721705a184591c07515c55124441bc73150451342d19c6c14c2811c46138520e4421444012c500f43c13c3a10c4c0e02e1202508c360dc180d4320c4340bc2a0cc2b0a430098240b022050270541f0841c074200641a078130581b05c0e048110341003c0a0300b0240801c06010030140200400

private theorem idDigits : ∀ i : Fin 363, PackedPerm.digit start i = i.val := by decide +kernel
private theorem endDigits : ∀ i : Fin 363, PackedPerm.digit target i = (piv i).val := by decide +kernel
private theorem folded : steps.foldl PackedPerm.step start = target := by decide +kernel
private theorem swaps : ∀ j, acts steps j = piv j :=
  PackedPerm.verify steps piv start target idDigits endDigits folded

#print axioms idDigits
#print axioms endDigits
#print axioms folded
#print axioms swaps

theorem ordered : (reduced A : Matrix (Fin 363) (Fin 363) _).det =
    ((396672*6^3003 : ℕ) : ZMod P) := by
  exact signed (A := A) (s := 3003) (r := 396672) L U mask piv steps (by decide +kernel)
    (fun j => (capacities j).2.2.2) block (by decide +kernel) swaps (by decide +kernel)
#print axioms ordered
end PaperII.Finite11.C22
