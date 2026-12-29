import HXPerm
import HLColumn05
import HLBundle

namespace PaperII.Finite11.C05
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
private def target : ℕ := 0x603208b420fc54156439484109143c8653d572594750c5e528c6300cd42d610ad403f9521055d34542525514295c349444ed4c505533ed594095e1996211d651b53f4e94b3cd033e958414951946e118331313e4e4f93d45d2e5091842a100490596a0782e4f13251538534b3550b85688c57c8f58d1059914049680c5374c4f73b4bc2d5063fd0c4046831c1a1211844c36081174d9303d8ee3f4f22fcbb2485f44464454982784a4711a0753d4cd28519354bd4e3d0ec554bd3c55b31084580ca30d6433cc959cd3331693589a368d8355344b9273e0ef395003c0eb220ba2d06241cb74483f309163390d4649c0551b0380b084070152d498ea390b62b4be2c8c520ccb304d024cd425cd726cd927c081d12c494e938cb12b0871fc8e21494228992409d1a8a006ca21c8a32852b490e8388b02ac821f88d168632246c19c701a473064751c4760452a48ce7384af2a8811f45c164430f06b09c6f1104d0c05113c5214129488e6380ae2a4801f05b1603e0f4281084b1144e02806010020052137ca81ec570ec260b02f0c835480de29c7a1583a094290b40f0d11f374a61e4550e42405c180701f478dc294781503808c140300d0411d36ca41dc530dc2204c0900c00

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
    ((187378*6^3003 : ℕ) : ZMod P) := by
  exact signed (A := A) (s := 3003) (r := 187378) L U mask piv steps (by decide +kernel)
    (fun j => (capacities j).2.2.2) block (by decide +kernel) swaps (by decide +kernel)
#print axioms ordered
end PaperII.Finite11.C05
