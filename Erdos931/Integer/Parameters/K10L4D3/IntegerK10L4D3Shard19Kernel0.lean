module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard18ModAssembly

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 63→ZMod 1009 := fun i =>
  (if i.val < 31 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (899:ZMod 1009)
    else
      (if i.val < 2 then
      (136:ZMod 1009)
    else
      (411:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (214:ZMod 1009)
    else
      (171:ZMod 1009))
    else
      (if i.val < 6 then
      (655:ZMod 1009)
    else
      (364:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (177:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 23 then
      (if i.val < 19 then
      (if i.val < 17 then
      (if i.val < 16 then
      (2:ZMod 1009)
    else
      (377:ZMod 1009))
    else
      (if i.val < 18 then
      (379:ZMod 1009)
    else
      (111:ZMod 1009)))
    else
      (if i.val < 21 then
      (if i.val < 20 then
      (510:ZMod 1009)
    else
      (639:ZMod 1009))
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 27 then
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (925:ZMod 1009))
    else
      (if i.val < 26 then
      (591:ZMod 1009)
    else
      (392:ZMod 1009)))
    else
      (if i.val < 29 then
      (if i.val < 28 then
      (417:ZMod 1009)
    else
      (661:ZMod 1009))
    else
      (if i.val < 30 then
      (775:ZMod 1009)
    else
      (446:ZMod 1009))))))
    else
      (if i.val < 47 then
      (if i.val < 39 then
      (if i.val < 35 then
      (if i.val < 33 then
      (if i.val < 32 then
      (838:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 37 then
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      (468:ZMod 1009)
    else
      (435:ZMod 1009))
    else
      (if i.val < 42 then
      (903:ZMod 1009)
    else
      (749:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (278:ZMod 1009)
    else
      (194:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 55 then
      (if i.val < 51 then
      (if i.val < 49 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (344:ZMod 1009))
    else
      (if i.val < 50 then
      (42:ZMod 1009)
    else
      (329:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (270:ZMod 1009)
    else
      (240:ZMod 1009))
    else
      (if i.val < 54 then
      (516:ZMod 1009)
    else
      (276:ZMod 1009))))
    else
      (if i.val < 59 then
      (if i.val < 57 then
      (if i.val < 56 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 61 then
      (if i.val < 60 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals0 : List ℕ := [899,136,411,214,171,655,364,177,0,0,0,0,0,0,0,2,377,379,111,510,639,0,0,0,925,591,392,417,661,775,446,838,0,0,0,0,0,0,0,468,435,903,749,278,194,0,0,0,344,42,329,270,240,516,276,1,0,0,0,0,0,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 63 => (kernel0 k).val) = kerVals0 := by decide +kernel
theorem k0row0 : dotZ (uRowsMod.getD 0 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row1 : dotZ (uRowsMod.getD 1 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row2 : dotZ (uRowsMod.getD 2 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row3 : dotZ (uRowsMod.getD 3 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row4 : dotZ (uRowsMod.getD 4 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row5 : dotZ (uRowsMod.getD 5 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row6 : dotZ (uRowsMod.getD 6 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row7 : dotZ (uRowsMod.getD 7 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row8 : dotZ (uRowsMod.getD 8 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row9 : dotZ (uRowsMod.getD 9 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row10 : dotZ (uRowsMod.getD 10 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row11 : dotZ (uRowsMod.getD 11 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row12 : dotZ (uRowsMod.getD 12 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row13 : dotZ (uRowsMod.getD 13 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row14 : dotZ (uRowsMod.getD 14 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row15 : dotZ (uRowsMod.getD 15 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row16 : dotZ (uRowsMod.getD 16 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row17 : dotZ (uRowsMod.getD 17 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row18 : dotZ (uRowsMod.getD 18 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row19 : dotZ (uRowsMod.getD 19 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row20 : dotZ (uRowsMod.getD 20 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row21 : dotZ (uRowsMod.getD 21 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row22 : dotZ (uRowsMod.getD 22 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row23 : dotZ (uRowsMod.getD 23 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row24 : dotZ (uRowsMod.getD 24 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row25 : dotZ (uRowsMod.getD 25 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row26 : dotZ (uRowsMod.getD 26 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row27 : dotZ (uRowsMod.getD 27 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row28 : dotZ (uRowsMod.getD 28 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row29 : dotZ (uRowsMod.getD 29 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row30 : dotZ (uRowsMod.getD 30 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row31 : dotZ (uRowsMod.getD 31 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row32 : dotZ (uRowsMod.getD 32 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row33 : dotZ (uRowsMod.getD 33 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row34 : dotZ (uRowsMod.getD 34 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row35 : dotZ (uRowsMod.getD 35 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row36 : dotZ (uRowsMod.getD 36 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row37 : dotZ (uRowsMod.getD 37 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row38 : dotZ (uRowsMod.getD 38 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row39 : dotZ (uRowsMod.getD 39 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row40 : dotZ (uRowsMod.getD 40 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row41 : dotZ (uRowsMod.getD 41 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row42 : dotZ (uRowsMod.getD 42 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row43 : dotZ (uRowsMod.getD 43 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row44 : dotZ (uRowsMod.getD 44 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row45 : dotZ (uRowsMod.getD 45 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row46 : dotZ (uRowsMod.getD 46 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row47 : dotZ (uRowsMod.getD 47 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row48 : dotZ (uRowsMod.getD 48 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row49 : dotZ (uRowsMod.getD 49 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row50 : dotZ (uRowsMod.getD 50 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row51 : dotZ (uRowsMod.getD 51 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row52 : dotZ (uRowsMod.getD 52 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row53 : dotZ (uRowsMod.getD 53 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row54 : dotZ (uRowsMod.getD 54 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row55 : dotZ (uRowsMod.getD 55 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row56 : dotZ (uRowsMod.getD 56 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row57 : dotZ (uRowsMod.getD 57 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row58 : dotZ (uRowsMod.getD 58 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row59 : dotZ (uRowsMod.getD 59 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 60) (colsLen := 63) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 60) (N := 63) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
  intro i
  fin_cases i
  · exact k0row0
  · exact k0row1
  · exact k0row2
  · exact k0row3
  · exact k0row4
  · exact k0row5
  · exact k0row6
  · exact k0row7
  · exact k0row8
  · exact k0row9
  · exact k0row10
  · exact k0row11
  · exact k0row12
  · exact k0row13
  · exact k0row14
  · exact k0row15
  · exact k0row16
  · exact k0row17
  · exact k0row18
  · exact k0row19
  · exact k0row20
  · exact k0row21
  · exact k0row22
  · exact k0row23
  · exact k0row24
  · exact k0row25
  · exact k0row26
  · exact k0row27
  · exact k0row28
  · exact k0row29
  · exact k0row30
  · exact k0row31
  · exact k0row32
  · exact k0row33
  · exact k0row34
  · exact k0row35
  · exact k0row36
  · exact k0row37
  · exact k0row38
  · exact k0row39
  · exact k0row40
  · exact k0row41
  · exact k0row42
  · exact k0row43
  · exact k0row44
  · exact k0row45
  · exact k0row46
  · exact k0row47
  · exact k0row48
  · exact k0row49
  · exact k0row50
  · exact k0row51
  · exact k0row52
  · exact k0row53
  · exact k0row54
  · exact k0row55
  · exact k0row56
  · exact k0row57
  · exact k0row58
  · exact k0row59

def kernel1 : Fin 63→ZMod 1009 := fun i =>
  (if i.val < 31 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (162:ZMod 1009)
    else
      (if i.val < 2 then
      (783:ZMod 1009)
    else
      (72:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (342:ZMod 1009)
    else
      (873:ZMod 1009))
    else
      (if i.val < 6 then
      (389:ZMod 1009)
    else
      (835:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (477:ZMod 1009)
    else
      (281:ZMod 1009))
    else
      (if i.val < 10 then
      (784:ZMod 1009)
    else
      (606:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (825:ZMod 1009)
    else
      (669:ZMod 1009))
    else
      (if i.val < 14 then
      (732:ZMod 1009)
    else
      (376:ZMod 1009)))))
    else
      (if i.val < 23 then
      (if i.val < 19 then
      (if i.val < 17 then
      (if i.val < 16 then
      (444:ZMod 1009)
    else
      (110:ZMod 1009))
    else
      (if i.val < 18 then
      (482:ZMod 1009)
    else
      (360:ZMod 1009)))
    else
      (if i.val < 21 then
      (if i.val < 20 then
      (144:ZMod 1009)
    else
      (484:ZMod 1009))
    else
      (if i.val < 22 then
      (637:ZMod 1009)
    else
      (820:ZMod 1009))))
    else
      (if i.val < 27 then
      (if i.val < 25 then
      (if i.val < 24 then
      (468:ZMod 1009)
    else
      (192:ZMod 1009))
    else
      (if i.val < 26 then
      (542:ZMod 1009)
    else
      (685:ZMod 1009)))
    else
      (if i.val < 29 then
      (if i.val < 28 then
      (53:ZMod 1009)
    else
      (200:ZMod 1009))
    else
      (if i.val < 30 then
      (750:ZMod 1009)
    else
      (845:ZMod 1009))))))
    else
      (if i.val < 47 then
      (if i.val < 39 then
      (if i.val < 35 then
      (if i.val < 33 then
      (if i.val < 32 then
      (75:ZMod 1009)
    else
      (305:ZMod 1009))
    else
      (if i.val < 34 then
      (809:ZMod 1009)
    else
      (460:ZMod 1009)))
    else
      (if i.val < 37 then
      (if i.val < 36 then
      (794:ZMod 1009)
    else
      (494:ZMod 1009))
    else
      (if i.val < 38 then
      (72:ZMod 1009)
    else
      (758:ZMod 1009))))
    else
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      (581:ZMod 1009)
    else
      (215:ZMod 1009))
    else
      (if i.val < 42 then
      (361:ZMod 1009)
    else
      (511:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (8:ZMod 1009)
    else
      (87:ZMod 1009))
    else
      (if i.val < 46 then
      (338:ZMod 1009)
    else
      (881:ZMod 1009)))))
    else
      (if i.val < 55 then
      (if i.val < 51 then
      (if i.val < 49 then
      (if i.val < 48 then
      (180:ZMod 1009)
    else
      (287:ZMod 1009))
    else
      (if i.val < 50 then
      (409:ZMod 1009)
    else
      (448:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (58:ZMod 1009)
    else
      (519:ZMod 1009))
    else
      (if i.val < 54 then
      (635:ZMod 1009)
    else
      (249:ZMod 1009))))
    else
      (if i.val < 59 then
      (if i.val < 57 then
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (507:ZMod 1009))
    else
      (if i.val < 58 then
      (220:ZMod 1009)
    else
      (350:ZMod 1009)))
    else
      (if i.val < 61 then
      (if i.val < 60 then
      (480:ZMod 1009)
    else
      (456:ZMod 1009))
    else
      (if i.val < 62 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals1 : List ℕ := [162,783,72,342,873,389,835,477,281,784,606,825,669,732,376,444,110,482,360,144,484,637,820,468,192,542,685,53,200,750,845,75,305,809,460,794,494,72,758,581,215,361,511,8,87,338,881,180,287,409,448,58,519,635,249,0,507,220,350,480,456,1,0]
theorem kerVals1_eq : List.ofFn (fun k : Fin 63 => (kernel1 k).val) = kerVals1 := by decide +kernel
theorem k1row0 : dotZ (uRowsMod.getD 0 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row1 : dotZ (uRowsMod.getD 1 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row2 : dotZ (uRowsMod.getD 2 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row3 : dotZ (uRowsMod.getD 3 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row4 : dotZ (uRowsMod.getD 4 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row5 : dotZ (uRowsMod.getD 5 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row6 : dotZ (uRowsMod.getD 6 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row7 : dotZ (uRowsMod.getD 7 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row8 : dotZ (uRowsMod.getD 8 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row9 : dotZ (uRowsMod.getD 9 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row10 : dotZ (uRowsMod.getD 10 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row11 : dotZ (uRowsMod.getD 11 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row12 : dotZ (uRowsMod.getD 12 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row13 : dotZ (uRowsMod.getD 13 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row14 : dotZ (uRowsMod.getD 14 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row15 : dotZ (uRowsMod.getD 15 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row16 : dotZ (uRowsMod.getD 16 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row17 : dotZ (uRowsMod.getD 17 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row18 : dotZ (uRowsMod.getD 18 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row19 : dotZ (uRowsMod.getD 19 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row20 : dotZ (uRowsMod.getD 20 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row21 : dotZ (uRowsMod.getD 21 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row22 : dotZ (uRowsMod.getD 22 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row23 : dotZ (uRowsMod.getD 23 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row24 : dotZ (uRowsMod.getD 24 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row25 : dotZ (uRowsMod.getD 25 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row26 : dotZ (uRowsMod.getD 26 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row27 : dotZ (uRowsMod.getD 27 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row28 : dotZ (uRowsMod.getD 28 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row29 : dotZ (uRowsMod.getD 29 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row30 : dotZ (uRowsMod.getD 30 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row31 : dotZ (uRowsMod.getD 31 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row32 : dotZ (uRowsMod.getD 32 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row33 : dotZ (uRowsMod.getD 33 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row34 : dotZ (uRowsMod.getD 34 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row35 : dotZ (uRowsMod.getD 35 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row36 : dotZ (uRowsMod.getD 36 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row37 : dotZ (uRowsMod.getD 37 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row38 : dotZ (uRowsMod.getD 38 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row39 : dotZ (uRowsMod.getD 39 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row40 : dotZ (uRowsMod.getD 40 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row41 : dotZ (uRowsMod.getD 41 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row42 : dotZ (uRowsMod.getD 42 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row43 : dotZ (uRowsMod.getD 43 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row44 : dotZ (uRowsMod.getD 44 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row45 : dotZ (uRowsMod.getD 45 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row46 : dotZ (uRowsMod.getD 46 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row47 : dotZ (uRowsMod.getD 47 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row48 : dotZ (uRowsMod.getD 48 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row49 : dotZ (uRowsMod.getD 49 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row50 : dotZ (uRowsMod.getD 50 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row51 : dotZ (uRowsMod.getD 51 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row52 : dotZ (uRowsMod.getD 52 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row53 : dotZ (uRowsMod.getD 53 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row54 : dotZ (uRowsMod.getD 54 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row55 : dotZ (uRowsMod.getD 55 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row56 : dotZ (uRowsMod.getD 56 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row57 : dotZ (uRowsMod.getD 57 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row58 : dotZ (uRowsMod.getD 58 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row59 : dotZ (uRowsMod.getD 59 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 60) (colsLen := 63) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 60) (N := 63) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
  intro i
  fin_cases i
  · exact k1row0
  · exact k1row1
  · exact k1row2
  · exact k1row3
  · exact k1row4
  · exact k1row5
  · exact k1row6
  · exact k1row7
  · exact k1row8
  · exact k1row9
  · exact k1row10
  · exact k1row11
  · exact k1row12
  · exact k1row13
  · exact k1row14
  · exact k1row15
  · exact k1row16
  · exact k1row17
  · exact k1row18
  · exact k1row19
  · exact k1row20
  · exact k1row21
  · exact k1row22
  · exact k1row23
  · exact k1row24
  · exact k1row25
  · exact k1row26
  · exact k1row27
  · exact k1row28
  · exact k1row29
  · exact k1row30
  · exact k1row31
  · exact k1row32
  · exact k1row33
  · exact k1row34
  · exact k1row35
  · exact k1row36
  · exact k1row37
  · exact k1row38
  · exact k1row39
  · exact k1row40
  · exact k1row41
  · exact k1row42
  · exact k1row43
  · exact k1row44
  · exact k1row45
  · exact k1row46
  · exact k1row47
  · exact k1row48
  · exact k1row49
  · exact k1row50
  · exact k1row51
  · exact k1row52
  · exact k1row53
  · exact k1row54
  · exact k1row55
  · exact k1row56
  · exact k1row57
  · exact k1row58
  · exact k1row59

def kernel2 : Fin 63→ZMod 1009 := fun i =>
  (if i.val < 31 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (25:ZMod 1009)
    else
      (if i.val < 2 then
      (275:ZMod 1009)
    else
      (399:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (227:ZMod 1009)
    else
      (798:ZMod 1009))
    else
      (if i.val < 6 then
      (131:ZMod 1009)
    else
      (788:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (113:ZMod 1009)
    else
      (317:ZMod 1009))
    else
      (if i.val < 10 then
      (346:ZMod 1009)
    else
      (412:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (96:ZMod 1009)
    else
      (493:ZMod 1009))
    else
      (if i.val < 14 then
      (240:ZMod 1009)
    else
      (74:ZMod 1009)))))
    else
      (if i.val < 23 then
      (if i.val < 19 then
      (if i.val < 17 then
      (if i.val < 16 then
      (554:ZMod 1009)
    else
      (618:ZMod 1009))
    else
      (if i.val < 18 then
      (602:ZMod 1009)
    else
      (387:ZMod 1009)))
    else
      (if i.val < 21 then
      (if i.val < 20 then
      (939:ZMod 1009)
    else
      (590:ZMod 1009))
    else
      (if i.val < 22 then
      (708:ZMod 1009)
    else
      (518:ZMod 1009))))
    else
      (if i.val < 27 then
      (if i.val < 25 then
      (if i.val < 24 then
      (730:ZMod 1009)
    else
      (989:ZMod 1009))
    else
      (if i.val < 26 then
      (974:ZMod 1009)
    else
      (488:ZMod 1009)))
    else
      (if i.val < 29 then
      (if i.val < 28 then
      (146:ZMod 1009)
    else
      (918:ZMod 1009))
    else
      (if i.val < 30 then
      (690:ZMod 1009)
    else
      (874:ZMod 1009))))))
    else
      (if i.val < 47 then
      (if i.val < 39 then
      (if i.val < 35 then
      (if i.val < 33 then
      (if i.val < 32 then
      (196:ZMod 1009)
    else
      (651:ZMod 1009))
    else
      (if i.val < 34 then
      (569:ZMod 1009)
    else
      (51:ZMod 1009)))
    else
      (if i.val < 37 then
      (if i.val < 36 then
      (835:ZMod 1009)
    else
      (699:ZMod 1009))
    else
      (if i.val < 38 then
      (345:ZMod 1009)
    else
      (520:ZMod 1009))))
    else
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      (706:ZMod 1009)
    else
      (499:ZMod 1009))
    else
      (if i.val < 42 then
      (353:ZMod 1009)
    else
      (887:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (788:ZMod 1009)
    else
      (633:ZMod 1009))
    else
      (if i.val < 46 then
      (605:ZMod 1009)
    else
      (621:ZMod 1009)))))
    else
      (if i.val < 55 then
      (if i.val < 51 then
      (if i.val < 49 then
      (if i.val < 48 then
      (99:ZMod 1009)
    else
      (472:ZMod 1009))
    else
      (if i.val < 50 then
      (20:ZMod 1009)
    else
      (489:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (162:ZMod 1009)
    else
      (365:ZMod 1009))
    else
      (if i.val < 54 then
      (999:ZMod 1009)
    else
      (608:ZMod 1009))))
    else
      (if i.val < 59 then
      (if i.val < 57 then
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (411:ZMod 1009))
    else
      (if i.val < 58 then
      (655:ZMod 1009)
    else
      (54:ZMod 1009)))
    else
      (if i.val < 61 then
      (if i.val < 60 then
      (286:ZMod 1009)
    else
      (578:ZMod 1009))
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))))))
def kerVals2 : List ℕ := [25,275,399,227,798,131,788,113,317,346,412,96,493,240,74,554,618,602,387,939,590,708,518,730,989,974,488,146,918,690,874,196,651,569,51,835,699,345,520,706,499,353,887,788,633,605,621,99,472,20,489,162,365,999,608,0,411,655,54,286,578,0,1]
theorem kerVals2_eq : List.ofFn (fun k : Fin 63 => (kernel2 k).val) = kerVals2 := by decide +kernel
theorem k2row0 : dotZ (uRowsMod.getD 0 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row1 : dotZ (uRowsMod.getD 1 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row2 : dotZ (uRowsMod.getD 2 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row3 : dotZ (uRowsMod.getD 3 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row4 : dotZ (uRowsMod.getD 4 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row5 : dotZ (uRowsMod.getD 5 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row6 : dotZ (uRowsMod.getD 6 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row7 : dotZ (uRowsMod.getD 7 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row8 : dotZ (uRowsMod.getD 8 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row9 : dotZ (uRowsMod.getD 9 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row10 : dotZ (uRowsMod.getD 10 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row11 : dotZ (uRowsMod.getD 11 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row12 : dotZ (uRowsMod.getD 12 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row13 : dotZ (uRowsMod.getD 13 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row14 : dotZ (uRowsMod.getD 14 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row15 : dotZ (uRowsMod.getD 15 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row16 : dotZ (uRowsMod.getD 16 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row17 : dotZ (uRowsMod.getD 17 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row18 : dotZ (uRowsMod.getD 18 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row19 : dotZ (uRowsMod.getD 19 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row20 : dotZ (uRowsMod.getD 20 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row21 : dotZ (uRowsMod.getD 21 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row22 : dotZ (uRowsMod.getD 22 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row23 : dotZ (uRowsMod.getD 23 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row24 : dotZ (uRowsMod.getD 24 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row25 : dotZ (uRowsMod.getD 25 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row26 : dotZ (uRowsMod.getD 26 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row27 : dotZ (uRowsMod.getD 27 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row28 : dotZ (uRowsMod.getD 28 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row29 : dotZ (uRowsMod.getD 29 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row30 : dotZ (uRowsMod.getD 30 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row31 : dotZ (uRowsMod.getD 31 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row32 : dotZ (uRowsMod.getD 32 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row33 : dotZ (uRowsMod.getD 33 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row34 : dotZ (uRowsMod.getD 34 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row35 : dotZ (uRowsMod.getD 35 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row36 : dotZ (uRowsMod.getD 36 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row37 : dotZ (uRowsMod.getD 37 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row38 : dotZ (uRowsMod.getD 38 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row39 : dotZ (uRowsMod.getD 39 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row40 : dotZ (uRowsMod.getD 40 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row41 : dotZ (uRowsMod.getD 41 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row42 : dotZ (uRowsMod.getD 42 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row43 : dotZ (uRowsMod.getD 43 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row44 : dotZ (uRowsMod.getD 44 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row45 : dotZ (uRowsMod.getD 45 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row46 : dotZ (uRowsMod.getD 46 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row47 : dotZ (uRowsMod.getD 47 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row48 : dotZ (uRowsMod.getD 48 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row49 : dotZ (uRowsMod.getD 49 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row50 : dotZ (uRowsMod.getD 50 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row51 : dotZ (uRowsMod.getD 51 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row52 : dotZ (uRowsMod.getD 52 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row53 : dotZ (uRowsMod.getD 53 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row54 : dotZ (uRowsMod.getD 54 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row55 : dotZ (uRowsMod.getD 55 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row56 : dotZ (uRowsMod.getD 56 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row57 : dotZ (uRowsMod.getD 57 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row58 : dotZ (uRowsMod.getD 58 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row59 : dotZ (uRowsMod.getD 59 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 60) (colsLen := 63) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 60) (N := 63) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
  intro i
  fin_cases i
  · exact k2row0
  · exact k2row1
  · exact k2row2
  · exact k2row3
  · exact k2row4
  · exact k2row5
  · exact k2row6
  · exact k2row7
  · exact k2row8
  · exact k2row9
  · exact k2row10
  · exact k2row11
  · exact k2row12
  · exact k2row13
  · exact k2row14
  · exact k2row15
  · exact k2row16
  · exact k2row17
  · exact k2row18
  · exact k2row19
  · exact k2row20
  · exact k2row21
  · exact k2row22
  · exact k2row23
  · exact k2row24
  · exact k2row25
  · exact k2row26
  · exact k2row27
  · exact k2row28
  · exact k2row29
  · exact k2row30
  · exact k2row31
  · exact k2row32
  · exact k2row33
  · exact k2row34
  · exact k2row35
  · exact k2row36
  · exact k2row37
  · exact k2row38
  · exact k2row39
  · exact k2row40
  · exact k2row41
  · exact k2row42
  · exact k2row43
  · exact k2row44
  · exact k2row45
  · exact k2row46
  · exact k2row47
  · exact k2row48
  · exact k2row49
  · exact k2row50
  · exact k2row51
  · exact k2row52
  · exact k2row53
  · exact k2row54
  · exact k2row55
  · exact k2row56
  · exact k2row57
  · exact k2row58
  · exact k2row59
end
end Conjectures.Erdos.P931.IntegerK10L4D3
