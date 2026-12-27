module
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6Shard18ModAssembly

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK14L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 66→ZMod 1009 := fun i =>
  (if i.val < 33 then
      (if i.val < 16 then
      (if i.val < 8 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      (247:ZMod 1009)
    else
      (789:ZMod 1009))
    else
      (if i.val < 3 then
      (842:ZMod 1009)
    else
      (852:ZMod 1009)))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      (883:ZMod 1009)
    else
      (822:ZMod 1009))
    else
      (if i.val < 7 then
      (42:ZMod 1009)
    else
      (553:ZMod 1009))))
    else
      (if i.val < 12 then
      (if i.val < 10 then
      (if i.val < 9 then
      (564:ZMod 1009)
    else
      (706:ZMod 1009))
    else
      (if i.val < 11 then
      (55:ZMod 1009)
    else
      (411:ZMod 1009)))
    else
      (if i.val < 14 then
      (if i.val < 13 then
      (603:ZMod 1009)
    else
      (308:ZMod 1009))
    else
      (if i.val < 15 then
      (632:ZMod 1009)
    else
      (632:ZMod 1009)))))
    else
      (if i.val < 24 then
      (if i.val < 20 then
      (if i.val < 18 then
      (if i.val < 17 then
      (767:ZMod 1009)
    else
      (316:ZMod 1009))
    else
      (if i.val < 19 then
      (880:ZMod 1009)
    else
      (239:ZMod 1009)))
    else
      (if i.val < 22 then
      (if i.val < 21 then
      (863:ZMod 1009)
    else
      (957:ZMod 1009))
    else
      (if i.val < 23 then
      (89:ZMod 1009)
    else
      (116:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 26 then
      (if i.val < 25 then
      (518:ZMod 1009)
    else
      (467:ZMod 1009))
    else
      (if i.val < 27 then
      (903:ZMod 1009)
    else
      (495:ZMod 1009)))
    else
      (if i.val < 30 then
      (if i.val < 29 then
      (230:ZMod 1009)
    else
      (332:ZMod 1009))
    else
      (if i.val < 31 then
      (271:ZMod 1009)
    else
      (if i.val < 32 then
      (27:ZMod 1009)
    else
      (792:ZMod 1009)))))))
    else
      (if i.val < 49 then
      (if i.val < 41 then
      (if i.val < 37 then
      (if i.val < 35 then
      (if i.val < 34 then
      (838:ZMod 1009)
    else
      (915:ZMod 1009))
    else
      (if i.val < 36 then
      (939:ZMod 1009)
    else
      (859:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (322:ZMod 1009)
    else
      (759:ZMod 1009))
    else
      (if i.val < 40 then
      (488:ZMod 1009)
    else
      (1005:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (if i.val < 42 then
      (352:ZMod 1009)
    else
      (863:ZMod 1009))
    else
      (if i.val < 44 then
      (819:ZMod 1009)
    else
      (428:ZMod 1009)))
    else
      (if i.val < 47 then
      (if i.val < 46 then
      (486:ZMod 1009)
    else
      (671:ZMod 1009))
    else
      (if i.val < 48 then
      (644:ZMod 1009)
    else
      (462:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 53 then
      (if i.val < 51 then
      (if i.val < 50 then
      (1004:ZMod 1009)
    else
      (235:ZMod 1009))
    else
      (if i.val < 52 then
      (209:ZMod 1009)
    else
      (847:ZMod 1009)))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (690:ZMod 1009)
    else
      (694:ZMod 1009))
    else
      (if i.val < 56 then
      (64:ZMod 1009)
    else
      (368:ZMod 1009))))
    else
      (if i.val < 61 then
      (if i.val < 59 then
      (if i.val < 58 then
      (539:ZMod 1009)
    else
      (915:ZMod 1009))
    else
      (if i.val < 60 then
      (624:ZMod 1009)
    else
      (686:ZMod 1009)))
    else
      (if i.val < 63 then
      (if i.val < 62 then
      (980:ZMod 1009)
    else
      (346:ZMod 1009))
    else
      (if i.val < 64 then
      (1:ZMod 1009)
    else
      (if i.val < 65 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals0 : List ℕ := [247,789,842,852,883,822,42,553,564,706,55,411,603,308,632,632,767,316,880,239,863,957,89,116,518,467,903,495,230,332,271,27,792,838,915,939,859,322,759,488,1005,352,863,819,428,486,671,644,462,1004,235,209,847,690,694,64,368,539,915,624,686,980,346,1,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 66 => (kernel0 k).val) = kerVals0 := by decide +kernel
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
theorem k0row60 : dotZ (uRowsMod.getD 60 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row61 : dotZ (uRowsMod.getD 61 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row62 : dotZ (uRowsMod.getD 62 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 63) (colsLen := 66) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 63) (N := 66) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
  · exact k0row60
  · exact k0row61
  · exact k0row62

def kernel1 : Fin 66→ZMod 1009 := fun i =>
  (if i.val < 33 then
      (if i.val < 16 then
      (if i.val < 8 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      (429:ZMod 1009)
    else
      (888:ZMod 1009))
    else
      (if i.val < 3 then
      (640:ZMod 1009)
    else
      (552:ZMod 1009)))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      (708:ZMod 1009)
    else
      (638:ZMod 1009))
    else
      (if i.val < 7 then
      (919:ZMod 1009)
    else
      (537:ZMod 1009))))
    else
      (if i.val < 12 then
      (if i.val < 10 then
      (if i.val < 9 then
      (303:ZMod 1009)
    else
      (597:ZMod 1009))
    else
      (if i.val < 11 then
      (185:ZMod 1009)
    else
      (660:ZMod 1009)))
    else
      (if i.val < 14 then
      (if i.val < 13 then
      (84:ZMod 1009)
    else
      (521:ZMod 1009))
    else
      (if i.val < 15 then
      (344:ZMod 1009)
    else
      (979:ZMod 1009)))))
    else
      (if i.val < 24 then
      (if i.val < 20 then
      (if i.val < 18 then
      (if i.val < 17 then
      (78:ZMod 1009)
    else
      (391:ZMod 1009))
    else
      (if i.val < 19 then
      (802:ZMod 1009)
    else
      (447:ZMod 1009)))
    else
      (if i.val < 22 then
      (if i.val < 21 then
      (530:ZMod 1009)
    else
      (279:ZMod 1009))
    else
      (if i.val < 23 then
      (242:ZMod 1009)
    else
      (767:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 26 then
      (if i.val < 25 then
      (1008:ZMod 1009)
    else
      (298:ZMod 1009))
    else
      (if i.val < 27 then
      (174:ZMod 1009)
    else
      (258:ZMod 1009)))
    else
      (if i.val < 30 then
      (if i.val < 29 then
      (276:ZMod 1009)
    else
      (929:ZMod 1009))
    else
      (if i.val < 31 then
      (938:ZMod 1009)
    else
      (if i.val < 32 then
      (52:ZMod 1009)
    else
      (724:ZMod 1009)))))))
    else
      (if i.val < 49 then
      (if i.val < 41 then
      (if i.val < 37 then
      (if i.val < 35 then
      (if i.val < 34 then
      (203:ZMod 1009)
    else
      (271:ZMod 1009))
    else
      (if i.val < 36 then
      (158:ZMod 1009)
    else
      (156:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (968:ZMod 1009)
    else
      (97:ZMod 1009))
    else
      (if i.val < 40 then
      (958:ZMod 1009)
    else
      (670:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (if i.val < 42 then
      (47:ZMod 1009)
    else
      (479:ZMod 1009))
    else
      (if i.val < 44 then
      (221:ZMod 1009)
    else
      (534:ZMod 1009)))
    else
      (if i.val < 47 then
      (if i.val < 46 then
      (484:ZMod 1009)
    else
      (811:ZMod 1009))
    else
      (if i.val < 48 then
      (143:ZMod 1009)
    else
      (255:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 53 then
      (if i.val < 51 then
      (if i.val < 50 then
      (369:ZMod 1009)
    else
      (785:ZMod 1009))
    else
      (if i.val < 52 then
      (223:ZMod 1009)
    else
      (270:ZMod 1009)))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (113:ZMod 1009)
    else
      (112:ZMod 1009))
    else
      (if i.val < 56 then
      (399:ZMod 1009)
    else
      (159:ZMod 1009))))
    else
      (if i.val < 61 then
      (if i.val < 59 then
      (if i.val < 58 then
      (200:ZMod 1009)
    else
      (554:ZMod 1009))
    else
      (if i.val < 60 then
      (191:ZMod 1009)
    else
      (780:ZMod 1009)))
    else
      (if i.val < 63 then
      (if i.val < 62 then
      (501:ZMod 1009)
    else
      (132:ZMod 1009))
    else
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (if i.val < 65 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals1 : List ℕ := [429,888,640,552,708,638,919,537,303,597,185,660,84,521,344,979,78,391,802,447,530,279,242,767,1008,298,174,258,276,929,938,52,724,203,271,158,156,968,97,958,670,47,479,221,534,484,811,143,255,369,785,223,270,113,112,399,159,200,554,191,780,501,132,0,1,0]
theorem kerVals1_eq : List.ofFn (fun k : Fin 66 => (kernel1 k).val) = kerVals1 := by decide +kernel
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
theorem k1row60 : dotZ (uRowsMod.getD 60 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row61 : dotZ (uRowsMod.getD 61 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row62 : dotZ (uRowsMod.getD 62 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 63) (colsLen := 66) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 63) (N := 66) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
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
  · exact k1row60
  · exact k1row61
  · exact k1row62

def kernel2 : Fin 66→ZMod 1009 := fun i =>
  (if i.val < 33 then
      (if i.val < 16 then
      (if i.val < 8 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      (730:ZMod 1009)
    else
      (764:ZMod 1009))
    else
      (if i.val < 3 then
      (725:ZMod 1009)
    else
      (349:ZMod 1009)))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      (819:ZMod 1009)
    else
      (732:ZMod 1009))
    else
      (if i.val < 7 then
      (248:ZMod 1009)
    else
      (836:ZMod 1009))))
    else
      (if i.val < 12 then
      (if i.val < 10 then
      (if i.val < 9 then
      (642:ZMod 1009)
    else
      (978:ZMod 1009))
    else
      (if i.val < 11 then
      (300:ZMod 1009)
    else
      (415:ZMod 1009)))
    else
      (if i.val < 14 then
      (if i.val < 13 then
      (308:ZMod 1009)
    else
      (360:ZMod 1009))
    else
      (if i.val < 15 then
      (94:ZMod 1009)
    else
      (905:ZMod 1009)))))
    else
      (if i.val < 24 then
      (if i.val < 20 then
      (if i.val < 18 then
      (if i.val < 17 then
      (737:ZMod 1009)
    else
      (554:ZMod 1009))
    else
      (if i.val < 19 then
      (655:ZMod 1009)
    else
      (69:ZMod 1009)))
    else
      (if i.val < 22 then
      (if i.val < 21 then
      (535:ZMod 1009)
    else
      (712:ZMod 1009))
    else
      (if i.val < 23 then
      (238:ZMod 1009)
    else
      (203:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 26 then
      (if i.val < 25 then
      (693:ZMod 1009)
    else
      (355:ZMod 1009))
    else
      (if i.val < 27 then
      (518:ZMod 1009)
    else
      (66:ZMod 1009)))
    else
      (if i.val < 30 then
      (if i.val < 29 then
      (417:ZMod 1009)
    else
      (901:ZMod 1009))
    else
      (if i.val < 31 then
      (302:ZMod 1009)
    else
      (if i.val < 32 then
      (294:ZMod 1009)
    else
      (937:ZMod 1009)))))))
    else
      (if i.val < 49 then
      (if i.val < 41 then
      (if i.val < 37 then
      (if i.val < 35 then
      (if i.val < 34 then
      (325:ZMod 1009)
    else
      (281:ZMod 1009))
    else
      (if i.val < 36 then
      (139:ZMod 1009)
    else
      (787:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (311:ZMod 1009)
    else
      (260:ZMod 1009))
    else
      (if i.val < 40 then
      (609:ZMod 1009)
    else
      (178:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (if i.val < 42 then
      (743:ZMod 1009)
    else
      (329:ZMod 1009))
    else
      (if i.val < 44 then
      (666:ZMod 1009)
    else
      (253:ZMod 1009)))
    else
      (if i.val < 47 then
      (if i.val < 46 then
      (653:ZMod 1009)
    else
      (337:ZMod 1009))
    else
      (if i.val < 48 then
      (128:ZMod 1009)
    else
      (667:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 53 then
      (if i.val < 51 then
      (if i.val < 50 then
      (901:ZMod 1009)
    else
      (259:ZMod 1009))
    else
      (if i.val < 52 then
      (251:ZMod 1009)
    else
      (852:ZMod 1009)))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (18:ZMod 1009)
    else
      (26:ZMod 1009))
    else
      (if i.val < 56 then
      (379:ZMod 1009)
    else
      (305:ZMod 1009))))
    else
      (if i.val < 61 then
      (if i.val < 59 then
      (if i.val < 58 then
      (472:ZMod 1009)
    else
      (413:ZMod 1009))
    else
      (if i.val < 60 then
      (557:ZMod 1009)
    else
      (785:ZMod 1009)))
    else
      (if i.val < 63 then
      (if i.val < 62 then
      (646:ZMod 1009)
    else
      (631:ZMod 1009))
    else
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (if i.val < 65 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals2 : List ℕ := [730,764,725,349,819,732,248,836,642,978,300,415,308,360,94,905,737,554,655,69,535,712,238,203,693,355,518,66,417,901,302,294,937,325,281,139,787,311,260,609,178,743,329,666,253,653,337,128,667,901,259,251,852,18,26,379,305,472,413,557,785,646,631,0,0,1]
theorem kerVals2_eq : List.ofFn (fun k : Fin 66 => (kernel2 k).val) = kerVals2 := by decide +kernel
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
theorem k2row60 : dotZ (uRowsMod.getD 60 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row61 : dotZ (uRowsMod.getD 61 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row62 : dotZ (uRowsMod.getD 62 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 63) (colsLen := 66) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 63) (N := 66) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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
  · exact k2row60
  · exact k2row61
  · exact k2row62
end
end Conjectures.Erdos.P931.IntegerK14L3D6
