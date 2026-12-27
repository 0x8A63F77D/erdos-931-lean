module
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8Shard27ModAssembly

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK20L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 96→ZMod 1009 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (959:ZMod 1009)
    else
      (if i.val < 2 then
      (216:ZMod 1009)
    else
      (315:ZMod 1009)))
    else
      (if i.val < 4 then
      (999:ZMod 1009)
    else
      (if i.val < 5 then
      (945:ZMod 1009)
    else
      (975:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (874:ZMod 1009)
    else
      (if i.val < 8 then
      (880:ZMod 1009)
    else
      (210:ZMod 1009)))
    else
      (if i.val < 10 then
      (970:ZMod 1009)
    else
      (if i.val < 11 then
      (552:ZMod 1009)
    else
      (821:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (605:ZMod 1009)
    else
      (if i.val < 14 then
      (871:ZMod 1009)
    else
      (221:ZMod 1009)))
    else
      (if i.val < 16 then
      (449:ZMod 1009)
    else
      (if i.val < 17 then
      (972:ZMod 1009)
    else
      (234:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (721:ZMod 1009)
    else
      (if i.val < 20 then
      (17:ZMod 1009)
    else
      (428:ZMod 1009)))
    else
      (if i.val < 22 then
      (786:ZMod 1009)
    else
      (if i.val < 23 then
      (501:ZMod 1009)
    else
      (644:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (950:ZMod 1009)
    else
      (if i.val < 26 then
      (985:ZMod 1009)
    else
      (116:ZMod 1009)))
    else
      (if i.val < 28 then
      (966:ZMod 1009)
    else
      (if i.val < 29 then
      (802:ZMod 1009)
    else
      (200:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (499:ZMod 1009)
    else
      (if i.val < 32 then
      (216:ZMod 1009)
    else
      (3:ZMod 1009)))
    else
      (if i.val < 34 then
      (687:ZMod 1009)
    else
      (if i.val < 35 then
      (663:ZMod 1009)
    else
      (331:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (925:ZMod 1009)
    else
      (if i.val < 38 then
      (365:ZMod 1009)
    else
      (303:ZMod 1009)))
    else
      (if i.val < 40 then
      (970:ZMod 1009)
    else
      (if i.val < 41 then
      (157:ZMod 1009)
    else
      (274:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (50:ZMod 1009)
    else
      (if i.val < 44 then
      (859:ZMod 1009)
    else
      (373:ZMod 1009)))
    else
      (if i.val < 46 then
      (413:ZMod 1009)
    else
      (if i.val < 47 then
      (562:ZMod 1009)
    else
      (860:ZMod 1009)))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      (276:ZMod 1009)
    else
      (if i.val < 50 then
      (638:ZMod 1009)
    else
      (251:ZMod 1009)))
    else
      (if i.val < 52 then
      (229:ZMod 1009)
    else
      (if i.val < 53 then
      (473:ZMod 1009)
    else
      (721:ZMod 1009))))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      (368:ZMod 1009)
    else
      (if i.val < 56 then
      (49:ZMod 1009)
    else
      (565:ZMod 1009)))
    else
      (if i.val < 58 then
      (909:ZMod 1009)
    else
      (if i.val < 59 then
      (824:ZMod 1009)
    else
      (194:ZMod 1009)))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      (773:ZMod 1009)
    else
      (if i.val < 62 then
      (320:ZMod 1009)
    else
      (576:ZMod 1009)))
    else
      (if i.val < 64 then
      (115:ZMod 1009)
    else
      (if i.val < 65 then
      (899:ZMod 1009)
    else
      (455:ZMod 1009))))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      (147:ZMod 1009)
    else
      (if i.val < 68 then
      (323:ZMod 1009)
    else
      (907:ZMod 1009)))
    else
      (if i.val < 70 then
      (840:ZMod 1009)
    else
      (if i.val < 71 then
      (122:ZMod 1009)
    else
      (831:ZMod 1009))))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      (526:ZMod 1009)
    else
      (if i.val < 74 then
      (38:ZMod 1009)
    else
      (182:ZMod 1009)))
    else
      (if i.val < 76 then
      (275:ZMod 1009)
    else
      (if i.val < 77 then
      (949:ZMod 1009)
    else
      (847:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (980:ZMod 1009)
    else
      (if i.val < 80 then
      (128:ZMod 1009)
    else
      (913:ZMod 1009)))
    else
      (if i.val < 82 then
      (548:ZMod 1009)
    else
      (if i.val < 83 then
      (975:ZMod 1009)
    else
      (596:ZMod 1009)))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      (897:ZMod 1009)
    else
      (if i.val < 86 then
      (917:ZMod 1009)
    else
      (845:ZMod 1009)))
    else
      (if i.val < 88 then
      (139:ZMod 1009)
    else
      (if i.val < 89 then
      (357:ZMod 1009)
    else
      (816:ZMod 1009))))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      (1:ZMod 1009)
    else
      (if i.val < 92 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (if i.val < 95 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals0 : List ℕ := [959,216,315,999,945,975,874,880,210,970,552,821,605,871,221,449,972,234,721,17,428,786,501,644,950,985,116,966,802,200,499,216,3,687,663,331,925,365,303,970,157,274,50,859,373,413,562,860,276,638,251,229,473,721,368,49,565,909,824,194,773,320,576,115,899,455,147,323,907,840,122,831,526,38,182,275,949,847,980,128,913,548,975,596,897,917,845,139,357,816,1,0,0,0,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 96 => (kernel0 k).val) = kerVals0 := by decide +kernel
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
theorem k0row63 : dotZ (uRowsMod.getD 63 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row64 : dotZ (uRowsMod.getD 64 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row65 : dotZ (uRowsMod.getD 65 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row66 : dotZ (uRowsMod.getD 66 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row67 : dotZ (uRowsMod.getD 67 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row68 : dotZ (uRowsMod.getD 68 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row69 : dotZ (uRowsMod.getD 69 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row70 : dotZ (uRowsMod.getD 70 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row71 : dotZ (uRowsMod.getD 71 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row72 : dotZ (uRowsMod.getD 72 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row73 : dotZ (uRowsMod.getD 73 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row74 : dotZ (uRowsMod.getD 74 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row75 : dotZ (uRowsMod.getD 75 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row76 : dotZ (uRowsMod.getD 76 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row77 : dotZ (uRowsMod.getD 77 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row78 : dotZ (uRowsMod.getD 78 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row79 : dotZ (uRowsMod.getD 79 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row80 : dotZ (uRowsMod.getD 80 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row81 : dotZ (uRowsMod.getD 81 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row82 : dotZ (uRowsMod.getD 82 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row83 : dotZ (uRowsMod.getD 83 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row84 : dotZ (uRowsMod.getD 84 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row85 : dotZ (uRowsMod.getD 85 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row86 : dotZ (uRowsMod.getD 86 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row87 : dotZ (uRowsMod.getD 87 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row88 : dotZ (uRowsMod.getD 88 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row89 : dotZ (uRowsMod.getD 89 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 90) (colsLen := 96) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 90) (N := 96) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
  · exact k0row63
  · exact k0row64
  · exact k0row65
  · exact k0row66
  · exact k0row67
  · exact k0row68
  · exact k0row69
  · exact k0row70
  · exact k0row71
  · exact k0row72
  · exact k0row73
  · exact k0row74
  · exact k0row75
  · exact k0row76
  · exact k0row77
  · exact k0row78
  · exact k0row79
  · exact k0row80
  · exact k0row81
  · exact k0row82
  · exact k0row83
  · exact k0row84
  · exact k0row85
  · exact k0row86
  · exact k0row87
  · exact k0row88
  · exact k0row89

def kernel1 : Fin 96→ZMod 1009 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (802:ZMod 1009)
    else
      (if i.val < 2 then
      (67:ZMod 1009)
    else
      (405:ZMod 1009)))
    else
      (if i.val < 4 then
      (255:ZMod 1009)
    else
      (if i.val < 5 then
      (338:ZMod 1009)
    else
      (551:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (598:ZMod 1009)
    else
      (if i.val < 8 then
      (781:ZMod 1009)
    else
      (126:ZMod 1009)))
    else
      (if i.val < 10 then
      (612:ZMod 1009)
    else
      (if i.val < 11 then
      (772:ZMod 1009)
    else
      (383:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (410:ZMod 1009)
    else
      (if i.val < 14 then
      (419:ZMod 1009)
    else
      (56:ZMod 1009)))
    else
      (if i.val < 16 then
      (870:ZMod 1009)
    else
      (if i.val < 17 then
      (631:ZMod 1009)
    else
      (457:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (808:ZMod 1009)
    else
      (if i.val < 20 then
      (903:ZMod 1009)
    else
      (114:ZMod 1009)))
    else
      (if i.val < 22 then
      (324:ZMod 1009)
    else
      (if i.val < 23 then
      (250:ZMod 1009)
    else
      (291:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (30:ZMod 1009)
    else
      (if i.val < 26 then
      (856:ZMod 1009)
    else
      (1002:ZMod 1009)))
    else
      (if i.val < 28 then
      (262:ZMod 1009)
    else
      (if i.val < 29 then
      (188:ZMod 1009)
    else
      (100:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (935:ZMod 1009)
    else
      (if i.val < 32 then
      (153:ZMod 1009)
    else
      (385:ZMod 1009)))
    else
      (if i.val < 34 then
      (209:ZMod 1009)
    else
      (if i.val < 35 then
      (443:ZMod 1009)
    else
      (746:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (206:ZMod 1009)
    else
      (if i.val < 38 then
      (777:ZMod 1009)
    else
      (416:ZMod 1009)))
    else
      (if i.val < 40 then
      (52:ZMod 1009)
    else
      (if i.val < 41 then
      (36:ZMod 1009)
    else
      (813:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (406:ZMod 1009)
    else
      (if i.val < 44 then
      (197:ZMod 1009)
    else
      (227:ZMod 1009)))
    else
      (if i.val < 46 then
      (853:ZMod 1009)
    else
      (if i.val < 47 then
      (444:ZMod 1009)
    else
      (297:ZMod 1009)))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      (69:ZMod 1009)
    else
      (if i.val < 50 then
      (221:ZMod 1009)
    else
      (2:ZMod 1009)))
    else
      (if i.val < 52 then
      (487:ZMod 1009)
    else
      (if i.val < 53 then
      (502:ZMod 1009)
    else
      (216:ZMod 1009))))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      (557:ZMod 1009)
    else
      (if i.val < 56 then
      (482:ZMod 1009)
    else
      (548:ZMod 1009)))
    else
      (if i.val < 58 then
      (943:ZMod 1009)
    else
      (if i.val < 59 then
      (453:ZMod 1009)
    else
      (138:ZMod 1009)))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      (630:ZMod 1009)
    else
      (if i.val < 62 then
      (134:ZMod 1009)
    else
      (148:ZMod 1009)))
    else
      (if i.val < 64 then
      (862:ZMod 1009)
    else
      (if i.val < 65 then
      (986:ZMod 1009)
    else
      (28:ZMod 1009))))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      (201:ZMod 1009)
    else
      (if i.val < 68 then
      (624:ZMod 1009)
    else
      (767:ZMod 1009)))
    else
      (if i.val < 70 then
      (285:ZMod 1009)
    else
      (if i.val < 71 then
      (163:ZMod 1009)
    else
      (424:ZMod 1009))))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      (254:ZMod 1009)
    else
      (if i.val < 74 then
      (453:ZMod 1009)
    else
      (185:ZMod 1009)))
    else
      (if i.val < 76 then
      (584:ZMod 1009)
    else
      (if i.val < 77 then
      (232:ZMod 1009)
    else
      (625:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (874:ZMod 1009)
    else
      (if i.val < 80 then
      (840:ZMod 1009)
    else
      (293:ZMod 1009)))
    else
      (if i.val < 82 then
      (53:ZMod 1009)
    else
      (if i.val < 83 then
      (671:ZMod 1009)
    else
      (380:ZMod 1009)))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      (788:ZMod 1009)
    else
      (if i.val < 86 then
      (395:ZMod 1009)
    else
      (154:ZMod 1009)))
    else
      (if i.val < 88 then
      (49:ZMod 1009)
    else
      (if i.val < 89 then
      (160:ZMod 1009)
    else
      (815:ZMod 1009))))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (if i.val < 92 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (if i.val < 95 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals1 : List ℕ := [802,67,405,255,338,551,598,781,126,612,772,383,410,419,56,870,631,457,808,903,114,324,250,291,30,856,1002,262,188,100,935,153,385,209,443,746,206,777,416,52,36,813,406,197,227,853,444,297,69,221,2,487,502,216,557,482,548,943,453,138,630,134,148,862,986,28,201,624,767,285,163,424,254,453,185,584,232,625,874,840,293,53,671,380,788,395,154,49,160,815,0,1,0,0,0,0]
theorem kerVals1_eq : List.ofFn (fun k : Fin 96 => (kernel1 k).val) = kerVals1 := by decide +kernel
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
theorem k1row63 : dotZ (uRowsMod.getD 63 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row64 : dotZ (uRowsMod.getD 64 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row65 : dotZ (uRowsMod.getD 65 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row66 : dotZ (uRowsMod.getD 66 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row67 : dotZ (uRowsMod.getD 67 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row68 : dotZ (uRowsMod.getD 68 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row69 : dotZ (uRowsMod.getD 69 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row70 : dotZ (uRowsMod.getD 70 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row71 : dotZ (uRowsMod.getD 71 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row72 : dotZ (uRowsMod.getD 72 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row73 : dotZ (uRowsMod.getD 73 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row74 : dotZ (uRowsMod.getD 74 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row75 : dotZ (uRowsMod.getD 75 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row76 : dotZ (uRowsMod.getD 76 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row77 : dotZ (uRowsMod.getD 77 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row78 : dotZ (uRowsMod.getD 78 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row79 : dotZ (uRowsMod.getD 79 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row80 : dotZ (uRowsMod.getD 80 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row81 : dotZ (uRowsMod.getD 81 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row82 : dotZ (uRowsMod.getD 82 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row83 : dotZ (uRowsMod.getD 83 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row84 : dotZ (uRowsMod.getD 84 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row85 : dotZ (uRowsMod.getD 85 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row86 : dotZ (uRowsMod.getD 86 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row87 : dotZ (uRowsMod.getD 87 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row88 : dotZ (uRowsMod.getD 88 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row89 : dotZ (uRowsMod.getD 89 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 90) (colsLen := 96) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 90) (N := 96) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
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
  · exact k1row63
  · exact k1row64
  · exact k1row65
  · exact k1row66
  · exact k1row67
  · exact k1row68
  · exact k1row69
  · exact k1row70
  · exact k1row71
  · exact k1row72
  · exact k1row73
  · exact k1row74
  · exact k1row75
  · exact k1row76
  · exact k1row77
  · exact k1row78
  · exact k1row79
  · exact k1row80
  · exact k1row81
  · exact k1row82
  · exact k1row83
  · exact k1row84
  · exact k1row85
  · exact k1row86
  · exact k1row87
  · exact k1row88
  · exact k1row89

def kernel2 : Fin 96→ZMod 1009 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (410:ZMod 1009)
    else
      (if i.val < 2 then
      (234:ZMod 1009)
    else
      (768:ZMod 1009)))
    else
      (if i.val < 4 then
      (267:ZMod 1009)
    else
      (if i.val < 5 then
      (656:ZMod 1009)
    else
      (789:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (363:ZMod 1009)
    else
      (if i.val < 8 then
      (970:ZMod 1009)
    else
      (593:ZMod 1009)))
    else
      (if i.val < 10 then
      (602:ZMod 1009)
    else
      (if i.val < 11 then
      (688:ZMod 1009)
    else
      (410:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (299:ZMod 1009)
    else
      (if i.val < 14 then
      (972:ZMod 1009)
    else
      (562:ZMod 1009)))
    else
      (if i.val < 16 then
      (185:ZMod 1009)
    else
      (if i.val < 17 then
      (937:ZMod 1009)
    else
      (128:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (720:ZMod 1009)
    else
      (if i.val < 20 then
      (379:ZMod 1009)
    else
      (18:ZMod 1009)))
    else
      (if i.val < 22 then
      (351:ZMod 1009)
    else
      (if i.val < 23 then
      (142:ZMod 1009)
    else
      (136:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (559:ZMod 1009)
    else
      (if i.val < 26 then
      (217:ZMod 1009)
    else
      (330:ZMod 1009)))
    else
      (if i.val < 28 then
      (806:ZMod 1009)
    else
      (if i.val < 29 then
      (30:ZMod 1009)
    else
      (688:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (315:ZMod 1009)
    else
      (if i.val < 32 then
      (852:ZMod 1009)
    else
      (665:ZMod 1009)))
    else
      (if i.val < 34 then
      (939:ZMod 1009)
    else
      (if i.val < 35 then
      (629:ZMod 1009)
    else
      (803:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (418:ZMod 1009)
    else
      (if i.val < 38 then
      (875:ZMod 1009)
    else
      (47:ZMod 1009)))
    else
      (if i.val < 40 then
      (668:ZMod 1009)
    else
      (if i.val < 41 then
      (910:ZMod 1009)
    else
      (584:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (59:ZMod 1009)
    else
      (if i.val < 44 then
      (673:ZMod 1009)
    else
      (661:ZMod 1009)))
    else
      (if i.val < 46 then
      (975:ZMod 1009)
    else
      (if i.val < 47 then
      (1007:ZMod 1009)
    else
      (166:ZMod 1009)))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      (696:ZMod 1009)
    else
      (if i.val < 50 then
      (553:ZMod 1009)
    else
      (410:ZMod 1009)))
    else
      (if i.val < 52 then
      (588:ZMod 1009)
    else
      (if i.val < 53 then
      (382:ZMod 1009)
    else
      (957:ZMod 1009))))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      (387:ZMod 1009)
    else
      (if i.val < 56 then
      (490:ZMod 1009)
    else
      (932:ZMod 1009)))
    else
      (if i.val < 58 then
      (999:ZMod 1009)
    else
      (if i.val < 59 then
      (861:ZMod 1009)
    else
      (174:ZMod 1009)))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      (255:ZMod 1009)
    else
      (if i.val < 62 then
      (852:ZMod 1009)
    else
      (633:ZMod 1009)))
    else
      (if i.val < 64 then
      (13:ZMod 1009)
    else
      (if i.val < 65 then
      (550:ZMod 1009)
    else
      (389:ZMod 1009))))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      (981:ZMod 1009)
    else
      (if i.val < 68 then
      (573:ZMod 1009)
    else
      (812:ZMod 1009)))
    else
      (if i.val < 70 then
      (665:ZMod 1009)
    else
      (if i.val < 71 then
      (830:ZMod 1009)
    else
      (217:ZMod 1009))))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      (514:ZMod 1009)
    else
      (if i.val < 74 then
      (14:ZMod 1009)
    else
      (465:ZMod 1009)))
    else
      (if i.val < 76 then
      (408:ZMod 1009)
    else
      (if i.val < 77 then
      (837:ZMod 1009)
    else
      (294:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (470:ZMod 1009)
    else
      (if i.val < 80 then
      (456:ZMod 1009)
    else
      (983:ZMod 1009)))
    else
      (if i.val < 82 then
      (425:ZMod 1009)
    else
      (if i.val < 83 then
      (852:ZMod 1009)
    else
      (227:ZMod 1009)))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      (900:ZMod 1009)
    else
      (if i.val < 86 then
      (79:ZMod 1009)
    else
      (613:ZMod 1009)))
    else
      (if i.val < 88 then
      (134:ZMod 1009)
    else
      (if i.val < 89 then
      (513:ZMod 1009)
    else
      (856:ZMod 1009))))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (if i.val < 92 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (if i.val < 95 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals2 : List ℕ := [410,234,768,267,656,789,363,970,593,602,688,410,299,972,562,185,937,128,720,379,18,351,142,136,559,217,330,806,30,688,315,852,665,939,629,803,418,875,47,668,910,584,59,673,661,975,1007,166,696,553,410,588,382,957,387,490,932,999,861,174,255,852,633,13,550,389,981,573,812,665,830,217,514,14,465,408,837,294,470,456,983,425,852,227,900,79,613,134,513,856,0,0,1,0,0,0]
theorem kerVals2_eq : List.ofFn (fun k : Fin 96 => (kernel2 k).val) = kerVals2 := by decide +kernel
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
theorem k2row63 : dotZ (uRowsMod.getD 63 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row64 : dotZ (uRowsMod.getD 64 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row65 : dotZ (uRowsMod.getD 65 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row66 : dotZ (uRowsMod.getD 66 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row67 : dotZ (uRowsMod.getD 67 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row68 : dotZ (uRowsMod.getD 68 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row69 : dotZ (uRowsMod.getD 69 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row70 : dotZ (uRowsMod.getD 70 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row71 : dotZ (uRowsMod.getD 71 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row72 : dotZ (uRowsMod.getD 72 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row73 : dotZ (uRowsMod.getD 73 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row74 : dotZ (uRowsMod.getD 74 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row75 : dotZ (uRowsMod.getD 75 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row76 : dotZ (uRowsMod.getD 76 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row77 : dotZ (uRowsMod.getD 77 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row78 : dotZ (uRowsMod.getD 78 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row79 : dotZ (uRowsMod.getD 79 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row80 : dotZ (uRowsMod.getD 80 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row81 : dotZ (uRowsMod.getD 81 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row82 : dotZ (uRowsMod.getD 82 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row83 : dotZ (uRowsMod.getD 83 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row84 : dotZ (uRowsMod.getD 84 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row85 : dotZ (uRowsMod.getD 85 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row86 : dotZ (uRowsMod.getD 86 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row87 : dotZ (uRowsMod.getD 87 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row88 : dotZ (uRowsMod.getD 88 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row89 : dotZ (uRowsMod.getD 89 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 90) (colsLen := 96) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 90) (N := 96) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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
  · exact k2row63
  · exact k2row64
  · exact k2row65
  · exact k2row66
  · exact k2row67
  · exact k2row68
  · exact k2row69
  · exact k2row70
  · exact k2row71
  · exact k2row72
  · exact k2row73
  · exact k2row74
  · exact k2row75
  · exact k2row76
  · exact k2row77
  · exact k2row78
  · exact k2row79
  · exact k2row80
  · exact k2row81
  · exact k2row82
  · exact k2row83
  · exact k2row84
  · exact k2row85
  · exact k2row86
  · exact k2row87
  · exact k2row88
  · exact k2row89

def kernel3 : Fin 96→ZMod 1009 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (292:ZMod 1009)
    else
      (if i.val < 2 then
      (890:ZMod 1009)
    else
      (138:ZMod 1009)))
    else
      (if i.val < 4 then
      (309:ZMod 1009)
    else
      (if i.val < 5 then
      (202:ZMod 1009)
    else
      (504:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (552:ZMod 1009)
    else
      (if i.val < 8 then
      (542:ZMod 1009)
    else
      (596:ZMod 1009)))
    else
      (if i.val < 10 then
      (350:ZMod 1009)
    else
      (if i.val < 11 then
      (865:ZMod 1009)
    else
      (482:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (37:ZMod 1009)
    else
      (if i.val < 14 then
      (799:ZMod 1009)
    else
      (40:ZMod 1009)))
    else
      (if i.val < 16 then
      (643:ZMod 1009)
    else
      (if i.val < 17 then
      (468:ZMod 1009)
    else
      (185:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (813:ZMod 1009)
    else
      (if i.val < 20 then
      (621:ZMod 1009)
    else
      (814:ZMod 1009)))
    else
      (if i.val < 22 then
      (241:ZMod 1009)
    else
      (if i.val < 23 then
      (530:ZMod 1009)
    else
      (671:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (144:ZMod 1009)
    else
      (if i.val < 26 then
      (924:ZMod 1009)
    else
      (806:ZMod 1009)))
    else
      (if i.val < 28 then
      (848:ZMod 1009)
    else
      (if i.val < 29 then
      (473:ZMod 1009)
    else
      (523:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (191:ZMod 1009)
    else
      (if i.val < 32 then
      (747:ZMod 1009)
    else
      (284:ZMod 1009)))
    else
      (if i.val < 34 then
      (683:ZMod 1009)
    else
      (if i.val < 35 then
      (619:ZMod 1009)
    else
      (541:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (754:ZMod 1009)
    else
      (if i.val < 38 then
      (862:ZMod 1009)
    else
      (51:ZMod 1009)))
    else
      (if i.val < 40 then
      (947:ZMod 1009)
    else
      (if i.val < 41 then
      (864:ZMod 1009)
    else
      (362:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (117:ZMod 1009)
    else
      (if i.val < 44 then
      (158:ZMod 1009)
    else
      (433:ZMod 1009)))
    else
      (if i.val < 46 then
      (931:ZMod 1009)
    else
      (if i.val < 47 then
      (226:ZMod 1009)
    else
      (507:ZMod 1009)))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      (783:ZMod 1009)
    else
      (if i.val < 50 then
      (608:ZMod 1009)
    else
      (965:ZMod 1009)))
    else
      (if i.val < 52 then
      (726:ZMod 1009)
    else
      (if i.val < 53 then
      (459:ZMod 1009)
    else
      (473:ZMod 1009))))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      (864:ZMod 1009)
    else
      (if i.val < 56 then
      (50:ZMod 1009)
    else
      (756:ZMod 1009)))
    else
      (if i.val < 58 then
      (954:ZMod 1009)
    else
      (if i.val < 59 then
      (492:ZMod 1009)
    else
      (618:ZMod 1009)))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      (984:ZMod 1009)
    else
      (if i.val < 62 then
      (920:ZMod 1009)
    else
      (924:ZMod 1009)))
    else
      (if i.val < 64 then
      (737:ZMod 1009)
    else
      (if i.val < 65 then
      (987:ZMod 1009)
    else
      (23:ZMod 1009))))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      (720:ZMod 1009)
    else
      (if i.val < 68 then
      (459:ZMod 1009)
    else
      (796:ZMod 1009)))
    else
      (if i.val < 70 then
      (370:ZMod 1009)
    else
      (if i.val < 71 then
      (783:ZMod 1009)
    else
      (459:ZMod 1009))))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      (673:ZMod 1009)
    else
      (if i.val < 74 then
      (972:ZMod 1009)
    else
      (848:ZMod 1009)))
    else
      (if i.val < 76 then
      (85:ZMod 1009)
    else
      (if i.val < 77 then
      (8:ZMod 1009)
    else
      (338:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (438:ZMod 1009)
    else
      (if i.val < 80 then
      (142:ZMod 1009)
    else
      (996:ZMod 1009)))
    else
      (if i.val < 82 then
      (231:ZMod 1009)
    else
      (if i.val < 83 then
      (364:ZMod 1009)
    else
      (203:ZMod 1009)))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      (872:ZMod 1009)
    else
      (if i.val < 86 then
      (748:ZMod 1009)
    else
      (728:ZMod 1009)))
    else
      (if i.val < 88 then
      (292:ZMod 1009)
    else
      (if i.val < 89 then
      (255:ZMod 1009)
    else
      (760:ZMod 1009))))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (if i.val < 92 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 94 then
      (1:ZMod 1009)
    else
      (if i.val < 95 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals3 : List ℕ := [292,890,138,309,202,504,552,542,596,350,865,482,37,799,40,643,468,185,813,621,814,241,530,671,144,924,806,848,473,523,191,747,284,683,619,541,754,862,51,947,864,362,117,158,433,931,226,507,783,608,965,726,459,473,864,50,756,954,492,618,984,920,924,737,987,23,720,459,796,370,783,459,673,972,848,85,8,338,438,142,996,231,364,203,872,748,728,292,255,760,0,0,0,1,0,0]
theorem kerVals3_eq : List.ofFn (fun k : Fin 96 => (kernel3 k).val) = kerVals3 := by decide +kernel
theorem k3row0 : dotZ (uRowsMod.getD 0 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row1 : dotZ (uRowsMod.getD 1 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row2 : dotZ (uRowsMod.getD 2 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row3 : dotZ (uRowsMod.getD 3 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row4 : dotZ (uRowsMod.getD 4 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row5 : dotZ (uRowsMod.getD 5 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row6 : dotZ (uRowsMod.getD 6 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row7 : dotZ (uRowsMod.getD 7 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row8 : dotZ (uRowsMod.getD 8 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row9 : dotZ (uRowsMod.getD 9 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row10 : dotZ (uRowsMod.getD 10 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row11 : dotZ (uRowsMod.getD 11 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row12 : dotZ (uRowsMod.getD 12 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row13 : dotZ (uRowsMod.getD 13 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row14 : dotZ (uRowsMod.getD 14 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row15 : dotZ (uRowsMod.getD 15 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row16 : dotZ (uRowsMod.getD 16 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row17 : dotZ (uRowsMod.getD 17 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row18 : dotZ (uRowsMod.getD 18 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row19 : dotZ (uRowsMod.getD 19 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row20 : dotZ (uRowsMod.getD 20 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row21 : dotZ (uRowsMod.getD 21 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row22 : dotZ (uRowsMod.getD 22 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row23 : dotZ (uRowsMod.getD 23 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row24 : dotZ (uRowsMod.getD 24 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row25 : dotZ (uRowsMod.getD 25 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row26 : dotZ (uRowsMod.getD 26 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row27 : dotZ (uRowsMod.getD 27 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row28 : dotZ (uRowsMod.getD 28 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row29 : dotZ (uRowsMod.getD 29 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row30 : dotZ (uRowsMod.getD 30 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row31 : dotZ (uRowsMod.getD 31 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row32 : dotZ (uRowsMod.getD 32 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row33 : dotZ (uRowsMod.getD 33 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row34 : dotZ (uRowsMod.getD 34 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row35 : dotZ (uRowsMod.getD 35 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row36 : dotZ (uRowsMod.getD 36 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row37 : dotZ (uRowsMod.getD 37 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row38 : dotZ (uRowsMod.getD 38 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row39 : dotZ (uRowsMod.getD 39 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row40 : dotZ (uRowsMod.getD 40 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row41 : dotZ (uRowsMod.getD 41 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row42 : dotZ (uRowsMod.getD 42 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row43 : dotZ (uRowsMod.getD 43 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row44 : dotZ (uRowsMod.getD 44 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row45 : dotZ (uRowsMod.getD 45 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row46 : dotZ (uRowsMod.getD 46 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row47 : dotZ (uRowsMod.getD 47 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row48 : dotZ (uRowsMod.getD 48 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row49 : dotZ (uRowsMod.getD 49 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row50 : dotZ (uRowsMod.getD 50 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row51 : dotZ (uRowsMod.getD 51 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row52 : dotZ (uRowsMod.getD 52 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row53 : dotZ (uRowsMod.getD 53 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row54 : dotZ (uRowsMod.getD 54 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row55 : dotZ (uRowsMod.getD 55 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row56 : dotZ (uRowsMod.getD 56 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row57 : dotZ (uRowsMod.getD 57 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row58 : dotZ (uRowsMod.getD 58 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row59 : dotZ (uRowsMod.getD 59 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row60 : dotZ (uRowsMod.getD 60 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row61 : dotZ (uRowsMod.getD 61 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row62 : dotZ (uRowsMod.getD 62 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row63 : dotZ (uRowsMod.getD 63 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row64 : dotZ (uRowsMod.getD 64 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row65 : dotZ (uRowsMod.getD 65 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row66 : dotZ (uRowsMod.getD 66 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row67 : dotZ (uRowsMod.getD 67 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row68 : dotZ (uRowsMod.getD 68 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row69 : dotZ (uRowsMod.getD 69 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row70 : dotZ (uRowsMod.getD 70 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row71 : dotZ (uRowsMod.getD 71 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row72 : dotZ (uRowsMod.getD 72 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row73 : dotZ (uRowsMod.getD 73 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row74 : dotZ (uRowsMod.getD 74 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row75 : dotZ (uRowsMod.getD 75 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row76 : dotZ (uRowsMod.getD 76 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row77 : dotZ (uRowsMod.getD 77 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row78 : dotZ (uRowsMod.getD 78 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row79 : dotZ (uRowsMod.getD 79 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row80 : dotZ (uRowsMod.getD 80 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row81 : dotZ (uRowsMod.getD 81 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row82 : dotZ (uRowsMod.getD 82 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row83 : dotZ (uRowsMod.getD 83 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row84 : dotZ (uRowsMod.getD 84 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row85 : dotZ (uRowsMod.getD 85 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row86 : dotZ (uRowsMod.getD 86 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row87 : dotZ (uRowsMod.getD 87 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row88 : dotZ (uRowsMod.getD 88 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row89 : dotZ (uRowsMod.getD 89 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 90) (colsLen := 96) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 90) (N := 96) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
  intro i
  fin_cases i
  · exact k3row0
  · exact k3row1
  · exact k3row2
  · exact k3row3
  · exact k3row4
  · exact k3row5
  · exact k3row6
  · exact k3row7
  · exact k3row8
  · exact k3row9
  · exact k3row10
  · exact k3row11
  · exact k3row12
  · exact k3row13
  · exact k3row14
  · exact k3row15
  · exact k3row16
  · exact k3row17
  · exact k3row18
  · exact k3row19
  · exact k3row20
  · exact k3row21
  · exact k3row22
  · exact k3row23
  · exact k3row24
  · exact k3row25
  · exact k3row26
  · exact k3row27
  · exact k3row28
  · exact k3row29
  · exact k3row30
  · exact k3row31
  · exact k3row32
  · exact k3row33
  · exact k3row34
  · exact k3row35
  · exact k3row36
  · exact k3row37
  · exact k3row38
  · exact k3row39
  · exact k3row40
  · exact k3row41
  · exact k3row42
  · exact k3row43
  · exact k3row44
  · exact k3row45
  · exact k3row46
  · exact k3row47
  · exact k3row48
  · exact k3row49
  · exact k3row50
  · exact k3row51
  · exact k3row52
  · exact k3row53
  · exact k3row54
  · exact k3row55
  · exact k3row56
  · exact k3row57
  · exact k3row58
  · exact k3row59
  · exact k3row60
  · exact k3row61
  · exact k3row62
  · exact k3row63
  · exact k3row64
  · exact k3row65
  · exact k3row66
  · exact k3row67
  · exact k3row68
  · exact k3row69
  · exact k3row70
  · exact k3row71
  · exact k3row72
  · exact k3row73
  · exact k3row74
  · exact k3row75
  · exact k3row76
  · exact k3row77
  · exact k3row78
  · exact k3row79
  · exact k3row80
  · exact k3row81
  · exact k3row82
  · exact k3row83
  · exact k3row84
  · exact k3row85
  · exact k3row86
  · exact k3row87
  · exact k3row88
  · exact k3row89
end
end Conjectures.Erdos.P931.IntegerK20L3D8
