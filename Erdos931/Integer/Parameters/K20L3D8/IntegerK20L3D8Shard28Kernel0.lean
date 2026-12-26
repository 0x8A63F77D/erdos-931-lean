module
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8Shard27ModAssembly

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK20L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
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
end
end Conjectures.Erdos.P931.IntegerK20L3D8
