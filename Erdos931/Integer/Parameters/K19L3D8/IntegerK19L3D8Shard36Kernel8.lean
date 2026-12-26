module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard35Kernel7

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel8 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (999:ZMod 1009)
    else
      (if i.val < 2 then
      (422:ZMod 1009)
    else
      (107:ZMod 1009)))
    else
      (if i.val < 4 then
      (930:ZMod 1009)
    else
      (if i.val < 5 then
      (473:ZMod 1009)
    else
      (791:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (353:ZMod 1009)
    else
      (if i.val < 8 then
      (43:ZMod 1009)
    else
      (389:ZMod 1009)))
    else
      (if i.val < 10 then
      (282:ZMod 1009)
    else
      (if i.val < 11 then
      (662:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (832:ZMod 1009)
    else
      (if i.val < 14 then
      (246:ZMod 1009)
    else
      (979:ZMod 1009)))
    else
      (if i.val < 16 then
      (70:ZMod 1009)
    else
      (if i.val < 17 then
      (159:ZMod 1009)
    else
      (965:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (190:ZMod 1009)
    else
      (if i.val < 20 then
      (276:ZMod 1009)
    else
      (413:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (989:ZMod 1009)
    else
      (201:ZMod 1009))
    else
      (if i.val < 24 then
      (140:ZMod 1009)
    else
      (114:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (445:ZMod 1009)
    else
      (if i.val < 27 then
      (59:ZMod 1009)
    else
      (821:ZMod 1009)))
    else
      (if i.val < 29 then
      (945:ZMod 1009)
    else
      (if i.val < 30 then
      (987:ZMod 1009)
    else
      (88:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (813:ZMod 1009)
    else
      (if i.val < 33 then
      (551:ZMod 1009)
    else
      (599:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (231:ZMod 1009)
    else
      (331:ZMod 1009))
    else
      (if i.val < 37 then
      (664:ZMod 1009)
    else
      (86:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (1006:ZMod 1009)
    else
      (if i.val < 40 then
      (269:ZMod 1009)
    else
      (477:ZMod 1009)))
    else
      (if i.val < 42 then
      (275:ZMod 1009)
    else
      (if i.val < 43 then
      (251:ZMod 1009)
    else
      (590:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (376:ZMod 1009)
    else
      (if i.val < 46 then
      (1007:ZMod 1009)
    else
      (525:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (428:ZMod 1009)
    else
      (353:ZMod 1009))
    else
      (if i.val < 50 then
      (141:ZMod 1009)
    else
      (869:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (837:ZMod 1009)
    else
      (if i.val < 53 then
      (310:ZMod 1009)
    else
      (891:ZMod 1009)))
    else
      (if i.val < 55 then
      (126:ZMod 1009)
    else
      (if i.val < 56 then
      (965:ZMod 1009)
    else
      (998:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (404:ZMod 1009)
    else
      (if i.val < 59 then
      (363:ZMod 1009)
    else
      (30:ZMod 1009)))
    else
      (if i.val < 61 then
      (437:ZMod 1009)
    else
      (if i.val < 62 then
      (308:ZMod 1009)
    else
      (28:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (553:ZMod 1009)
    else
      (if i.val < 65 then
      (369:ZMod 1009)
    else
      (311:ZMod 1009)))
    else
      (if i.val < 67 then
      (783:ZMod 1009)
    else
      (if i.val < 68 then
      (1005:ZMod 1009)
    else
      (820:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (511:ZMod 1009)
    else
      (if i.val < 71 then
      (466:ZMod 1009)
    else
      (934:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (780:ZMod 1009)
    else
      (490:ZMod 1009))
    else
      (if i.val < 75 then
      (994:ZMod 1009)
    else
      (227:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (487:ZMod 1009)
    else
      (if i.val < 78 then
      (251:ZMod 1009)
    else
      (59:ZMod 1009)))
    else
      (if i.val < 80 then
      (334:ZMod 1009)
    else
      (if i.val < 81 then
      (240:ZMod 1009)
    else
      (475:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (600:ZMod 1009)
    else
      (if i.val < 84 then
      (548:ZMod 1009)
    else
      (567:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (821:ZMod 1009)
    else
      (550:ZMod 1009))
    else
      (if i.val < 88 then
      (3:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (0:ZMod 1009)
    else
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      (0:ZMod 1009)
    else
      (if i.val < 97 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals8 : List ℕ := [999,422,107,930,473,791,353,43,389,282,662,0,832,246,979,70,159,965,190,276,413,989,201,140,114,445,59,821,945,987,88,813,551,599,231,331,664,86,1006,269,477,275,251,590,376,1007,525,428,353,141,869,837,310,891,126,965,998,404,363,30,437,308,28,553,369,311,783,1005,820,511,466,934,780,490,994,227,487,251,59,334,240,475,600,548,567,821,550,3,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
theorem kerVals8_eq : List.ofFn (fun k : Fin 102 => (kernel8 k).val) = kerVals8 := by decide +kernel
theorem k8row0 : dotZ (uRowsMod.getD 0 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row1 : dotZ (uRowsMod.getD 1 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row2 : dotZ (uRowsMod.getD 2 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row3 : dotZ (uRowsMod.getD 3 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row4 : dotZ (uRowsMod.getD 4 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row5 : dotZ (uRowsMod.getD 5 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row6 : dotZ (uRowsMod.getD 6 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row7 : dotZ (uRowsMod.getD 7 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row8 : dotZ (uRowsMod.getD 8 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row9 : dotZ (uRowsMod.getD 9 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row10 : dotZ (uRowsMod.getD 10 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row11 : dotZ (uRowsMod.getD 11 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row12 : dotZ (uRowsMod.getD 12 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row13 : dotZ (uRowsMod.getD 13 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row14 : dotZ (uRowsMod.getD 14 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row15 : dotZ (uRowsMod.getD 15 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row16 : dotZ (uRowsMod.getD 16 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row17 : dotZ (uRowsMod.getD 17 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row18 : dotZ (uRowsMod.getD 18 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row19 : dotZ (uRowsMod.getD 19 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row20 : dotZ (uRowsMod.getD 20 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row21 : dotZ (uRowsMod.getD 21 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row22 : dotZ (uRowsMod.getD 22 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row23 : dotZ (uRowsMod.getD 23 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row24 : dotZ (uRowsMod.getD 24 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row25 : dotZ (uRowsMod.getD 25 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row26 : dotZ (uRowsMod.getD 26 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row27 : dotZ (uRowsMod.getD 27 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row28 : dotZ (uRowsMod.getD 28 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row29 : dotZ (uRowsMod.getD 29 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row30 : dotZ (uRowsMod.getD 30 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row31 : dotZ (uRowsMod.getD 31 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row32 : dotZ (uRowsMod.getD 32 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row33 : dotZ (uRowsMod.getD 33 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row34 : dotZ (uRowsMod.getD 34 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row35 : dotZ (uRowsMod.getD 35 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row36 : dotZ (uRowsMod.getD 36 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row37 : dotZ (uRowsMod.getD 37 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row38 : dotZ (uRowsMod.getD 38 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row39 : dotZ (uRowsMod.getD 39 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row40 : dotZ (uRowsMod.getD 40 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row41 : dotZ (uRowsMod.getD 41 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row42 : dotZ (uRowsMod.getD 42 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row43 : dotZ (uRowsMod.getD 43 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row44 : dotZ (uRowsMod.getD 44 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row45 : dotZ (uRowsMod.getD 45 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row46 : dotZ (uRowsMod.getD 46 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row47 : dotZ (uRowsMod.getD 47 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row48 : dotZ (uRowsMod.getD 48 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row49 : dotZ (uRowsMod.getD 49 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row50 : dotZ (uRowsMod.getD 50 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row51 : dotZ (uRowsMod.getD 51 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row52 : dotZ (uRowsMod.getD 52 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row53 : dotZ (uRowsMod.getD 53 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row54 : dotZ (uRowsMod.getD 54 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row55 : dotZ (uRowsMod.getD 55 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row56 : dotZ (uRowsMod.getD 56 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row57 : dotZ (uRowsMod.getD 57 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row58 : dotZ (uRowsMod.getD 58 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row59 : dotZ (uRowsMod.getD 59 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row60 : dotZ (uRowsMod.getD 60 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row61 : dotZ (uRowsMod.getD 61 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row62 : dotZ (uRowsMod.getD 62 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row63 : dotZ (uRowsMod.getD 63 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row64 : dotZ (uRowsMod.getD 64 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row65 : dotZ (uRowsMod.getD 65 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row66 : dotZ (uRowsMod.getD 66 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row67 : dotZ (uRowsMod.getD 67 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row68 : dotZ (uRowsMod.getD 68 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row69 : dotZ (uRowsMod.getD 69 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row70 : dotZ (uRowsMod.getD 70 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row71 : dotZ (uRowsMod.getD 71 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row72 : dotZ (uRowsMod.getD 72 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row73 : dotZ (uRowsMod.getD 73 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row74 : dotZ (uRowsMod.getD 74 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row75 : dotZ (uRowsMod.getD 75 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row76 : dotZ (uRowsMod.getD 76 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row77 : dotZ (uRowsMod.getD 77 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row78 : dotZ (uRowsMod.getD 78 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row79 : dotZ (uRowsMod.getD 79 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row80 : dotZ (uRowsMod.getD 80 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row81 : dotZ (uRowsMod.getD 81 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row82 : dotZ (uRowsMod.getD 82 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row83 : dotZ (uRowsMod.getD 83 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row84 : dotZ (uRowsMod.getD 84 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row85 : dotZ (uRowsMod.getD 85 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row86 : dotZ (uRowsMod.getD 86 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row87 : dotZ (uRowsMod.getD 87 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel8 uRowsMod kerVals8 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals8_eq
  intro i
  fin_cases i
  · exact k8row0
  · exact k8row1
  · exact k8row2
  · exact k8row3
  · exact k8row4
  · exact k8row5
  · exact k8row6
  · exact k8row7
  · exact k8row8
  · exact k8row9
  · exact k8row10
  · exact k8row11
  · exact k8row12
  · exact k8row13
  · exact k8row14
  · exact k8row15
  · exact k8row16
  · exact k8row17
  · exact k8row18
  · exact k8row19
  · exact k8row20
  · exact k8row21
  · exact k8row22
  · exact k8row23
  · exact k8row24
  · exact k8row25
  · exact k8row26
  · exact k8row27
  · exact k8row28
  · exact k8row29
  · exact k8row30
  · exact k8row31
  · exact k8row32
  · exact k8row33
  · exact k8row34
  · exact k8row35
  · exact k8row36
  · exact k8row37
  · exact k8row38
  · exact k8row39
  · exact k8row40
  · exact k8row41
  · exact k8row42
  · exact k8row43
  · exact k8row44
  · exact k8row45
  · exact k8row46
  · exact k8row47
  · exact k8row48
  · exact k8row49
  · exact k8row50
  · exact k8row51
  · exact k8row52
  · exact k8row53
  · exact k8row54
  · exact k8row55
  · exact k8row56
  · exact k8row57
  · exact k8row58
  · exact k8row59
  · exact k8row60
  · exact k8row61
  · exact k8row62
  · exact k8row63
  · exact k8row64
  · exact k8row65
  · exact k8row66
  · exact k8row67
  · exact k8row68
  · exact k8row69
  · exact k8row70
  · exact k8row71
  · exact k8row72
  · exact k8row73
  · exact k8row74
  · exact k8row75
  · exact k8row76
  · exact k8row77
  · exact k8row78
  · exact k8row79
  · exact k8row80
  · exact k8row81
  · exact k8row82
  · exact k8row83
  · exact k8row84
  · exact k8row85
  · exact k8row86
  · exact k8row87
end
end Conjectures.Erdos.P931.IntegerK19L3D8
