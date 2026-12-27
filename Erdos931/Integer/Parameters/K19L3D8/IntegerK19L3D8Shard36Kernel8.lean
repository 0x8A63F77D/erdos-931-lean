module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard32Kernel4

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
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

def kernel9 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (498:ZMod 1009)
    else
      (if i.val < 2 then
      (353:ZMod 1009)
    else
      (981:ZMod 1009)))
    else
      (if i.val < 4 then
      (886:ZMod 1009)
    else
      (if i.val < 5 then
      (372:ZMod 1009)
    else
      (163:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (273:ZMod 1009)
    else
      (if i.val < 8 then
      (180:ZMod 1009)
    else
      (266:ZMod 1009)))
    else
      (if i.val < 10 then
      (659:ZMod 1009)
    else
      (if i.val < 11 then
      (36:ZMod 1009)
    else
      (393:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (140:ZMod 1009)
    else
      (if i.val < 14 then
      (129:ZMod 1009)
    else
      (963:ZMod 1009)))
    else
      (if i.val < 16 then
      (146:ZMod 1009)
    else
      (if i.val < 17 then
      (930:ZMod 1009)
    else
      (718:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (632:ZMod 1009)
    else
      (if i.val < 20 then
      (100:ZMod 1009)
    else
      (501:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (377:ZMod 1009)
    else
      (282:ZMod 1009))
    else
      (if i.val < 24 then
      (632:ZMod 1009)
    else
      (259:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (469:ZMod 1009)
    else
      (if i.val < 27 then
      (910:ZMod 1009)
    else
      (874:ZMod 1009)))
    else
      (if i.val < 29 then
      (31:ZMod 1009)
    else
      (if i.val < 30 then
      (576:ZMod 1009)
    else
      (962:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (541:ZMod 1009)
    else
      (if i.val < 33 then
      (597:ZMod 1009)
    else
      (559:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (325:ZMod 1009)
    else
      (538:ZMod 1009))
    else
      (if i.val < 37 then
      (822:ZMod 1009)
    else
      (633:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (135:ZMod 1009)
    else
      (if i.val < 40 then
      (374:ZMod 1009)
    else
      (839:ZMod 1009)))
    else
      (if i.val < 42 then
      (829:ZMod 1009)
    else
      (if i.val < 43 then
      (819:ZMod 1009)
    else
      (201:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (706:ZMod 1009)
    else
      (if i.val < 46 then
      (779:ZMod 1009)
    else
      (890:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (18:ZMod 1009)
    else
      (342:ZMod 1009))
    else
      (if i.val < 50 then
      (316:ZMod 1009)
    else
      (170:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (62:ZMod 1009)
    else
      (if i.val < 53 then
      (650:ZMod 1009)
    else
      (305:ZMod 1009)))
    else
      (if i.val < 55 then
      (994:ZMod 1009)
    else
      (if i.val < 56 then
      (429:ZMod 1009)
    else
      (709:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (678:ZMod 1009)
    else
      (if i.val < 59 then
      (53:ZMod 1009)
    else
      (186:ZMod 1009)))
    else
      (if i.val < 61 then
      (839:ZMod 1009)
    else
      (if i.val < 62 then
      (318:ZMod 1009)
    else
      (242:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (763:ZMod 1009)
    else
      (if i.val < 65 then
      (205:ZMod 1009)
    else
      (89:ZMod 1009)))
    else
      (if i.val < 67 then
      (315:ZMod 1009)
    else
      (if i.val < 68 then
      (522:ZMod 1009)
    else
      (998:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (950:ZMod 1009)
    else
      (if i.val < 71 then
      (7:ZMod 1009)
    else
      (146:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (568:ZMod 1009)
    else
      (793:ZMod 1009))
    else
      (if i.val < 75 then
      (96:ZMod 1009)
    else
      (640:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (367:ZMod 1009)
    else
      (if i.val < 78 then
      (387:ZMod 1009)
    else
      (996:ZMod 1009)))
    else
      (if i.val < 80 then
      (756:ZMod 1009)
    else
      (if i.val < 81 then
      (456:ZMod 1009)
    else
      (374:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (156:ZMod 1009)
    else
      (if i.val < 84 then
      (555:ZMod 1009)
    else
      (420:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (844:ZMod 1009)
    else
      (299:ZMod 1009))
    else
      (if i.val < 88 then
      (369:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))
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
def kerVals9 : List ℕ := [498,353,981,886,372,163,273,180,266,659,36,393,140,129,963,146,930,718,632,100,501,377,282,632,259,469,910,874,31,576,962,541,597,559,325,538,822,633,135,374,839,829,819,201,706,779,890,18,342,316,170,62,650,305,994,429,709,678,53,186,839,318,242,763,205,89,315,522,998,950,7,146,568,793,96,640,367,387,996,756,456,374,156,555,420,844,299,369,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
theorem kerVals9_eq : List.ofFn (fun k : Fin 102 => (kernel9 k).val) = kerVals9 := by decide +kernel
theorem k9row0 : dotZ (uRowsMod.getD 0 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row1 : dotZ (uRowsMod.getD 1 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row2 : dotZ (uRowsMod.getD 2 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row3 : dotZ (uRowsMod.getD 3 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row4 : dotZ (uRowsMod.getD 4 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row5 : dotZ (uRowsMod.getD 5 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row6 : dotZ (uRowsMod.getD 6 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row7 : dotZ (uRowsMod.getD 7 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row8 : dotZ (uRowsMod.getD 8 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row9 : dotZ (uRowsMod.getD 9 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row10 : dotZ (uRowsMod.getD 10 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row11 : dotZ (uRowsMod.getD 11 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row12 : dotZ (uRowsMod.getD 12 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row13 : dotZ (uRowsMod.getD 13 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row14 : dotZ (uRowsMod.getD 14 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row15 : dotZ (uRowsMod.getD 15 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row16 : dotZ (uRowsMod.getD 16 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row17 : dotZ (uRowsMod.getD 17 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row18 : dotZ (uRowsMod.getD 18 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row19 : dotZ (uRowsMod.getD 19 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row20 : dotZ (uRowsMod.getD 20 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row21 : dotZ (uRowsMod.getD 21 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row22 : dotZ (uRowsMod.getD 22 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row23 : dotZ (uRowsMod.getD 23 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row24 : dotZ (uRowsMod.getD 24 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row25 : dotZ (uRowsMod.getD 25 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row26 : dotZ (uRowsMod.getD 26 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row27 : dotZ (uRowsMod.getD 27 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row28 : dotZ (uRowsMod.getD 28 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row29 : dotZ (uRowsMod.getD 29 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row30 : dotZ (uRowsMod.getD 30 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row31 : dotZ (uRowsMod.getD 31 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row32 : dotZ (uRowsMod.getD 32 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row33 : dotZ (uRowsMod.getD 33 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row34 : dotZ (uRowsMod.getD 34 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row35 : dotZ (uRowsMod.getD 35 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row36 : dotZ (uRowsMod.getD 36 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row37 : dotZ (uRowsMod.getD 37 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row38 : dotZ (uRowsMod.getD 38 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row39 : dotZ (uRowsMod.getD 39 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row40 : dotZ (uRowsMod.getD 40 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row41 : dotZ (uRowsMod.getD 41 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row42 : dotZ (uRowsMod.getD 42 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row43 : dotZ (uRowsMod.getD 43 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row44 : dotZ (uRowsMod.getD 44 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row45 : dotZ (uRowsMod.getD 45 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row46 : dotZ (uRowsMod.getD 46 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row47 : dotZ (uRowsMod.getD 47 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row48 : dotZ (uRowsMod.getD 48 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row49 : dotZ (uRowsMod.getD 49 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row50 : dotZ (uRowsMod.getD 50 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row51 : dotZ (uRowsMod.getD 51 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row52 : dotZ (uRowsMod.getD 52 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row53 : dotZ (uRowsMod.getD 53 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row54 : dotZ (uRowsMod.getD 54 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row55 : dotZ (uRowsMod.getD 55 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row56 : dotZ (uRowsMod.getD 56 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row57 : dotZ (uRowsMod.getD 57 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row58 : dotZ (uRowsMod.getD 58 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row59 : dotZ (uRowsMod.getD 59 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row60 : dotZ (uRowsMod.getD 60 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row61 : dotZ (uRowsMod.getD 61 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row62 : dotZ (uRowsMod.getD 62 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row63 : dotZ (uRowsMod.getD 63 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row64 : dotZ (uRowsMod.getD 64 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row65 : dotZ (uRowsMod.getD 65 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row66 : dotZ (uRowsMod.getD 66 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row67 : dotZ (uRowsMod.getD 67 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row68 : dotZ (uRowsMod.getD 68 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row69 : dotZ (uRowsMod.getD 69 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row70 : dotZ (uRowsMod.getD 70 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row71 : dotZ (uRowsMod.getD 71 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row72 : dotZ (uRowsMod.getD 72 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row73 : dotZ (uRowsMod.getD 73 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row74 : dotZ (uRowsMod.getD 74 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row75 : dotZ (uRowsMod.getD 75 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row76 : dotZ (uRowsMod.getD 76 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row77 : dotZ (uRowsMod.getD 77 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row78 : dotZ (uRowsMod.getD 78 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row79 : dotZ (uRowsMod.getD 79 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row80 : dotZ (uRowsMod.getD 80 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row81 : dotZ (uRowsMod.getD 81 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row82 : dotZ (uRowsMod.getD 82 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row83 : dotZ (uRowsMod.getD 83 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row84 : dotZ (uRowsMod.getD 84 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row85 : dotZ (uRowsMod.getD 85 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row86 : dotZ (uRowsMod.getD 86 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row87 : dotZ (uRowsMod.getD 87 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel9 uRowsMod kerVals9 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals9_eq
  intro i
  fin_cases i
  · exact k9row0
  · exact k9row1
  · exact k9row2
  · exact k9row3
  · exact k9row4
  · exact k9row5
  · exact k9row6
  · exact k9row7
  · exact k9row8
  · exact k9row9
  · exact k9row10
  · exact k9row11
  · exact k9row12
  · exact k9row13
  · exact k9row14
  · exact k9row15
  · exact k9row16
  · exact k9row17
  · exact k9row18
  · exact k9row19
  · exact k9row20
  · exact k9row21
  · exact k9row22
  · exact k9row23
  · exact k9row24
  · exact k9row25
  · exact k9row26
  · exact k9row27
  · exact k9row28
  · exact k9row29
  · exact k9row30
  · exact k9row31
  · exact k9row32
  · exact k9row33
  · exact k9row34
  · exact k9row35
  · exact k9row36
  · exact k9row37
  · exact k9row38
  · exact k9row39
  · exact k9row40
  · exact k9row41
  · exact k9row42
  · exact k9row43
  · exact k9row44
  · exact k9row45
  · exact k9row46
  · exact k9row47
  · exact k9row48
  · exact k9row49
  · exact k9row50
  · exact k9row51
  · exact k9row52
  · exact k9row53
  · exact k9row54
  · exact k9row55
  · exact k9row56
  · exact k9row57
  · exact k9row58
  · exact k9row59
  · exact k9row60
  · exact k9row61
  · exact k9row62
  · exact k9row63
  · exact k9row64
  · exact k9row65
  · exact k9row66
  · exact k9row67
  · exact k9row68
  · exact k9row69
  · exact k9row70
  · exact k9row71
  · exact k9row72
  · exact k9row73
  · exact k9row74
  · exact k9row75
  · exact k9row76
  · exact k9row77
  · exact k9row78
  · exact k9row79
  · exact k9row80
  · exact k9row81
  · exact k9row82
  · exact k9row83
  · exact k9row84
  · exact k9row85
  · exact k9row86
  · exact k9row87

def kernel10 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (268:ZMod 1009)
    else
      (if i.val < 2 then
      (868:ZMod 1009)
    else
      (247:ZMod 1009)))
    else
      (if i.val < 4 then
      (281:ZMod 1009)
    else
      (if i.val < 5 then
      (299:ZMod 1009)
    else
      (610:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (852:ZMod 1009)
    else
      (if i.val < 8 then
      (567:ZMod 1009)
    else
      (929:ZMod 1009)))
    else
      (if i.val < 10 then
      (558:ZMod 1009)
    else
      (if i.val < 11 then
      (867:ZMod 1009)
    else
      (518:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (230:ZMod 1009)
    else
      (if i.val < 14 then
      (185:ZMod 1009)
    else
      (413:ZMod 1009)))
    else
      (if i.val < 16 then
      (441:ZMod 1009)
    else
      (if i.val < 17 then
      (599:ZMod 1009)
    else
      (914:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (243:ZMod 1009)
    else
      (if i.val < 20 then
      (646:ZMod 1009)
    else
      (687:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (13:ZMod 1009)
    else
      (869:ZMod 1009))
    else
      (if i.val < 24 then
      (486:ZMod 1009)
    else
      (531:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (436:ZMod 1009)
    else
      (if i.val < 27 then
      (894:ZMod 1009)
    else
      (329:ZMod 1009)))
    else
      (if i.val < 29 then
      (477:ZMod 1009)
    else
      (if i.val < 30 then
      (179:ZMod 1009)
    else
      (221:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (522:ZMod 1009)
    else
      (if i.val < 33 then
      (540:ZMod 1009)
    else
      (574:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (989:ZMod 1009)
    else
      (683:ZMod 1009))
    else
      (if i.val < 37 then
      (77:ZMod 1009)
    else
      (503:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (57:ZMod 1009)
    else
      (if i.val < 40 then
      (35:ZMod 1009)
    else
      (147:ZMod 1009)))
    else
      (if i.val < 42 then
      (159:ZMod 1009)
    else
      (if i.val < 43 then
      (538:ZMod 1009)
    else
      (300:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (985:ZMod 1009)
    else
      (if i.val < 46 then
      (510:ZMod 1009)
    else
      (660:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (739:ZMod 1009)
    else
      (751:ZMod 1009))
    else
      (if i.val < 50 then
      (673:ZMod 1009)
    else
      (935:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (63:ZMod 1009)
    else
      (if i.val < 53 then
      (520:ZMod 1009)
    else
      (272:ZMod 1009)))
    else
      (if i.val < 55 then
      (512:ZMod 1009)
    else
      (if i.val < 56 then
      (259:ZMod 1009)
    else
      (372:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (682:ZMod 1009)
    else
      (if i.val < 59 then
      (691:ZMod 1009)
    else
      (732:ZMod 1009)))
    else
      (if i.val < 61 then
      (800:ZMod 1009)
    else
      (if i.val < 62 then
      (459:ZMod 1009)
    else
      (884:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (735:ZMod 1009)
    else
      (if i.val < 65 then
      (643:ZMod 1009)
    else
      (606:ZMod 1009)))
    else
      (if i.val < 67 then
      (290:ZMod 1009)
    else
      (if i.val < 68 then
      (911:ZMod 1009)
    else
      (409:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (583:ZMod 1009)
    else
      (if i.val < 71 then
      (637:ZMod 1009)
    else
      (108:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (552:ZMod 1009)
    else
      (201:ZMod 1009))
    else
      (if i.val < 75 then
      (13:ZMod 1009)
    else
      (927:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (469:ZMod 1009)
    else
      (if i.val < 78 then
      (551:ZMod 1009)
    else
      (609:ZMod 1009)))
    else
      (if i.val < 80 then
      (268:ZMod 1009)
    else
      (if i.val < 81 then
      (482:ZMod 1009)
    else
      (209:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (574:ZMod 1009)
    else
      (if i.val < 84 then
      (664:ZMod 1009)
    else
      (671:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (147:ZMod 1009)
    else
      (360:ZMod 1009))
    else
      (if i.val < 88 then
      (77:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals10 : List ℕ := [268,868,247,281,299,610,852,567,929,558,867,518,230,185,413,441,599,914,243,646,687,13,869,486,531,436,894,329,477,179,221,522,540,574,989,683,77,503,57,35,147,159,538,300,985,510,660,739,751,673,935,63,520,272,512,259,372,682,691,732,800,459,884,735,643,606,290,911,409,583,637,108,552,201,13,927,469,551,609,268,482,209,574,664,671,147,360,77,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem kerVals10_eq : List.ofFn (fun k : Fin 102 => (kernel10 k).val) = kerVals10 := by decide +kernel
theorem k10row0 : dotZ (uRowsMod.getD 0 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row1 : dotZ (uRowsMod.getD 1 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row2 : dotZ (uRowsMod.getD 2 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row3 : dotZ (uRowsMod.getD 3 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row4 : dotZ (uRowsMod.getD 4 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row5 : dotZ (uRowsMod.getD 5 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row6 : dotZ (uRowsMod.getD 6 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row7 : dotZ (uRowsMod.getD 7 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row8 : dotZ (uRowsMod.getD 8 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row9 : dotZ (uRowsMod.getD 9 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row10 : dotZ (uRowsMod.getD 10 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row11 : dotZ (uRowsMod.getD 11 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row12 : dotZ (uRowsMod.getD 12 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row13 : dotZ (uRowsMod.getD 13 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row14 : dotZ (uRowsMod.getD 14 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row15 : dotZ (uRowsMod.getD 15 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row16 : dotZ (uRowsMod.getD 16 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row17 : dotZ (uRowsMod.getD 17 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row18 : dotZ (uRowsMod.getD 18 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row19 : dotZ (uRowsMod.getD 19 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row20 : dotZ (uRowsMod.getD 20 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row21 : dotZ (uRowsMod.getD 21 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row22 : dotZ (uRowsMod.getD 22 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row23 : dotZ (uRowsMod.getD 23 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row24 : dotZ (uRowsMod.getD 24 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row25 : dotZ (uRowsMod.getD 25 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row26 : dotZ (uRowsMod.getD 26 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row27 : dotZ (uRowsMod.getD 27 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row28 : dotZ (uRowsMod.getD 28 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row29 : dotZ (uRowsMod.getD 29 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row30 : dotZ (uRowsMod.getD 30 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row31 : dotZ (uRowsMod.getD 31 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row32 : dotZ (uRowsMod.getD 32 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row33 : dotZ (uRowsMod.getD 33 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row34 : dotZ (uRowsMod.getD 34 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row35 : dotZ (uRowsMod.getD 35 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row36 : dotZ (uRowsMod.getD 36 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row37 : dotZ (uRowsMod.getD 37 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row38 : dotZ (uRowsMod.getD 38 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row39 : dotZ (uRowsMod.getD 39 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row40 : dotZ (uRowsMod.getD 40 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row41 : dotZ (uRowsMod.getD 41 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row42 : dotZ (uRowsMod.getD 42 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row43 : dotZ (uRowsMod.getD 43 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row44 : dotZ (uRowsMod.getD 44 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row45 : dotZ (uRowsMod.getD 45 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row46 : dotZ (uRowsMod.getD 46 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row47 : dotZ (uRowsMod.getD 47 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row48 : dotZ (uRowsMod.getD 48 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row49 : dotZ (uRowsMod.getD 49 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row50 : dotZ (uRowsMod.getD 50 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row51 : dotZ (uRowsMod.getD 51 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row52 : dotZ (uRowsMod.getD 52 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row53 : dotZ (uRowsMod.getD 53 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row54 : dotZ (uRowsMod.getD 54 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row55 : dotZ (uRowsMod.getD 55 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row56 : dotZ (uRowsMod.getD 56 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row57 : dotZ (uRowsMod.getD 57 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row58 : dotZ (uRowsMod.getD 58 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row59 : dotZ (uRowsMod.getD 59 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row60 : dotZ (uRowsMod.getD 60 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row61 : dotZ (uRowsMod.getD 61 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row62 : dotZ (uRowsMod.getD 62 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row63 : dotZ (uRowsMod.getD 63 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row64 : dotZ (uRowsMod.getD 64 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row65 : dotZ (uRowsMod.getD 65 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row66 : dotZ (uRowsMod.getD 66 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row67 : dotZ (uRowsMod.getD 67 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row68 : dotZ (uRowsMod.getD 68 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row69 : dotZ (uRowsMod.getD 69 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row70 : dotZ (uRowsMod.getD 70 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row71 : dotZ (uRowsMod.getD 71 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row72 : dotZ (uRowsMod.getD 72 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row73 : dotZ (uRowsMod.getD 73 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row74 : dotZ (uRowsMod.getD 74 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row75 : dotZ (uRowsMod.getD 75 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row76 : dotZ (uRowsMod.getD 76 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row77 : dotZ (uRowsMod.getD 77 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row78 : dotZ (uRowsMod.getD 78 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row79 : dotZ (uRowsMod.getD 79 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row80 : dotZ (uRowsMod.getD 80 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row81 : dotZ (uRowsMod.getD 81 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row82 : dotZ (uRowsMod.getD 82 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row83 : dotZ (uRowsMod.getD 83 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row84 : dotZ (uRowsMod.getD 84 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row85 : dotZ (uRowsMod.getD 85 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row86 : dotZ (uRowsMod.getD 86 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row87 : dotZ (uRowsMod.getD 87 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem kernel10_ok : reduceMat 1009 rowMatrix *ᵥ kernel10=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel10 uRowsMod kerVals10 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals10_eq
  intro i
  fin_cases i
  · exact k10row0
  · exact k10row1
  · exact k10row2
  · exact k10row3
  · exact k10row4
  · exact k10row5
  · exact k10row6
  · exact k10row7
  · exact k10row8
  · exact k10row9
  · exact k10row10
  · exact k10row11
  · exact k10row12
  · exact k10row13
  · exact k10row14
  · exact k10row15
  · exact k10row16
  · exact k10row17
  · exact k10row18
  · exact k10row19
  · exact k10row20
  · exact k10row21
  · exact k10row22
  · exact k10row23
  · exact k10row24
  · exact k10row25
  · exact k10row26
  · exact k10row27
  · exact k10row28
  · exact k10row29
  · exact k10row30
  · exact k10row31
  · exact k10row32
  · exact k10row33
  · exact k10row34
  · exact k10row35
  · exact k10row36
  · exact k10row37
  · exact k10row38
  · exact k10row39
  · exact k10row40
  · exact k10row41
  · exact k10row42
  · exact k10row43
  · exact k10row44
  · exact k10row45
  · exact k10row46
  · exact k10row47
  · exact k10row48
  · exact k10row49
  · exact k10row50
  · exact k10row51
  · exact k10row52
  · exact k10row53
  · exact k10row54
  · exact k10row55
  · exact k10row56
  · exact k10row57
  · exact k10row58
  · exact k10row59
  · exact k10row60
  · exact k10row61
  · exact k10row62
  · exact k10row63
  · exact k10row64
  · exact k10row65
  · exact k10row66
  · exact k10row67
  · exact k10row68
  · exact k10row69
  · exact k10row70
  · exact k10row71
  · exact k10row72
  · exact k10row73
  · exact k10row74
  · exact k10row75
  · exact k10row76
  · exact k10row77
  · exact k10row78
  · exact k10row79
  · exact k10row80
  · exact k10row81
  · exact k10row82
  · exact k10row83
  · exact k10row84
  · exact k10row85
  · exact k10row86
  · exact k10row87

def kernel11 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (178:ZMod 1009)
    else
      (if i.val < 2 then
      (971:ZMod 1009)
    else
      (779:ZMod 1009)))
    else
      (if i.val < 4 then
      (437:ZMod 1009)
    else
      (if i.val < 5 then
      (900:ZMod 1009)
    else
      (698:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (184:ZMod 1009)
    else
      (if i.val < 8 then
      (472:ZMod 1009)
    else
      (722:ZMod 1009)))
    else
      (if i.val < 10 then
      (699:ZMod 1009)
    else
      (if i.val < 11 then
      (985:ZMod 1009)
    else
      (86:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (124:ZMod 1009)
    else
      (if i.val < 14 then
      (645:ZMod 1009)
    else
      (815:ZMod 1009)))
    else
      (if i.val < 16 then
      (812:ZMod 1009)
    else
      (if i.val < 17 then
      (522:ZMod 1009)
    else
      (984:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (802:ZMod 1009)
    else
      (if i.val < 20 then
      (888:ZMod 1009)
    else
      (147:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (145:ZMod 1009)
    else
      (660:ZMod 1009))
    else
      (if i.val < 24 then
      (269:ZMod 1009)
    else
      (814:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (971:ZMod 1009)
    else
      (if i.val < 27 then
      (763:ZMod 1009)
    else
      (618:ZMod 1009)))
    else
      (if i.val < 29 then
      (485:ZMod 1009)
    else
      (if i.val < 30 then
      (69:ZMod 1009)
    else
      (783:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (898:ZMod 1009)
    else
      (if i.val < 33 then
      (222:ZMod 1009)
    else
      (365:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (466:ZMod 1009)
    else
      (260:ZMod 1009))
    else
      (if i.val < 37 then
      (608:ZMod 1009)
    else
      (388:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (493:ZMod 1009)
    else
      (if i.val < 40 then
      (545:ZMod 1009)
    else
      (857:ZMod 1009)))
    else
      (if i.val < 42 then
      (838:ZMod 1009)
    else
      (if i.val < 43 then
      (779:ZMod 1009)
    else
      (880:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (185:ZMod 1009)
    else
      (if i.val < 46 then
      (1:ZMod 1009)
    else
      (463:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (866:ZMod 1009)
    else
      (314:ZMod 1009))
    else
      (if i.val < 50 then
      (117:ZMod 1009)
    else
      (825:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (684:ZMod 1009)
    else
      (if i.val < 53 then
      (364:ZMod 1009)
    else
      (325:ZMod 1009)))
    else
      (if i.val < 55 then
      (731:ZMod 1009)
    else
      (if i.val < 56 then
      (462:ZMod 1009)
    else
      (780:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (724:ZMod 1009)
    else
      (if i.val < 59 then
      (887:ZMod 1009)
    else
      (914:ZMod 1009)))
    else
      (if i.val < 61 then
      (697:ZMod 1009)
    else
      (if i.val < 62 then
      (936:ZMod 1009)
    else
      (486:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (747:ZMod 1009)
    else
      (if i.val < 65 then
      (568:ZMod 1009)
    else
      (289:ZMod 1009)))
    else
      (if i.val < 67 then
      (814:ZMod 1009)
    else
      (if i.val < 68 then
      (67:ZMod 1009)
    else
      (311:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (737:ZMod 1009)
    else
      (if i.val < 71 then
      (216:ZMod 1009)
    else
      (532:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (126:ZMod 1009)
    else
      (62:ZMod 1009))
    else
      (if i.val < 75 then
      (480:ZMod 1009)
    else
      (729:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (816:ZMod 1009)
    else
      (if i.val < 78 then
      (573:ZMod 1009)
    else
      (99:ZMod 1009)))
    else
      (if i.val < 80 then
      (8:ZMod 1009)
    else
      (if i.val < 81 then
      (295:ZMod 1009)
    else
      (394:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (182:ZMod 1009)
    else
      (if i.val < 84 then
      (305:ZMod 1009)
    else
      (746:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (626:ZMod 1009)
    else
      (688:ZMod 1009))
    else
      (if i.val < 88 then
      (782:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals11 : List ℕ := [178,971,779,437,900,698,184,472,722,699,985,86,124,645,815,812,522,984,802,888,147,145,660,269,814,971,763,618,485,69,783,898,222,365,466,260,608,388,493,545,857,838,779,880,185,1,463,866,314,117,825,684,364,325,731,462,780,724,887,914,697,936,486,747,568,289,814,67,311,737,216,532,126,62,480,729,816,573,99,8,295,394,182,305,746,626,688,782,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
theorem kerVals11_eq : List.ofFn (fun k : Fin 102 => (kernel11 k).val) = kerVals11 := by decide +kernel
theorem k11row0 : dotZ (uRowsMod.getD 0 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row1 : dotZ (uRowsMod.getD 1 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row2 : dotZ (uRowsMod.getD 2 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row3 : dotZ (uRowsMod.getD 3 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row4 : dotZ (uRowsMod.getD 4 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row5 : dotZ (uRowsMod.getD 5 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row6 : dotZ (uRowsMod.getD 6 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row7 : dotZ (uRowsMod.getD 7 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row8 : dotZ (uRowsMod.getD 8 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row9 : dotZ (uRowsMod.getD 9 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row10 : dotZ (uRowsMod.getD 10 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row11 : dotZ (uRowsMod.getD 11 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row12 : dotZ (uRowsMod.getD 12 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row13 : dotZ (uRowsMod.getD 13 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row14 : dotZ (uRowsMod.getD 14 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row15 : dotZ (uRowsMod.getD 15 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row16 : dotZ (uRowsMod.getD 16 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row17 : dotZ (uRowsMod.getD 17 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row18 : dotZ (uRowsMod.getD 18 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row19 : dotZ (uRowsMod.getD 19 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row20 : dotZ (uRowsMod.getD 20 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row21 : dotZ (uRowsMod.getD 21 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row22 : dotZ (uRowsMod.getD 22 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row23 : dotZ (uRowsMod.getD 23 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row24 : dotZ (uRowsMod.getD 24 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row25 : dotZ (uRowsMod.getD 25 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row26 : dotZ (uRowsMod.getD 26 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row27 : dotZ (uRowsMod.getD 27 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row28 : dotZ (uRowsMod.getD 28 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row29 : dotZ (uRowsMod.getD 29 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row30 : dotZ (uRowsMod.getD 30 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row31 : dotZ (uRowsMod.getD 31 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row32 : dotZ (uRowsMod.getD 32 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row33 : dotZ (uRowsMod.getD 33 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row34 : dotZ (uRowsMod.getD 34 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row35 : dotZ (uRowsMod.getD 35 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row36 : dotZ (uRowsMod.getD 36 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row37 : dotZ (uRowsMod.getD 37 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row38 : dotZ (uRowsMod.getD 38 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row39 : dotZ (uRowsMod.getD 39 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row40 : dotZ (uRowsMod.getD 40 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row41 : dotZ (uRowsMod.getD 41 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row42 : dotZ (uRowsMod.getD 42 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row43 : dotZ (uRowsMod.getD 43 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row44 : dotZ (uRowsMod.getD 44 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row45 : dotZ (uRowsMod.getD 45 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row46 : dotZ (uRowsMod.getD 46 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row47 : dotZ (uRowsMod.getD 47 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row48 : dotZ (uRowsMod.getD 48 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row49 : dotZ (uRowsMod.getD 49 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row50 : dotZ (uRowsMod.getD 50 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row51 : dotZ (uRowsMod.getD 51 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row52 : dotZ (uRowsMod.getD 52 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row53 : dotZ (uRowsMod.getD 53 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row54 : dotZ (uRowsMod.getD 54 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row55 : dotZ (uRowsMod.getD 55 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row56 : dotZ (uRowsMod.getD 56 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row57 : dotZ (uRowsMod.getD 57 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row58 : dotZ (uRowsMod.getD 58 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row59 : dotZ (uRowsMod.getD 59 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row60 : dotZ (uRowsMod.getD 60 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row61 : dotZ (uRowsMod.getD 61 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row62 : dotZ (uRowsMod.getD 62 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row63 : dotZ (uRowsMod.getD 63 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row64 : dotZ (uRowsMod.getD 64 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row65 : dotZ (uRowsMod.getD 65 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row66 : dotZ (uRowsMod.getD 66 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row67 : dotZ (uRowsMod.getD 67 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row68 : dotZ (uRowsMod.getD 68 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row69 : dotZ (uRowsMod.getD 69 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row70 : dotZ (uRowsMod.getD 70 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row71 : dotZ (uRowsMod.getD 71 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row72 : dotZ (uRowsMod.getD 72 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row73 : dotZ (uRowsMod.getD 73 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row74 : dotZ (uRowsMod.getD 74 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row75 : dotZ (uRowsMod.getD 75 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row76 : dotZ (uRowsMod.getD 76 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row77 : dotZ (uRowsMod.getD 77 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row78 : dotZ (uRowsMod.getD 78 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row79 : dotZ (uRowsMod.getD 79 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row80 : dotZ (uRowsMod.getD 80 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row81 : dotZ (uRowsMod.getD 81 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row82 : dotZ (uRowsMod.getD 82 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row83 : dotZ (uRowsMod.getD 83 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row84 : dotZ (uRowsMod.getD 84 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row85 : dotZ (uRowsMod.getD 85 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row86 : dotZ (uRowsMod.getD 86 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row87 : dotZ (uRowsMod.getD 87 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem kernel11_ok : reduceMat 1009 rowMatrix *ᵥ kernel11=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel11 uRowsMod kerVals11 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals11_eq
  intro i
  fin_cases i
  · exact k11row0
  · exact k11row1
  · exact k11row2
  · exact k11row3
  · exact k11row4
  · exact k11row5
  · exact k11row6
  · exact k11row7
  · exact k11row8
  · exact k11row9
  · exact k11row10
  · exact k11row11
  · exact k11row12
  · exact k11row13
  · exact k11row14
  · exact k11row15
  · exact k11row16
  · exact k11row17
  · exact k11row18
  · exact k11row19
  · exact k11row20
  · exact k11row21
  · exact k11row22
  · exact k11row23
  · exact k11row24
  · exact k11row25
  · exact k11row26
  · exact k11row27
  · exact k11row28
  · exact k11row29
  · exact k11row30
  · exact k11row31
  · exact k11row32
  · exact k11row33
  · exact k11row34
  · exact k11row35
  · exact k11row36
  · exact k11row37
  · exact k11row38
  · exact k11row39
  · exact k11row40
  · exact k11row41
  · exact k11row42
  · exact k11row43
  · exact k11row44
  · exact k11row45
  · exact k11row46
  · exact k11row47
  · exact k11row48
  · exact k11row49
  · exact k11row50
  · exact k11row51
  · exact k11row52
  · exact k11row53
  · exact k11row54
  · exact k11row55
  · exact k11row56
  · exact k11row57
  · exact k11row58
  · exact k11row59
  · exact k11row60
  · exact k11row61
  · exact k11row62
  · exact k11row63
  · exact k11row64
  · exact k11row65
  · exact k11row66
  · exact k11row67
  · exact k11row68
  · exact k11row69
  · exact k11row70
  · exact k11row71
  · exact k11row72
  · exact k11row73
  · exact k11row74
  · exact k11row75
  · exact k11row76
  · exact k11row77
  · exact k11row78
  · exact k11row79
  · exact k11row80
  · exact k11row81
  · exact k11row82
  · exact k11row83
  · exact k11row84
  · exact k11row85
  · exact k11row86
  · exact k11row87
end
end Conjectures.Erdos.P931.IntegerK19L3D8
