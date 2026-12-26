module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard33Kernel4

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel5 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (608:ZMod 1009)
    else
      (if i.val < 2 then
      (846:ZMod 1009)
    else
      (770:ZMod 1009)))
    else
      (if i.val < 4 then
      (217:ZMod 1009)
    else
      (if i.val < 5 then
      (300:ZMod 1009)
    else
      (275:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (25:ZMod 1009)
    else
      (if i.val < 8 then
      (530:ZMod 1009)
    else
      (769:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (828:ZMod 1009)
    else
      (169:ZMod 1009))
    else
      (if i.val < 12 then
      (13:ZMod 1009)
    else
      (874:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (384:ZMod 1009)
    else
      (if i.val < 15 then
      (626:ZMod 1009)
    else
      (4:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (506:ZMod 1009)
    else
      (576:ZMod 1009))
    else
      (if i.val < 19 then
      (448:ZMod 1009)
    else
      (187:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (47:ZMod 1009)
    else
      (if i.val < 22 then
      (796:ZMod 1009)
    else
      (502:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (381:ZMod 1009)
    else
      (442:ZMod 1009))
    else
      (if i.val < 26 then
      (517:ZMod 1009)
    else
      (69:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (41:ZMod 1009)
    else
      (if i.val < 29 then
      (996:ZMod 1009)
    else
      (309:ZMod 1009)))
    else
      (if i.val < 31 then
      (620:ZMod 1009)
    else
      (if i.val < 32 then
      (362:ZMod 1009)
    else
      (732:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (322:ZMod 1009)
    else
      (if i.val < 35 then
      (411:ZMod 1009)
    else
      (293:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (685:ZMod 1009)
    else
      (234:ZMod 1009))
    else
      (if i.val < 39 then
      (36:ZMod 1009)
    else
      (84:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (165:ZMod 1009)
    else
      (if i.val < 42 then
      (382:ZMod 1009)
    else
      (337:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (608:ZMod 1009)
    else
      (167:ZMod 1009))
    else
      (if i.val < 46 then
      (328:ZMod 1009)
    else
      (269:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (764:ZMod 1009)
    else
      (if i.val < 49 then
      (138:ZMod 1009)
    else
      (944:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (383:ZMod 1009)
    else
      (132:ZMod 1009))
    else
      (if i.val < 53 then
      (941:ZMod 1009)
    else
      (866:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (308:ZMod 1009)
    else
      (if i.val < 56 then
      (603:ZMod 1009)
    else
      (379:ZMod 1009)))
    else
      (if i.val < 58 then
      (744:ZMod 1009)
    else
      (if i.val < 59 then
      (505:ZMod 1009)
    else
      (46:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (363:ZMod 1009)
    else
      (if i.val < 62 then
      (569:ZMod 1009)
    else
      (855:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (956:ZMod 1009)
    else
      (176:ZMod 1009))
    else
      (if i.val < 66 then
      (621:ZMod 1009)
    else
      (879:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (339:ZMod 1009)
    else
      (if i.val < 69 then
      (112:ZMod 1009)
    else
      (927:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (843:ZMod 1009)
    else
      (359:ZMod 1009))
    else
      (if i.val < 73 then
      (692:ZMod 1009)
    else
      (843:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (682:ZMod 1009)
    else
      (if i.val < 76 then
      (782:ZMod 1009)
    else
      (113:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (41:ZMod 1009)
    else
      (357:ZMod 1009))
    else
      (if i.val < 80 then
      (650:ZMod 1009)
    else
      (833:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (652:ZMod 1009)
    else
      (if i.val < 83 then
      (983:ZMod 1009)
    else
      (961:ZMod 1009)))
    else
      (if i.val < 85 then
      (652:ZMod 1009)
    else
      (if i.val < 86 then
      (314:ZMod 1009)
    else
      (613:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (732:ZMod 1009)
    else
      (if i.val < 89 then
      (102:ZMod 1009)
    else
      (73:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (191:ZMod 1009)
    else
      (405:ZMod 1009))
    else
      (if i.val < 93 then
      (488:ZMod 1009)
    else
      (981:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (310:ZMod 1009)
    else
      (if i.val < 96 then
      (943:ZMod 1009)
    else
      (367:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      (0:ZMod 1009)
    else
      (if i.val < 103 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals5 : List ℕ := [608,846,770,217,300,275,25,530,769,828,169,13,874,384,626,4,506,576,448,187,47,796,502,381,442,517,69,41,996,309,620,362,732,322,411,293,685,234,36,84,165,382,337,608,167,328,269,764,138,944,383,132,941,866,308,603,379,744,505,46,363,569,855,956,176,621,879,339,112,927,843,359,692,843,682,782,113,41,357,650,833,652,983,961,652,314,613,732,102,73,191,405,488,981,310,943,367,0,0,0,0,0,1,0,0,0,0,0]
theorem kerVals5_eq : List.ofFn (fun k : Fin 108 => (kernel5 k).val) = kerVals5 := by decide +kernel
theorem k5row0 : dotZ (uRowsMod.getD 0 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row1 : dotZ (uRowsMod.getD 1 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row2 : dotZ (uRowsMod.getD 2 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row3 : dotZ (uRowsMod.getD 3 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row4 : dotZ (uRowsMod.getD 4 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row5 : dotZ (uRowsMod.getD 5 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row6 : dotZ (uRowsMod.getD 6 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row7 : dotZ (uRowsMod.getD 7 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row8 : dotZ (uRowsMod.getD 8 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row9 : dotZ (uRowsMod.getD 9 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row10 : dotZ (uRowsMod.getD 10 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row11 : dotZ (uRowsMod.getD 11 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row12 : dotZ (uRowsMod.getD 12 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row13 : dotZ (uRowsMod.getD 13 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row14 : dotZ (uRowsMod.getD 14 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row15 : dotZ (uRowsMod.getD 15 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row16 : dotZ (uRowsMod.getD 16 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row17 : dotZ (uRowsMod.getD 17 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row18 : dotZ (uRowsMod.getD 18 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row19 : dotZ (uRowsMod.getD 19 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row20 : dotZ (uRowsMod.getD 20 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row21 : dotZ (uRowsMod.getD 21 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row22 : dotZ (uRowsMod.getD 22 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row23 : dotZ (uRowsMod.getD 23 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row24 : dotZ (uRowsMod.getD 24 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row25 : dotZ (uRowsMod.getD 25 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row26 : dotZ (uRowsMod.getD 26 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row27 : dotZ (uRowsMod.getD 27 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row28 : dotZ (uRowsMod.getD 28 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row29 : dotZ (uRowsMod.getD 29 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row30 : dotZ (uRowsMod.getD 30 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row31 : dotZ (uRowsMod.getD 31 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row32 : dotZ (uRowsMod.getD 32 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row33 : dotZ (uRowsMod.getD 33 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row34 : dotZ (uRowsMod.getD 34 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row35 : dotZ (uRowsMod.getD 35 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row36 : dotZ (uRowsMod.getD 36 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row37 : dotZ (uRowsMod.getD 37 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row38 : dotZ (uRowsMod.getD 38 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row39 : dotZ (uRowsMod.getD 39 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row40 : dotZ (uRowsMod.getD 40 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row41 : dotZ (uRowsMod.getD 41 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row42 : dotZ (uRowsMod.getD 42 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row43 : dotZ (uRowsMod.getD 43 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row44 : dotZ (uRowsMod.getD 44 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row45 : dotZ (uRowsMod.getD 45 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row46 : dotZ (uRowsMod.getD 46 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row47 : dotZ (uRowsMod.getD 47 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row48 : dotZ (uRowsMod.getD 48 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row49 : dotZ (uRowsMod.getD 49 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row50 : dotZ (uRowsMod.getD 50 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row51 : dotZ (uRowsMod.getD 51 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row52 : dotZ (uRowsMod.getD 52 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row53 : dotZ (uRowsMod.getD 53 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row54 : dotZ (uRowsMod.getD 54 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row55 : dotZ (uRowsMod.getD 55 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row56 : dotZ (uRowsMod.getD 56 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row57 : dotZ (uRowsMod.getD 57 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row58 : dotZ (uRowsMod.getD 58 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row59 : dotZ (uRowsMod.getD 59 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row60 : dotZ (uRowsMod.getD 60 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row61 : dotZ (uRowsMod.getD 61 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row62 : dotZ (uRowsMod.getD 62 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row63 : dotZ (uRowsMod.getD 63 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row64 : dotZ (uRowsMod.getD 64 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row65 : dotZ (uRowsMod.getD 65 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row66 : dotZ (uRowsMod.getD 66 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row67 : dotZ (uRowsMod.getD 67 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row68 : dotZ (uRowsMod.getD 68 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row69 : dotZ (uRowsMod.getD 69 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row70 : dotZ (uRowsMod.getD 70 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row71 : dotZ (uRowsMod.getD 71 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row72 : dotZ (uRowsMod.getD 72 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row73 : dotZ (uRowsMod.getD 73 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row74 : dotZ (uRowsMod.getD 74 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row75 : dotZ (uRowsMod.getD 75 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row76 : dotZ (uRowsMod.getD 76 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row77 : dotZ (uRowsMod.getD 77 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row78 : dotZ (uRowsMod.getD 78 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row79 : dotZ (uRowsMod.getD 79 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row80 : dotZ (uRowsMod.getD 80 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row81 : dotZ (uRowsMod.getD 81 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row82 : dotZ (uRowsMod.getD 82 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row83 : dotZ (uRowsMod.getD 83 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row84 : dotZ (uRowsMod.getD 84 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row85 : dotZ (uRowsMod.getD 85 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row86 : dotZ (uRowsMod.getD 86 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row87 : dotZ (uRowsMod.getD 87 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row88 : dotZ (uRowsMod.getD 88 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row89 : dotZ (uRowsMod.getD 89 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row90 : dotZ (uRowsMod.getD 90 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row91 : dotZ (uRowsMod.getD 91 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row92 : dotZ (uRowsMod.getD 92 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row93 : dotZ (uRowsMod.getD 93 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row94 : dotZ (uRowsMod.getD 94 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row95 : dotZ (uRowsMod.getD 95 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row96 : dotZ (uRowsMod.getD 96 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel5 uRowsMod kerVals5 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals5_eq
  intro i
  fin_cases i
  · exact k5row0
  · exact k5row1
  · exact k5row2
  · exact k5row3
  · exact k5row4
  · exact k5row5
  · exact k5row6
  · exact k5row7
  · exact k5row8
  · exact k5row9
  · exact k5row10
  · exact k5row11
  · exact k5row12
  · exact k5row13
  · exact k5row14
  · exact k5row15
  · exact k5row16
  · exact k5row17
  · exact k5row18
  · exact k5row19
  · exact k5row20
  · exact k5row21
  · exact k5row22
  · exact k5row23
  · exact k5row24
  · exact k5row25
  · exact k5row26
  · exact k5row27
  · exact k5row28
  · exact k5row29
  · exact k5row30
  · exact k5row31
  · exact k5row32
  · exact k5row33
  · exact k5row34
  · exact k5row35
  · exact k5row36
  · exact k5row37
  · exact k5row38
  · exact k5row39
  · exact k5row40
  · exact k5row41
  · exact k5row42
  · exact k5row43
  · exact k5row44
  · exact k5row45
  · exact k5row46
  · exact k5row47
  · exact k5row48
  · exact k5row49
  · exact k5row50
  · exact k5row51
  · exact k5row52
  · exact k5row53
  · exact k5row54
  · exact k5row55
  · exact k5row56
  · exact k5row57
  · exact k5row58
  · exact k5row59
  · exact k5row60
  · exact k5row61
  · exact k5row62
  · exact k5row63
  · exact k5row64
  · exact k5row65
  · exact k5row66
  · exact k5row67
  · exact k5row68
  · exact k5row69
  · exact k5row70
  · exact k5row71
  · exact k5row72
  · exact k5row73
  · exact k5row74
  · exact k5row75
  · exact k5row76
  · exact k5row77
  · exact k5row78
  · exact k5row79
  · exact k5row80
  · exact k5row81
  · exact k5row82
  · exact k5row83
  · exact k5row84
  · exact k5row85
  · exact k5row86
  · exact k5row87
  · exact k5row88
  · exact k5row89
  · exact k5row90
  · exact k5row91
  · exact k5row92
  · exact k5row93
  · exact k5row94
  · exact k5row95
  · exact k5row96
end
end Conjectures.Erdos.P931.IntegerK21L3D9
