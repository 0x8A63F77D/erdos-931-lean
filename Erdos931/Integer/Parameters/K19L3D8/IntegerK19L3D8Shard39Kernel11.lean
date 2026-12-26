module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard38Kernel10

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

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
