module
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8Shard28Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK20L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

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
end
end Conjectures.Erdos.P931.IntegerK20L3D8
