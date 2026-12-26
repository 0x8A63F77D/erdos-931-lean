module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard40Kernel12

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel13 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (604:ZMod 1009)
    else
      (if i.val < 2 then
      (334:ZMod 1009)
    else
      (702:ZMod 1009)))
    else
      (if i.val < 4 then
      (209:ZMod 1009)
    else
      (if i.val < 5 then
      (306:ZMod 1009)
    else
      (85:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (519:ZMod 1009)
    else
      (if i.val < 8 then
      (760:ZMod 1009)
    else
      (984:ZMod 1009)))
    else
      (if i.val < 10 then
      (18:ZMod 1009)
    else
      (if i.val < 11 then
      (279:ZMod 1009)
    else
      (501:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (167:ZMod 1009)
    else
      (if i.val < 14 then
      (243:ZMod 1009)
    else
      (789:ZMod 1009)))
    else
      (if i.val < 16 then
      (851:ZMod 1009)
    else
      (if i.val < 17 then
      (248:ZMod 1009)
    else
      (522:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (323:ZMod 1009)
    else
      (if i.val < 20 then
      (288:ZMod 1009)
    else
      (881:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (599:ZMod 1009)
    else
      (573:ZMod 1009))
    else
      (if i.val < 24 then
      (18:ZMod 1009)
    else
      (925:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (774:ZMod 1009)
    else
      (if i.val < 27 then
      (777:ZMod 1009)
    else
      (425:ZMod 1009)))
    else
      (if i.val < 29 then
      (403:ZMod 1009)
    else
      (if i.val < 30 then
      (273:ZMod 1009)
    else
      (847:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (972:ZMod 1009)
    else
      (if i.val < 33 then
      (502:ZMod 1009)
    else
      (912:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (10:ZMod 1009)
    else
      (137:ZMod 1009))
    else
      (if i.val < 37 then
      (928:ZMod 1009)
    else
      (428:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (80:ZMod 1009)
    else
      (if i.val < 40 then
      (683:ZMod 1009)
    else
      (8:ZMod 1009)))
    else
      (if i.val < 42 then
      (821:ZMod 1009)
    else
      (if i.val < 43 then
      (580:ZMod 1009)
    else
      (777:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (103:ZMod 1009)
    else
      (if i.val < 46 then
      (691:ZMod 1009)
    else
      (838:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (245:ZMod 1009)
    else
      (880:ZMod 1009))
    else
      (if i.val < 50 then
      (318:ZMod 1009)
    else
      (193:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (780:ZMod 1009)
    else
      (if i.val < 53 then
      (609:ZMod 1009)
    else
      (594:ZMod 1009)))
    else
      (if i.val < 55 then
      (116:ZMod 1009)
    else
      (if i.val < 56 then
      (969:ZMod 1009)
    else
      (654:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (500:ZMod 1009)
    else
      (if i.val < 59 then
      (333:ZMod 1009)
    else
      (280:ZMod 1009)))
    else
      (if i.val < 61 then
      (41:ZMod 1009)
    else
      (if i.val < 62 then
      (313:ZMod 1009)
    else
      (491:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (507:ZMod 1009)
    else
      (if i.val < 65 then
      (101:ZMod 1009)
    else
      (47:ZMod 1009)))
    else
      (if i.val < 67 then
      (632:ZMod 1009)
    else
      (if i.val < 68 then
      (627:ZMod 1009)
    else
      (168:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (753:ZMod 1009)
    else
      (if i.val < 71 then
      (207:ZMod 1009)
    else
      (463:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (455:ZMod 1009)
    else
      (586:ZMod 1009))
    else
      (if i.val < 75 then
      (75:ZMod 1009)
    else
      (581:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (48:ZMod 1009)
    else
      (if i.val < 78 then
      (548:ZMod 1009)
    else
      (776:ZMod 1009)))
    else
      (if i.val < 80 then
      (335:ZMod 1009)
    else
      (if i.val < 81 then
      (312:ZMod 1009)
    else
      (957:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (921:ZMod 1009)
    else
      (if i.val < 84 then
      (432:ZMod 1009)
    else
      (455:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (162:ZMod 1009)
    else
      (256:ZMod 1009))
    else
      (if i.val < 88 then
      (7:ZMod 1009)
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
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals13 : List ℕ := [604,334,702,209,306,85,519,760,984,18,279,501,167,243,789,851,248,522,323,288,881,599,573,18,925,774,777,425,403,273,847,972,502,912,10,137,928,428,80,683,8,821,580,777,103,691,838,245,880,318,193,780,609,594,116,969,654,500,333,280,41,313,491,507,101,47,632,627,168,753,207,463,455,586,75,581,48,548,776,335,312,957,921,432,455,162,256,7,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem kerVals13_eq : List.ofFn (fun k : Fin 102 => (kernel13 k).val) = kerVals13 := by decide +kernel
theorem k13row0 : dotZ (uRowsMod.getD 0 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row1 : dotZ (uRowsMod.getD 1 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row2 : dotZ (uRowsMod.getD 2 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row3 : dotZ (uRowsMod.getD 3 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row4 : dotZ (uRowsMod.getD 4 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row5 : dotZ (uRowsMod.getD 5 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row6 : dotZ (uRowsMod.getD 6 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row7 : dotZ (uRowsMod.getD 7 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row8 : dotZ (uRowsMod.getD 8 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row9 : dotZ (uRowsMod.getD 9 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row10 : dotZ (uRowsMod.getD 10 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row11 : dotZ (uRowsMod.getD 11 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row12 : dotZ (uRowsMod.getD 12 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row13 : dotZ (uRowsMod.getD 13 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row14 : dotZ (uRowsMod.getD 14 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row15 : dotZ (uRowsMod.getD 15 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row16 : dotZ (uRowsMod.getD 16 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row17 : dotZ (uRowsMod.getD 17 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row18 : dotZ (uRowsMod.getD 18 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row19 : dotZ (uRowsMod.getD 19 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row20 : dotZ (uRowsMod.getD 20 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row21 : dotZ (uRowsMod.getD 21 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row22 : dotZ (uRowsMod.getD 22 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row23 : dotZ (uRowsMod.getD 23 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row24 : dotZ (uRowsMod.getD 24 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row25 : dotZ (uRowsMod.getD 25 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row26 : dotZ (uRowsMod.getD 26 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row27 : dotZ (uRowsMod.getD 27 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row28 : dotZ (uRowsMod.getD 28 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row29 : dotZ (uRowsMod.getD 29 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row30 : dotZ (uRowsMod.getD 30 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row31 : dotZ (uRowsMod.getD 31 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row32 : dotZ (uRowsMod.getD 32 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row33 : dotZ (uRowsMod.getD 33 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row34 : dotZ (uRowsMod.getD 34 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row35 : dotZ (uRowsMod.getD 35 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row36 : dotZ (uRowsMod.getD 36 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row37 : dotZ (uRowsMod.getD 37 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row38 : dotZ (uRowsMod.getD 38 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row39 : dotZ (uRowsMod.getD 39 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row40 : dotZ (uRowsMod.getD 40 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row41 : dotZ (uRowsMod.getD 41 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row42 : dotZ (uRowsMod.getD 42 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row43 : dotZ (uRowsMod.getD 43 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row44 : dotZ (uRowsMod.getD 44 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row45 : dotZ (uRowsMod.getD 45 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row46 : dotZ (uRowsMod.getD 46 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row47 : dotZ (uRowsMod.getD 47 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row48 : dotZ (uRowsMod.getD 48 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row49 : dotZ (uRowsMod.getD 49 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row50 : dotZ (uRowsMod.getD 50 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row51 : dotZ (uRowsMod.getD 51 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row52 : dotZ (uRowsMod.getD 52 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row53 : dotZ (uRowsMod.getD 53 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row54 : dotZ (uRowsMod.getD 54 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row55 : dotZ (uRowsMod.getD 55 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row56 : dotZ (uRowsMod.getD 56 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row57 : dotZ (uRowsMod.getD 57 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row58 : dotZ (uRowsMod.getD 58 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row59 : dotZ (uRowsMod.getD 59 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row60 : dotZ (uRowsMod.getD 60 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row61 : dotZ (uRowsMod.getD 61 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row62 : dotZ (uRowsMod.getD 62 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row63 : dotZ (uRowsMod.getD 63 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row64 : dotZ (uRowsMod.getD 64 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row65 : dotZ (uRowsMod.getD 65 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row66 : dotZ (uRowsMod.getD 66 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row67 : dotZ (uRowsMod.getD 67 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row68 : dotZ (uRowsMod.getD 68 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row69 : dotZ (uRowsMod.getD 69 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row70 : dotZ (uRowsMod.getD 70 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row71 : dotZ (uRowsMod.getD 71 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row72 : dotZ (uRowsMod.getD 72 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row73 : dotZ (uRowsMod.getD 73 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row74 : dotZ (uRowsMod.getD 74 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row75 : dotZ (uRowsMod.getD 75 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row76 : dotZ (uRowsMod.getD 76 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row77 : dotZ (uRowsMod.getD 77 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row78 : dotZ (uRowsMod.getD 78 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row79 : dotZ (uRowsMod.getD 79 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row80 : dotZ (uRowsMod.getD 80 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row81 : dotZ (uRowsMod.getD 81 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row82 : dotZ (uRowsMod.getD 82 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row83 : dotZ (uRowsMod.getD 83 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row84 : dotZ (uRowsMod.getD 84 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row85 : dotZ (uRowsMod.getD 85 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row86 : dotZ (uRowsMod.getD 86 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem k13row87 : dotZ (uRowsMod.getD 87 []) kerVals13 % 1009 = 0 := by decide +kernel
theorem kernel13_ok : reduceMat 1009 rowMatrix *ᵥ kernel13=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel13 uRowsMod kerVals13 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals13_eq
  intro i
  fin_cases i
  · exact k13row0
  · exact k13row1
  · exact k13row2
  · exact k13row3
  · exact k13row4
  · exact k13row5
  · exact k13row6
  · exact k13row7
  · exact k13row8
  · exact k13row9
  · exact k13row10
  · exact k13row11
  · exact k13row12
  · exact k13row13
  · exact k13row14
  · exact k13row15
  · exact k13row16
  · exact k13row17
  · exact k13row18
  · exact k13row19
  · exact k13row20
  · exact k13row21
  · exact k13row22
  · exact k13row23
  · exact k13row24
  · exact k13row25
  · exact k13row26
  · exact k13row27
  · exact k13row28
  · exact k13row29
  · exact k13row30
  · exact k13row31
  · exact k13row32
  · exact k13row33
  · exact k13row34
  · exact k13row35
  · exact k13row36
  · exact k13row37
  · exact k13row38
  · exact k13row39
  · exact k13row40
  · exact k13row41
  · exact k13row42
  · exact k13row43
  · exact k13row44
  · exact k13row45
  · exact k13row46
  · exact k13row47
  · exact k13row48
  · exact k13row49
  · exact k13row50
  · exact k13row51
  · exact k13row52
  · exact k13row53
  · exact k13row54
  · exact k13row55
  · exact k13row56
  · exact k13row57
  · exact k13row58
  · exact k13row59
  · exact k13row60
  · exact k13row61
  · exact k13row62
  · exact k13row63
  · exact k13row64
  · exact k13row65
  · exact k13row66
  · exact k13row67
  · exact k13row68
  · exact k13row69
  · exact k13row70
  · exact k13row71
  · exact k13row72
  · exact k13row73
  · exact k13row74
  · exact k13row75
  · exact k13row76
  · exact k13row77
  · exact k13row78
  · exact k13row79
  · exact k13row80
  · exact k13row81
  · exact k13row82
  · exact k13row83
  · exact k13row84
  · exact k13row85
  · exact k13row86
  · exact k13row87


end
end Conjectures.Erdos.P931.IntegerK19L3D8
