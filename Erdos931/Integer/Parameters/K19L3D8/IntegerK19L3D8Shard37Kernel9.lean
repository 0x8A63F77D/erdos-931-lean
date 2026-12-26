module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard36Kernel8

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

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
end
end Conjectures.Erdos.P931.IntegerK19L3D8
