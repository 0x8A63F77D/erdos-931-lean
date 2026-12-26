module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard32Kernel2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel3 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (878:ZMod 1009)
    else
      (if i.val < 2 then
      (640:ZMod 1009)
    else
      (587:ZMod 1009)))
    else
      (if i.val < 4 then
      (2:ZMod 1009)
    else
      (if i.val < 5 then
      (208:ZMod 1009)
    else
      (513:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (1005:ZMod 1009)
    else
      (if i.val < 8 then
      (925:ZMod 1009)
    else
      (451:ZMod 1009)))
    else
      (if i.val < 10 then
      (293:ZMod 1009)
    else
      (if i.val < 11 then
      (700:ZMod 1009)
    else
      (408:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (670:ZMod 1009)
    else
      (if i.val < 14 then
      (581:ZMod 1009)
    else
      (659:ZMod 1009)))
    else
      (if i.val < 16 then
      (485:ZMod 1009)
    else
      (if i.val < 17 then
      (645:ZMod 1009)
    else
      (495:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (325:ZMod 1009)
    else
      (if i.val < 20 then
      (926:ZMod 1009)
    else
      (990:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (857:ZMod 1009)
    else
      (751:ZMod 1009))
    else
      (if i.val < 24 then
      (448:ZMod 1009)
    else
      (384:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (514:ZMod 1009)
    else
      (if i.val < 27 then
      (622:ZMod 1009)
    else
      (353:ZMod 1009)))
    else
      (if i.val < 29 then
      (477:ZMod 1009)
    else
      (if i.val < 30 then
      (62:ZMod 1009)
    else
      (57:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (287:ZMod 1009)
    else
      (if i.val < 33 then
      (397:ZMod 1009)
    else
      (280:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (105:ZMod 1009)
    else
      (685:ZMod 1009))
    else
      (if i.val < 37 then
      (712:ZMod 1009)
    else
      (864:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (954:ZMod 1009)
    else
      (if i.val < 40 then
      (972:ZMod 1009)
    else
      (924:ZMod 1009)))
    else
      (if i.val < 42 then
      (531:ZMod 1009)
    else
      (if i.val < 43 then
      (578:ZMod 1009)
    else
      (822:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (395:ZMod 1009)
    else
      (if i.val < 46 then
      (874:ZMod 1009)
    else
      (328:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (818:ZMod 1009)
    else
      (545:ZMod 1009))
    else
      (if i.val < 50 then
      (620:ZMod 1009)
    else
      (761:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (283:ZMod 1009)
    else
      (if i.val < 53 then
      (985:ZMod 1009)
    else
      (232:ZMod 1009)))
    else
      (if i.val < 55 then
      (252:ZMod 1009)
    else
      (if i.val < 56 then
      (672:ZMod 1009)
    else
      (70:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (605:ZMod 1009)
    else
      (if i.val < 59 then
      (364:ZMod 1009)
    else
      (264:ZMod 1009)))
    else
      (if i.val < 61 then
      (570:ZMod 1009)
    else
      (if i.val < 62 then
      (901:ZMod 1009)
    else
      (531:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (160:ZMod 1009)
    else
      (if i.val < 65 then
      (814:ZMod 1009)
    else
      (559:ZMod 1009)))
    else
      (if i.val < 67 then
      (52:ZMod 1009)
    else
      (if i.val < 68 then
      (9:ZMod 1009)
    else
      (1006:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (417:ZMod 1009)
    else
      (if i.val < 71 then
      (79:ZMod 1009)
    else
      (242:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (40:ZMod 1009)
    else
      (567:ZMod 1009))
    else
      (if i.val < 75 then
      (881:ZMod 1009)
    else
      (403:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (617:ZMod 1009)
    else
      (if i.val < 78 then
      (938:ZMod 1009)
    else
      (707:ZMod 1009)))
    else
      (if i.val < 80 then
      (152:ZMod 1009)
    else
      (if i.val < 81 then
      (303:ZMod 1009)
    else
      (451:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (569:ZMod 1009)
    else
      (if i.val < 84 then
      (740:ZMod 1009)
    else
      (716:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (59:ZMod 1009)
    else
      (187:ZMod 1009))
    else
      (if i.val < 88 then
      (51:ZMod 1009)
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
      (918:ZMod 1009)))
    else
      (if i.val < 93 then
      (273:ZMod 1009)
    else
      (if i.val < 94 then
      (225:ZMod 1009)
    else
      (426:ZMod 1009))))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      (877:ZMod 1009)
    else
      (if i.val < 97 then
      (426:ZMod 1009)
    else
      (892:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (920:ZMod 1009)
    else
      (1:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals3 : List ℕ := [878,640,587,2,208,513,1005,925,451,293,700,408,670,581,659,485,645,495,325,926,990,857,751,448,384,514,622,353,477,62,57,287,397,280,105,685,712,864,954,972,924,531,578,822,395,874,328,818,545,620,761,283,985,232,252,672,70,605,364,264,570,901,531,160,814,559,52,9,1006,417,79,242,40,567,881,403,617,938,707,152,303,451,569,740,716,59,187,51,0,0,0,918,273,225,426,877,426,892,920,1,0,0]
theorem kerVals3_eq : List.ofFn (fun k : Fin 102 => (kernel3 k).val) = kerVals3 := by decide +kernel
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
theorem k3row90 : dotZ (uRowsMod.getD 90 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row91 : dotZ (uRowsMod.getD 91 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row92 : dotZ (uRowsMod.getD 92 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row93 : dotZ (uRowsMod.getD 93 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row94 : dotZ (uRowsMod.getD 94 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row95 : dotZ (uRowsMod.getD 95 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 96) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 96) (N := 102) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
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
  · exact k3row90
  · exact k3row91
  · exact k3row92
  · exact k3row93
  · exact k3row94
  · exact k3row95
end
end Conjectures.Erdos.P931.IntegerK16L4D5
