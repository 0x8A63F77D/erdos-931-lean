module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard39Kernel11

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel12 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (588:ZMod 1009)
    else
      (if i.val < 2 then
      (880:ZMod 1009)
    else
      (486:ZMod 1009)))
    else
      (if i.val < 4 then
      (990:ZMod 1009)
    else
      (if i.val < 5 then
      (288:ZMod 1009)
    else
      (892:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (497:ZMod 1009)
    else
      (if i.val < 8 then
      (619:ZMod 1009)
    else
      (152:ZMod 1009)))
    else
      (if i.val < 10 then
      (543:ZMod 1009)
    else
      (if i.val < 11 then
      (670:ZMod 1009)
    else
      (7:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (140:ZMod 1009)
    else
      (if i.val < 14 then
      (256:ZMod 1009)
    else
      (300:ZMod 1009)))
    else
      (if i.val < 16 then
      (857:ZMod 1009)
    else
      (if i.val < 17 then
      (227:ZMod 1009)
    else
      (447:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (294:ZMod 1009)
    else
      (if i.val < 20 then
      (828:ZMod 1009)
    else
      (5:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (444:ZMod 1009)
    else
      (491:ZMod 1009))
    else
      (if i.val < 24 then
      (317:ZMod 1009)
    else
      (373:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (898:ZMod 1009)
    else
      (if i.val < 27 then
      (657:ZMod 1009)
    else
      (91:ZMod 1009)))
    else
      (if i.val < 29 then
      (59:ZMod 1009)
    else
      (if i.val < 30 then
      (815:ZMod 1009)
    else
      (454:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (436:ZMod 1009)
    else
      (if i.val < 33 then
      (366:ZMod 1009)
    else
      (484:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (696:ZMod 1009)
    else
      (63:ZMod 1009))
    else
      (if i.val < 37 then
      (831:ZMod 1009)
    else
      (666:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (421:ZMod 1009)
    else
      (if i.val < 40 then
      (468:ZMod 1009)
    else
      (911:ZMod 1009)))
    else
      (if i.val < 42 then
      (11:ZMod 1009)
    else
      (if i.val < 43 then
      (578:ZMod 1009)
    else
      (689:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (247:ZMod 1009)
    else
      (if i.val < 46 then
      (322:ZMod 1009)
    else
      (163:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (337:ZMod 1009)
    else
      (171:ZMod 1009))
    else
      (if i.val < 50 then
      (383:ZMod 1009)
    else
      (490:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (726:ZMod 1009)
    else
      (if i.val < 53 then
      (418:ZMod 1009)
    else
      (451:ZMod 1009)))
    else
      (if i.val < 55 then
      (672:ZMod 1009)
    else
      (if i.val < 56 then
      (682:ZMod 1009)
    else
      (415:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (693:ZMod 1009)
    else
      (if i.val < 59 then
      (376:ZMod 1009)
    else
      (710:ZMod 1009)))
    else
      (if i.val < 61 then
      (942:ZMod 1009)
    else
      (if i.val < 62 then
      (889:ZMod 1009)
    else
      (430:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (79:ZMod 1009)
    else
      (if i.val < 65 then
      (2:ZMod 1009)
    else
      (720:ZMod 1009)))
    else
      (if i.val < 67 then
      (339:ZMod 1009)
    else
      (if i.val < 68 then
      (225:ZMod 1009)
    else
      (613:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (940:ZMod 1009)
    else
      (if i.val < 71 then
      (611:ZMod 1009)
    else
      (362:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (40:ZMod 1009)
    else
      (44:ZMod 1009))
    else
      (if i.val < 75 then
      (617:ZMod 1009)
    else
      (694:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (20:ZMod 1009)
    else
      (if i.val < 78 then
      (932:ZMod 1009)
    else
      (239:ZMod 1009)))
    else
      (if i.val < 80 then
      (94:ZMod 1009)
    else
      (if i.val < 81 then
      (289:ZMod 1009)
    else
      (952:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (48:ZMod 1009)
    else
      (if i.val < 84 then
      (844:ZMod 1009)
    else
      (56:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (449:ZMod 1009)
    else
      (200:ZMod 1009))
    else
      (if i.val < 88 then
      (102:ZMod 1009)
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
      (1:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals12 : List ℕ := [588,880,486,990,288,892,497,619,152,543,670,7,140,256,300,857,227,447,294,828,5,444,491,317,373,898,657,91,59,815,454,436,366,484,696,63,831,666,421,468,911,11,578,689,247,322,163,337,171,383,490,726,418,451,672,682,415,693,376,710,942,889,430,79,2,720,339,225,613,940,611,362,40,44,617,694,20,932,239,94,289,952,48,844,56,449,200,102,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
theorem kerVals12_eq : List.ofFn (fun k : Fin 102 => (kernel12 k).val) = kerVals12 := by decide +kernel
theorem k12row0 : dotZ (uRowsMod.getD 0 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row1 : dotZ (uRowsMod.getD 1 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row2 : dotZ (uRowsMod.getD 2 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row3 : dotZ (uRowsMod.getD 3 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row4 : dotZ (uRowsMod.getD 4 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row5 : dotZ (uRowsMod.getD 5 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row6 : dotZ (uRowsMod.getD 6 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row7 : dotZ (uRowsMod.getD 7 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row8 : dotZ (uRowsMod.getD 8 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row9 : dotZ (uRowsMod.getD 9 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row10 : dotZ (uRowsMod.getD 10 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row11 : dotZ (uRowsMod.getD 11 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row12 : dotZ (uRowsMod.getD 12 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row13 : dotZ (uRowsMod.getD 13 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row14 : dotZ (uRowsMod.getD 14 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row15 : dotZ (uRowsMod.getD 15 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row16 : dotZ (uRowsMod.getD 16 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row17 : dotZ (uRowsMod.getD 17 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row18 : dotZ (uRowsMod.getD 18 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row19 : dotZ (uRowsMod.getD 19 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row20 : dotZ (uRowsMod.getD 20 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row21 : dotZ (uRowsMod.getD 21 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row22 : dotZ (uRowsMod.getD 22 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row23 : dotZ (uRowsMod.getD 23 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row24 : dotZ (uRowsMod.getD 24 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row25 : dotZ (uRowsMod.getD 25 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row26 : dotZ (uRowsMod.getD 26 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row27 : dotZ (uRowsMod.getD 27 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row28 : dotZ (uRowsMod.getD 28 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row29 : dotZ (uRowsMod.getD 29 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row30 : dotZ (uRowsMod.getD 30 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row31 : dotZ (uRowsMod.getD 31 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row32 : dotZ (uRowsMod.getD 32 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row33 : dotZ (uRowsMod.getD 33 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row34 : dotZ (uRowsMod.getD 34 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row35 : dotZ (uRowsMod.getD 35 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row36 : dotZ (uRowsMod.getD 36 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row37 : dotZ (uRowsMod.getD 37 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row38 : dotZ (uRowsMod.getD 38 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row39 : dotZ (uRowsMod.getD 39 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row40 : dotZ (uRowsMod.getD 40 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row41 : dotZ (uRowsMod.getD 41 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row42 : dotZ (uRowsMod.getD 42 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row43 : dotZ (uRowsMod.getD 43 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row44 : dotZ (uRowsMod.getD 44 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row45 : dotZ (uRowsMod.getD 45 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row46 : dotZ (uRowsMod.getD 46 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row47 : dotZ (uRowsMod.getD 47 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row48 : dotZ (uRowsMod.getD 48 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row49 : dotZ (uRowsMod.getD 49 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row50 : dotZ (uRowsMod.getD 50 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row51 : dotZ (uRowsMod.getD 51 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row52 : dotZ (uRowsMod.getD 52 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row53 : dotZ (uRowsMod.getD 53 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row54 : dotZ (uRowsMod.getD 54 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row55 : dotZ (uRowsMod.getD 55 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row56 : dotZ (uRowsMod.getD 56 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row57 : dotZ (uRowsMod.getD 57 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row58 : dotZ (uRowsMod.getD 58 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row59 : dotZ (uRowsMod.getD 59 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row60 : dotZ (uRowsMod.getD 60 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row61 : dotZ (uRowsMod.getD 61 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row62 : dotZ (uRowsMod.getD 62 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row63 : dotZ (uRowsMod.getD 63 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row64 : dotZ (uRowsMod.getD 64 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row65 : dotZ (uRowsMod.getD 65 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row66 : dotZ (uRowsMod.getD 66 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row67 : dotZ (uRowsMod.getD 67 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row68 : dotZ (uRowsMod.getD 68 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row69 : dotZ (uRowsMod.getD 69 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row70 : dotZ (uRowsMod.getD 70 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row71 : dotZ (uRowsMod.getD 71 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row72 : dotZ (uRowsMod.getD 72 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row73 : dotZ (uRowsMod.getD 73 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row74 : dotZ (uRowsMod.getD 74 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row75 : dotZ (uRowsMod.getD 75 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row76 : dotZ (uRowsMod.getD 76 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row77 : dotZ (uRowsMod.getD 77 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row78 : dotZ (uRowsMod.getD 78 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row79 : dotZ (uRowsMod.getD 79 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row80 : dotZ (uRowsMod.getD 80 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row81 : dotZ (uRowsMod.getD 81 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row82 : dotZ (uRowsMod.getD 82 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row83 : dotZ (uRowsMod.getD 83 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row84 : dotZ (uRowsMod.getD 84 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row85 : dotZ (uRowsMod.getD 85 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row86 : dotZ (uRowsMod.getD 86 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem k12row87 : dotZ (uRowsMod.getD 87 []) kerVals12 % 1009 = 0 := by decide +kernel
theorem kernel12_ok : reduceMat 1009 rowMatrix *ᵥ kernel12=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel12 uRowsMod kerVals12 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals12_eq
  intro i
  fin_cases i
  · exact k12row0
  · exact k12row1
  · exact k12row2
  · exact k12row3
  · exact k12row4
  · exact k12row5
  · exact k12row6
  · exact k12row7
  · exact k12row8
  · exact k12row9
  · exact k12row10
  · exact k12row11
  · exact k12row12
  · exact k12row13
  · exact k12row14
  · exact k12row15
  · exact k12row16
  · exact k12row17
  · exact k12row18
  · exact k12row19
  · exact k12row20
  · exact k12row21
  · exact k12row22
  · exact k12row23
  · exact k12row24
  · exact k12row25
  · exact k12row26
  · exact k12row27
  · exact k12row28
  · exact k12row29
  · exact k12row30
  · exact k12row31
  · exact k12row32
  · exact k12row33
  · exact k12row34
  · exact k12row35
  · exact k12row36
  · exact k12row37
  · exact k12row38
  · exact k12row39
  · exact k12row40
  · exact k12row41
  · exact k12row42
  · exact k12row43
  · exact k12row44
  · exact k12row45
  · exact k12row46
  · exact k12row47
  · exact k12row48
  · exact k12row49
  · exact k12row50
  · exact k12row51
  · exact k12row52
  · exact k12row53
  · exact k12row54
  · exact k12row55
  · exact k12row56
  · exact k12row57
  · exact k12row58
  · exact k12row59
  · exact k12row60
  · exact k12row61
  · exact k12row62
  · exact k12row63
  · exact k12row64
  · exact k12row65
  · exact k12row66
  · exact k12row67
  · exact k12row68
  · exact k12row69
  · exact k12row70
  · exact k12row71
  · exact k12row72
  · exact k12row73
  · exact k12row74
  · exact k12row75
  · exact k12row76
  · exact k12row77
  · exact k12row78
  · exact k12row79
  · exact k12row80
  · exact k12row81
  · exact k12row82
  · exact k12row83
  · exact k12row84
  · exact k12row85
  · exact k12row86
  · exact k12row87
end
end Conjectures.Erdos.P931.IntegerK19L3D8
