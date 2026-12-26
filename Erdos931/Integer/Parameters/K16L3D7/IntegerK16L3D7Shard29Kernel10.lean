module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard28Kernel9

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel10 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (209:ZMod 1009)
    else
      (703:ZMod 1009))
    else
      (if i.val < 3 then
      (467:ZMod 1009)
    else
      (if i.val < 4 then
      (79:ZMod 1009)
    else
      (413:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (266:ZMod 1009)
    else
      (760:ZMod 1009))
    else
      (if i.val < 8 then
      (60:ZMod 1009)
    else
      (if i.val < 9 then
      (976:ZMod 1009)
    else
      (185:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (911:ZMod 1009)
    else
      (797:ZMod 1009))
    else
      (if i.val < 13 then
      (794:ZMod 1009)
    else
      (if i.val < 14 then
      (682:ZMod 1009)
    else
      (530:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (586:ZMod 1009)
    else
      (if i.val < 17 then
      (684:ZMod 1009)
    else
      (951:ZMod 1009)))
    else
      (if i.val < 19 then
      (202:ZMod 1009)
    else
      (if i.val < 20 then
      (318:ZMod 1009)
    else
      (148:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (780:ZMod 1009)
    else
      (228:ZMod 1009))
    else
      (if i.val < 24 then
      (633:ZMod 1009)
    else
      (if i.val < 25 then
      (649:ZMod 1009)
    else
      (500:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (867:ZMod 1009)
    else
      (301:ZMod 1009))
    else
      (if i.val < 29 then
      (734:ZMod 1009)
    else
      (if i.val < 30 then
      (819:ZMod 1009)
    else
      (972:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (533:ZMod 1009)
    else
      (942:ZMod 1009))
    else
      (if i.val < 34 then
      (1004:ZMod 1009)
    else
      (if i.val < 35 then
      (109:ZMod 1009)
    else
      (276:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (595:ZMod 1009)
    else
      (if i.val < 38 then
      (502:ZMod 1009)
    else
      (857:ZMod 1009)))
    else
      (if i.val < 40 then
      (787:ZMod 1009)
    else
      (if i.val < 41 then
      (171:ZMod 1009)
    else
      (121:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (451:ZMod 1009)
    else
      (317:ZMod 1009))
    else
      (if i.val < 45 then
      (110:ZMod 1009)
    else
      (if i.val < 46 then
      (821:ZMod 1009)
    else
      (469:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (180:ZMod 1009)
    else
      (25:ZMod 1009))
    else
      (if i.val < 50 then
      (321:ZMod 1009)
    else
      (if i.val < 51 then
      (658:ZMod 1009)
    else
      (294:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (681:ZMod 1009)
    else
      (687:ZMod 1009))
    else
      (if i.val < 55 then
      (673:ZMod 1009)
    else
      (if i.val < 56 then
      (148:ZMod 1009)
    else
      (437:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (19:ZMod 1009)
    else
      (if i.val < 59 then
      (874:ZMod 1009)
    else
      (578:ZMod 1009)))
    else
      (if i.val < 61 then
      (977:ZMod 1009)
    else
      (if i.val < 62 then
      (302:ZMod 1009)
    else
      (766:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (273:ZMod 1009)
    else
      (508:ZMod 1009))
    else
      (if i.val < 66 then
      (284:ZMod 1009)
    else
      (if i.val < 67 then
      (287:ZMod 1009)
    else
      (142:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (807:ZMod 1009)
    else
      (272:ZMod 1009))
    else
      (if i.val < 71 then
      (64:ZMod 1009)
    else
      (if i.val < 72 then
      (578:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 76 then
      (0:ZMod 1009)
    else
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (0:ZMod 1009)
    else
      (if i.val < 80 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals10 : List ℕ := [209,703,467,79,413,266,760,60,976,185,911,797,794,682,530,586,684,951,202,318,148,780,228,633,649,500,867,301,734,819,972,533,942,1004,109,276,595,502,857,787,171,121,451,317,110,821,469,180,25,321,658,294,681,687,673,148,437,19,874,578,977,302,766,273,508,284,287,142,807,272,64,578,0,0,0,0,0,0,0,0,0,0,1,0]
theorem kerVals10_eq : List.ofFn (fun k : Fin 84 => (kernel10 k).val) = kerVals10 := by decide +kernel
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
theorem kernel10_ok : reduceMat 1009 rowMatrix *ᵥ kernel10=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel10 uRowsMod kerVals10 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals10_eq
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
end
end Conjectures.Erdos.P931.IntegerK16L3D7
