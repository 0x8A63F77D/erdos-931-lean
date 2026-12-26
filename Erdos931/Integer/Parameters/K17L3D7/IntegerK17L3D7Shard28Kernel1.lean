module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard27Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel1 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (691:ZMod 1009)
    else
      (800:ZMod 1009))
    else
      (if i.val < 3 then
      (817:ZMod 1009)
    else
      (if i.val < 4 then
      (196:ZMod 1009)
    else
      (775:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (742:ZMod 1009)
    else
      (751:ZMod 1009))
    else
      (if i.val < 8 then
      (786:ZMod 1009)
    else
      (if i.val < 9 then
      (455:ZMod 1009)
    else
      (687:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (470:ZMod 1009)
    else
      (807:ZMod 1009))
    else
      (if i.val < 13 then
      (524:ZMod 1009)
    else
      (if i.val < 14 then
      (887:ZMod 1009)
    else
      (641:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (796:ZMod 1009)
    else
      (if i.val < 17 then
      (846:ZMod 1009)
    else
      (291:ZMod 1009)))
    else
      (if i.val < 19 then
      (147:ZMod 1009)
    else
      (if i.val < 20 then
      (971:ZMod 1009)
    else
      (783:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (90:ZMod 1009)
    else
      (959:ZMod 1009))
    else
      (if i.val < 24 then
      (351:ZMod 1009)
    else
      (if i.val < 25 then
      (482:ZMod 1009)
    else
      (733:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (276:ZMod 1009)
    else
      (762:ZMod 1009))
    else
      (if i.val < 29 then
      (436:ZMod 1009)
    else
      (if i.val < 30 then
      (446:ZMod 1009)
    else
      (77:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (766:ZMod 1009)
    else
      (203:ZMod 1009))
    else
      (if i.val < 34 then
      (451:ZMod 1009)
    else
      (if i.val < 35 then
      (810:ZMod 1009)
    else
      (798:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (332:ZMod 1009)
    else
      (if i.val < 38 then
      (907:ZMod 1009)
    else
      (273:ZMod 1009)))
    else
      (if i.val < 40 then
      (491:ZMod 1009)
    else
      (if i.val < 41 then
      (120:ZMod 1009)
    else
      (326:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (623:ZMod 1009)
    else
      (262:ZMod 1009))
    else
      (if i.val < 45 then
      (930:ZMod 1009)
    else
      (if i.val < 46 then
      (534:ZMod 1009)
    else
      (832:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (555:ZMod 1009)
    else
      (1:ZMod 1009))
    else
      (if i.val < 50 then
      (883:ZMod 1009)
    else
      (if i.val < 51 then
      (367:ZMod 1009)
    else
      (678:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (138:ZMod 1009)
    else
      (674:ZMod 1009))
    else
      (if i.val < 55 then
      (583:ZMod 1009)
    else
      (if i.val < 56 then
      (134:ZMod 1009)
    else
      (10:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (826:ZMod 1009)
    else
      (if i.val < 59 then
      (999:ZMod 1009)
    else
      (905:ZMod 1009)))
    else
      (if i.val < 61 then
      (550:ZMod 1009)
    else
      (if i.val < 62 then
      (771:ZMod 1009)
    else
      (394:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (541:ZMod 1009)
    else
      (436:ZMod 1009))
    else
      (if i.val < 66 then
      (280:ZMod 1009)
    else
      (if i.val < 67 then
      (37:ZMod 1009)
    else
      (141:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (531:ZMod 1009)
    else
      (811:ZMod 1009))
    else
      (if i.val < 71 then
      (324:ZMod 1009)
    else
      (if i.val < 72 then
      (752:ZMod 1009)
    else
      (121:ZMod 1009)))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (188:ZMod 1009)
    else
      (240:ZMod 1009))
    else
      (if i.val < 76 then
      (243:ZMod 1009)
    else
      (if i.val < 77 then
      (244:ZMod 1009)
    else
      (1002:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (124:ZMod 1009)
    else
      (if i.val < 80 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))
    else
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals1 : List ℕ := [691,800,817,196,775,742,751,786,455,687,470,807,524,887,641,796,846,291,147,971,783,90,959,351,482,733,276,762,436,446,77,766,203,451,810,798,332,907,273,491,120,326,623,262,930,534,832,555,1,883,367,678,138,674,583,134,10,826,999,905,550,771,394,541,436,280,37,141,531,811,324,752,121,188,240,243,244,1002,124,0,1,0,0,0]
theorem kerVals1_eq : List.ofFn (fun k : Fin 84 => (kernel1 k).val) = kerVals1 := by decide +kernel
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
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 79) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 79) (N := 84) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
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
end
end Conjectures.Erdos.P931.IntegerK17L3D7
