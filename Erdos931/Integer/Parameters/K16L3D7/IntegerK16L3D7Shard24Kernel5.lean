module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard23Kernel4

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel5 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (900:ZMod 1009)
    else
      (561:ZMod 1009))
    else
      (if i.val < 3 then
      (262:ZMod 1009)
    else
      (if i.val < 4 then
      (391:ZMod 1009)
    else
      (603:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (705:ZMod 1009)
    else
      (458:ZMod 1009))
    else
      (if i.val < 8 then
      (929:ZMod 1009)
    else
      (if i.val < 9 then
      (891:ZMod 1009)
    else
      (182:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (537:ZMod 1009)
    else
      (505:ZMod 1009))
    else
      (if i.val < 13 then
      (660:ZMod 1009)
    else
      (if i.val < 14 then
      (870:ZMod 1009)
    else
      (998:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (183:ZMod 1009)
    else
      (if i.val < 17 then
      (788:ZMod 1009)
    else
      (864:ZMod 1009)))
    else
      (if i.val < 19 then
      (729:ZMod 1009)
    else
      (if i.val < 20 then
      (879:ZMod 1009)
    else
      (334:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (598:ZMod 1009)
    else
      (610:ZMod 1009))
    else
      (if i.val < 24 then
      (265:ZMod 1009)
    else
      (if i.val < 25 then
      (78:ZMod 1009)
    else
      (101:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (825:ZMod 1009)
    else
      (717:ZMod 1009))
    else
      (if i.val < 29 then
      (295:ZMod 1009)
    else
      (if i.val < 30 then
      (348:ZMod 1009)
    else
      (246:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (635:ZMod 1009)
    else
      (908:ZMod 1009))
    else
      (if i.val < 34 then
      (254:ZMod 1009)
    else
      (if i.val < 35 then
      (301:ZMod 1009)
    else
      (647:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (907:ZMod 1009)
    else
      (if i.val < 38 then
      (381:ZMod 1009)
    else
      (632:ZMod 1009)))
    else
      (if i.val < 40 then
      (217:ZMod 1009)
    else
      (if i.val < 41 then
      (886:ZMod 1009)
    else
      (156:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (527:ZMod 1009)
    else
      (686:ZMod 1009))
    else
      (if i.val < 45 then
      (969:ZMod 1009)
    else
      (if i.val < 46 then
      (662:ZMod 1009)
    else
      (188:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (392:ZMod 1009)
    else
      (522:ZMod 1009))
    else
      (if i.val < 50 then
      (695:ZMod 1009)
    else
      (if i.val < 51 then
      (488:ZMod 1009)
    else
      (419:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (409:ZMod 1009)
    else
      (640:ZMod 1009))
    else
      (if i.val < 55 then
      (152:ZMod 1009)
    else
      (if i.val < 56 then
      (764:ZMod 1009)
    else
      (765:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (840:ZMod 1009)
    else
      (if i.val < 59 then
      (14:ZMod 1009)
    else
      (474:ZMod 1009)))
    else
      (if i.val < 61 then
      (477:ZMod 1009)
    else
      (if i.val < 62 then
      (862:ZMod 1009)
    else
      (576:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (8:ZMod 1009)
    else
      (757:ZMod 1009))
    else
      (if i.val < 66 then
      (67:ZMod 1009)
    else
      (if i.val < 67 then
      (994:ZMod 1009)
    else
      (646:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (857:ZMod 1009)
    else
      (248:ZMod 1009))
    else
      (if i.val < 71 then
      (83:ZMod 1009)
    else
      (if i.val < 72 then
      (812:ZMod 1009)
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
      (1:ZMod 1009))))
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals5 : List ℕ := [900,561,262,391,603,705,458,929,891,182,537,505,660,870,998,183,788,864,729,879,334,598,610,265,78,101,825,717,295,348,246,635,908,254,301,647,907,381,632,217,886,156,527,686,969,662,188,392,522,695,488,419,409,640,152,764,765,840,14,474,477,862,576,8,757,67,994,646,857,248,83,812,0,0,0,0,0,1,0,0,0,0,0,0]
theorem kerVals5_eq : List.ofFn (fun k : Fin 84 => (kernel5 k).val) = kerVals5 := by decide +kernel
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
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel5 uRowsMod kerVals5 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals5_eq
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
end
end Conjectures.Erdos.P931.IntegerK16L3D7
