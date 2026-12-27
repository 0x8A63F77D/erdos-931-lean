module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard27Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel4 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (510:ZMod 1009)
    else
      (751:ZMod 1009))
    else
      (if i.val < 3 then
      (700:ZMod 1009)
    else
      (if i.val < 4 then
      (885:ZMod 1009)
    else
      (791:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (902:ZMod 1009)
    else
      (439:ZMod 1009))
    else
      (if i.val < 8 then
      (631:ZMod 1009)
    else
      (if i.val < 9 then
      (63:ZMod 1009)
    else
      (738:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (651:ZMod 1009)
    else
      (202:ZMod 1009))
    else
      (if i.val < 13 then
      (199:ZMod 1009)
    else
      (if i.val < 14 then
      (239:ZMod 1009)
    else
      (972:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (5:ZMod 1009)
    else
      (if i.val < 17 then
      (553:ZMod 1009)
    else
      (637:ZMod 1009)))
    else
      (if i.val < 19 then
      (718:ZMod 1009)
    else
      (if i.val < 20 then
      (852:ZMod 1009)
    else
      (596:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (369:ZMod 1009)
    else
      (26:ZMod 1009))
    else
      (if i.val < 24 then
      (88:ZMod 1009)
    else
      (if i.val < 25 then
      (848:ZMod 1009)
    else
      (243:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (214:ZMod 1009)
    else
      (449:ZMod 1009))
    else
      (if i.val < 29 then
      (403:ZMod 1009)
    else
      (if i.val < 30 then
      (801:ZMod 1009)
    else
      (346:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (342:ZMod 1009)
    else
      (356:ZMod 1009))
    else
      (if i.val < 34 then
      (198:ZMod 1009)
    else
      (if i.val < 35 then
      (837:ZMod 1009)
    else
      (418:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (112:ZMod 1009)
    else
      (if i.val < 38 then
      (436:ZMod 1009)
    else
      (23:ZMod 1009)))
    else
      (if i.val < 40 then
      (951:ZMod 1009)
    else
      (if i.val < 41 then
      (21:ZMod 1009)
    else
      (369:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (456:ZMod 1009)
    else
      (546:ZMod 1009))
    else
      (if i.val < 45 then
      (802:ZMod 1009)
    else
      (if i.val < 46 then
      (896:ZMod 1009)
    else
      (272:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (206:ZMod 1009)
    else
      (405:ZMod 1009))
    else
      (if i.val < 50 then
      (885:ZMod 1009)
    else
      (if i.val < 51 then
      (471:ZMod 1009)
    else
      (888:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (345:ZMod 1009)
    else
      (820:ZMod 1009))
    else
      (if i.val < 55 then
      (181:ZMod 1009)
    else
      (if i.val < 56 then
      (618:ZMod 1009)
    else
      (315:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (137:ZMod 1009)
    else
      (if i.val < 59 then
      (857:ZMod 1009)
    else
      (497:ZMod 1009)))
    else
      (if i.val < 61 then
      (654:ZMod 1009)
    else
      (if i.val < 62 then
      (103:ZMod 1009)
    else
      (1008:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (853:ZMod 1009)
    else
      (410:ZMod 1009))
    else
      (if i.val < 66 then
      (262:ZMod 1009)
    else
      (if i.val < 67 then
      (524:ZMod 1009)
    else
      (838:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (745:ZMod 1009)
    else
      (300:ZMod 1009))
    else
      (if i.val < 71 then
      (322:ZMod 1009)
    else
      (if i.val < 72 then
      (414:ZMod 1009)
    else
      (273:ZMod 1009)))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (784:ZMod 1009)
    else
      (700:ZMod 1009))
    else
      (if i.val < 76 then
      (937:ZMod 1009)
    else
      (if i.val < 77 then
      (334:ZMod 1009)
    else
      (573:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (587:ZMod 1009)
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
      (1:ZMod 1009))))))))
def kerVals4 : List ℕ := [510,751,700,885,791,902,439,631,63,738,651,202,199,239,972,5,553,637,718,852,596,369,26,88,848,243,214,449,403,801,346,342,356,198,837,418,112,436,23,951,21,369,456,546,802,896,272,206,405,885,471,888,345,820,181,618,315,137,857,497,654,103,1008,853,410,262,524,838,745,300,322,414,273,784,700,937,334,573,587,0,0,0,0,1]
theorem kerVals4_eq : List.ofFn (fun k : Fin 84 => (kernel4 k).val) = kerVals4 := by decide +kernel
theorem k4row0 : dotZ (uRowsMod.getD 0 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row1 : dotZ (uRowsMod.getD 1 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row2 : dotZ (uRowsMod.getD 2 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row3 : dotZ (uRowsMod.getD 3 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row4 : dotZ (uRowsMod.getD 4 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row5 : dotZ (uRowsMod.getD 5 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row6 : dotZ (uRowsMod.getD 6 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row7 : dotZ (uRowsMod.getD 7 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row8 : dotZ (uRowsMod.getD 8 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row9 : dotZ (uRowsMod.getD 9 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row10 : dotZ (uRowsMod.getD 10 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row11 : dotZ (uRowsMod.getD 11 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row12 : dotZ (uRowsMod.getD 12 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row13 : dotZ (uRowsMod.getD 13 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row14 : dotZ (uRowsMod.getD 14 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row15 : dotZ (uRowsMod.getD 15 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row16 : dotZ (uRowsMod.getD 16 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row17 : dotZ (uRowsMod.getD 17 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row18 : dotZ (uRowsMod.getD 18 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row19 : dotZ (uRowsMod.getD 19 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row20 : dotZ (uRowsMod.getD 20 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row21 : dotZ (uRowsMod.getD 21 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row22 : dotZ (uRowsMod.getD 22 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row23 : dotZ (uRowsMod.getD 23 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row24 : dotZ (uRowsMod.getD 24 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row25 : dotZ (uRowsMod.getD 25 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row26 : dotZ (uRowsMod.getD 26 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row27 : dotZ (uRowsMod.getD 27 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row28 : dotZ (uRowsMod.getD 28 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row29 : dotZ (uRowsMod.getD 29 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row30 : dotZ (uRowsMod.getD 30 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row31 : dotZ (uRowsMod.getD 31 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row32 : dotZ (uRowsMod.getD 32 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row33 : dotZ (uRowsMod.getD 33 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row34 : dotZ (uRowsMod.getD 34 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row35 : dotZ (uRowsMod.getD 35 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row36 : dotZ (uRowsMod.getD 36 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row37 : dotZ (uRowsMod.getD 37 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row38 : dotZ (uRowsMod.getD 38 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row39 : dotZ (uRowsMod.getD 39 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row40 : dotZ (uRowsMod.getD 40 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row41 : dotZ (uRowsMod.getD 41 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row42 : dotZ (uRowsMod.getD 42 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row43 : dotZ (uRowsMod.getD 43 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row44 : dotZ (uRowsMod.getD 44 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row45 : dotZ (uRowsMod.getD 45 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row46 : dotZ (uRowsMod.getD 46 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row47 : dotZ (uRowsMod.getD 47 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row48 : dotZ (uRowsMod.getD 48 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row49 : dotZ (uRowsMod.getD 49 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row50 : dotZ (uRowsMod.getD 50 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row51 : dotZ (uRowsMod.getD 51 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row52 : dotZ (uRowsMod.getD 52 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row53 : dotZ (uRowsMod.getD 53 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row54 : dotZ (uRowsMod.getD 54 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row55 : dotZ (uRowsMod.getD 55 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row56 : dotZ (uRowsMod.getD 56 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row57 : dotZ (uRowsMod.getD 57 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row58 : dotZ (uRowsMod.getD 58 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row59 : dotZ (uRowsMod.getD 59 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row60 : dotZ (uRowsMod.getD 60 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row61 : dotZ (uRowsMod.getD 61 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row62 : dotZ (uRowsMod.getD 62 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row63 : dotZ (uRowsMod.getD 63 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row64 : dotZ (uRowsMod.getD 64 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row65 : dotZ (uRowsMod.getD 65 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row66 : dotZ (uRowsMod.getD 66 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row67 : dotZ (uRowsMod.getD 67 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row68 : dotZ (uRowsMod.getD 68 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row69 : dotZ (uRowsMod.getD 69 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row70 : dotZ (uRowsMod.getD 70 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row71 : dotZ (uRowsMod.getD 71 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row72 : dotZ (uRowsMod.getD 72 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row73 : dotZ (uRowsMod.getD 73 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row74 : dotZ (uRowsMod.getD 74 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row75 : dotZ (uRowsMod.getD 75 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row76 : dotZ (uRowsMod.getD 76 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row77 : dotZ (uRowsMod.getD 77 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row78 : dotZ (uRowsMod.getD 78 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 79) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 79) (N := 84) _ kernel4 uRowsMod kerVals4 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals4_eq
  intro i
  fin_cases i
  · exact k4row0
  · exact k4row1
  · exact k4row2
  · exact k4row3
  · exact k4row4
  · exact k4row5
  · exact k4row6
  · exact k4row7
  · exact k4row8
  · exact k4row9
  · exact k4row10
  · exact k4row11
  · exact k4row12
  · exact k4row13
  · exact k4row14
  · exact k4row15
  · exact k4row16
  · exact k4row17
  · exact k4row18
  · exact k4row19
  · exact k4row20
  · exact k4row21
  · exact k4row22
  · exact k4row23
  · exact k4row24
  · exact k4row25
  · exact k4row26
  · exact k4row27
  · exact k4row28
  · exact k4row29
  · exact k4row30
  · exact k4row31
  · exact k4row32
  · exact k4row33
  · exact k4row34
  · exact k4row35
  · exact k4row36
  · exact k4row37
  · exact k4row38
  · exact k4row39
  · exact k4row40
  · exact k4row41
  · exact k4row42
  · exact k4row43
  · exact k4row44
  · exact k4row45
  · exact k4row46
  · exact k4row47
  · exact k4row48
  · exact k4row49
  · exact k4row50
  · exact k4row51
  · exact k4row52
  · exact k4row53
  · exact k4row54
  · exact k4row55
  · exact k4row56
  · exact k4row57
  · exact k4row58
  · exact k4row59
  · exact k4row60
  · exact k4row61
  · exact k4row62
  · exact k4row63
  · exact k4row64
  · exact k4row65
  · exact k4row66
  · exact k4row67
  · exact k4row68
  · exact k4row69
  · exact k4row70
  · exact k4row71
  · exact k4row72
  · exact k4row73
  · exact k4row74
  · exact k4row75
  · exact k4row76
  · exact k4row77
  · exact k4row78


end
end Conjectures.Erdos.P931.IntegerK17L3D7
