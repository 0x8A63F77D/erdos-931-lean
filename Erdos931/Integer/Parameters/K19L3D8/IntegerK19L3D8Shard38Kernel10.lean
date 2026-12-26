module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard37Kernel9

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel10 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (268:ZMod 1009)
    else
      (if i.val < 2 then
      (868:ZMod 1009)
    else
      (247:ZMod 1009)))
    else
      (if i.val < 4 then
      (281:ZMod 1009)
    else
      (if i.val < 5 then
      (299:ZMod 1009)
    else
      (610:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (852:ZMod 1009)
    else
      (if i.val < 8 then
      (567:ZMod 1009)
    else
      (929:ZMod 1009)))
    else
      (if i.val < 10 then
      (558:ZMod 1009)
    else
      (if i.val < 11 then
      (867:ZMod 1009)
    else
      (518:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (230:ZMod 1009)
    else
      (if i.val < 14 then
      (185:ZMod 1009)
    else
      (413:ZMod 1009)))
    else
      (if i.val < 16 then
      (441:ZMod 1009)
    else
      (if i.val < 17 then
      (599:ZMod 1009)
    else
      (914:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (243:ZMod 1009)
    else
      (if i.val < 20 then
      (646:ZMod 1009)
    else
      (687:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (13:ZMod 1009)
    else
      (869:ZMod 1009))
    else
      (if i.val < 24 then
      (486:ZMod 1009)
    else
      (531:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (436:ZMod 1009)
    else
      (if i.val < 27 then
      (894:ZMod 1009)
    else
      (329:ZMod 1009)))
    else
      (if i.val < 29 then
      (477:ZMod 1009)
    else
      (if i.val < 30 then
      (179:ZMod 1009)
    else
      (221:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (522:ZMod 1009)
    else
      (if i.val < 33 then
      (540:ZMod 1009)
    else
      (574:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (989:ZMod 1009)
    else
      (683:ZMod 1009))
    else
      (if i.val < 37 then
      (77:ZMod 1009)
    else
      (503:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (57:ZMod 1009)
    else
      (if i.val < 40 then
      (35:ZMod 1009)
    else
      (147:ZMod 1009)))
    else
      (if i.val < 42 then
      (159:ZMod 1009)
    else
      (if i.val < 43 then
      (538:ZMod 1009)
    else
      (300:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (985:ZMod 1009)
    else
      (if i.val < 46 then
      (510:ZMod 1009)
    else
      (660:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (739:ZMod 1009)
    else
      (751:ZMod 1009))
    else
      (if i.val < 50 then
      (673:ZMod 1009)
    else
      (935:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (63:ZMod 1009)
    else
      (if i.val < 53 then
      (520:ZMod 1009)
    else
      (272:ZMod 1009)))
    else
      (if i.val < 55 then
      (512:ZMod 1009)
    else
      (if i.val < 56 then
      (259:ZMod 1009)
    else
      (372:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (682:ZMod 1009)
    else
      (if i.val < 59 then
      (691:ZMod 1009)
    else
      (732:ZMod 1009)))
    else
      (if i.val < 61 then
      (800:ZMod 1009)
    else
      (if i.val < 62 then
      (459:ZMod 1009)
    else
      (884:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (735:ZMod 1009)
    else
      (if i.val < 65 then
      (643:ZMod 1009)
    else
      (606:ZMod 1009)))
    else
      (if i.val < 67 then
      (290:ZMod 1009)
    else
      (if i.val < 68 then
      (911:ZMod 1009)
    else
      (409:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (583:ZMod 1009)
    else
      (if i.val < 71 then
      (637:ZMod 1009)
    else
      (108:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (552:ZMod 1009)
    else
      (201:ZMod 1009))
    else
      (if i.val < 75 then
      (13:ZMod 1009)
    else
      (927:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (469:ZMod 1009)
    else
      (if i.val < 78 then
      (551:ZMod 1009)
    else
      (609:ZMod 1009)))
    else
      (if i.val < 80 then
      (268:ZMod 1009)
    else
      (if i.val < 81 then
      (482:ZMod 1009)
    else
      (209:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (574:ZMod 1009)
    else
      (if i.val < 84 then
      (664:ZMod 1009)
    else
      (671:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (147:ZMod 1009)
    else
      (360:ZMod 1009))
    else
      (if i.val < 88 then
      (77:ZMod 1009)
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
      (1:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals10 : List ℕ := [268,868,247,281,299,610,852,567,929,558,867,518,230,185,413,441,599,914,243,646,687,13,869,486,531,436,894,329,477,179,221,522,540,574,989,683,77,503,57,35,147,159,538,300,985,510,660,739,751,673,935,63,520,272,512,259,372,682,691,732,800,459,884,735,643,606,290,911,409,583,637,108,552,201,13,927,469,551,609,268,482,209,574,664,671,147,360,77,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem kerVals10_eq : List.ofFn (fun k : Fin 102 => (kernel10 k).val) = kerVals10 := by decide +kernel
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
theorem k10row72 : dotZ (uRowsMod.getD 72 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row73 : dotZ (uRowsMod.getD 73 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row74 : dotZ (uRowsMod.getD 74 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row75 : dotZ (uRowsMod.getD 75 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row76 : dotZ (uRowsMod.getD 76 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row77 : dotZ (uRowsMod.getD 77 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row78 : dotZ (uRowsMod.getD 78 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row79 : dotZ (uRowsMod.getD 79 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row80 : dotZ (uRowsMod.getD 80 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row81 : dotZ (uRowsMod.getD 81 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row82 : dotZ (uRowsMod.getD 82 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row83 : dotZ (uRowsMod.getD 83 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row84 : dotZ (uRowsMod.getD 84 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row85 : dotZ (uRowsMod.getD 85 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row86 : dotZ (uRowsMod.getD 86 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row87 : dotZ (uRowsMod.getD 87 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem kernel10_ok : reduceMat 1009 rowMatrix *ᵥ kernel10=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel10 uRowsMod kerVals10 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals10_eq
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
  · exact k10row72
  · exact k10row73
  · exact k10row74
  · exact k10row75
  · exact k10row76
  · exact k10row77
  · exact k10row78
  · exact k10row79
  · exact k10row80
  · exact k10row81
  · exact k10row82
  · exact k10row83
  · exact k10row84
  · exact k10row85
  · exact k10row86
  · exact k10row87
end
end Conjectures.Erdos.P931.IntegerK19L3D8
