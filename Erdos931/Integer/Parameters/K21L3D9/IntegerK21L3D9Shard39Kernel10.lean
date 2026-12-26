module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard38Kernel9

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel10 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (1:ZMod 1009)
    else
      (if i.val < 2 then
      (916:ZMod 1009)
    else
      (848:ZMod 1009)))
    else
      (if i.val < 4 then
      (813:ZMod 1009)
    else
      (if i.val < 5 then
      (164:ZMod 1009)
    else
      (811:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (209:ZMod 1009)
    else
      (if i.val < 8 then
      (211:ZMod 1009)
    else
      (1000:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (872:ZMod 1009)
    else
      (178:ZMod 1009))
    else
      (if i.val < 12 then
      (930:ZMod 1009)
    else
      (285:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (22:ZMod 1009)
    else
      (if i.val < 15 then
      (626:ZMod 1009)
    else
      (338:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (521:ZMod 1009)
    else
      (155:ZMod 1009))
    else
      (if i.val < 19 then
      (164:ZMod 1009)
    else
      (237:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (31:ZMod 1009)
    else
      (if i.val < 22 then
      (361:ZMod 1009)
    else
      (13:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (237:ZMod 1009)
    else
      (790:ZMod 1009))
    else
      (if i.val < 26 then
      (601:ZMod 1009)
    else
      (724:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (924:ZMod 1009)
    else
      (if i.val < 29 then
      (874:ZMod 1009)
    else
      (292:ZMod 1009)))
    else
      (if i.val < 31 then
      (968:ZMod 1009)
    else
      (if i.val < 32 then
      (384:ZMod 1009)
    else
      (16:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (594:ZMod 1009)
    else
      (if i.val < 35 then
      (264:ZMod 1009)
    else
      (81:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (150:ZMod 1009)
    else
      (31:ZMod 1009))
    else
      (if i.val < 39 then
      (961:ZMod 1009)
    else
      (70:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (991:ZMod 1009)
    else
      (if i.val < 42 then
      (682:ZMod 1009)
    else
      (872:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (526:ZMod 1009)
    else
      (801:ZMod 1009))
    else
      (if i.val < 46 then
      (15:ZMod 1009)
    else
      (611:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (148:ZMod 1009)
    else
      (if i.val < 49 then
      (868:ZMod 1009)
    else
      (113:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (757:ZMod 1009)
    else
      (162:ZMod 1009))
    else
      (if i.val < 53 then
      (326:ZMod 1009)
    else
      (712:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (256:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (250:ZMod 1009)))
    else
      (if i.val < 58 then
      (477:ZMod 1009)
    else
      (if i.val < 59 then
      (870:ZMod 1009)
    else
      (374:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (92:ZMod 1009)
    else
      (if i.val < 62 then
      (175:ZMod 1009)
    else
      (906:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (135:ZMod 1009)
    else
      (443:ZMod 1009))
    else
      (if i.val < 66 then
      (880:ZMod 1009)
    else
      (178:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (621:ZMod 1009)
    else
      (if i.val < 69 then
      (812:ZMod 1009)
    else
      (237:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (239:ZMod 1009)
    else
      (135:ZMod 1009))
    else
      (if i.val < 73 then
      (103:ZMod 1009)
    else
      (950:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (169:ZMod 1009)
    else
      (if i.val < 76 then
      (973:ZMod 1009)
    else
      (520:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (262:ZMod 1009)
    else
      (916:ZMod 1009))
    else
      (if i.val < 80 then
      (117:ZMod 1009)
    else
      (866:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (665:ZMod 1009)
    else
      (if i.val < 83 then
      (800:ZMod 1009)
    else
      (262:ZMod 1009)))
    else
      (if i.val < 85 then
      (556:ZMod 1009)
    else
      (if i.val < 86 then
      (511:ZMod 1009)
    else
      (798:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (424:ZMod 1009)
    else
      (if i.val < 89 then
      (551:ZMod 1009)
    else
      (664:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (817:ZMod 1009)
    else
      (954:ZMod 1009))
    else
      (if i.val < 93 then
      (39:ZMod 1009)
    else
      (190:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (196:ZMod 1009)
    else
      (if i.val < 96 then
      (566:ZMod 1009)
    else
      (661:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      (0:ZMod 1009)
    else
      (if i.val < 103 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals10 : List ℕ := [1,916,848,813,164,811,209,211,1000,872,178,930,285,22,626,338,521,155,164,237,31,361,13,237,790,601,724,924,874,292,968,384,16,594,264,81,150,31,961,70,991,682,872,526,801,15,611,148,868,113,757,162,326,712,256,0,250,477,870,374,92,175,906,135,443,880,178,621,812,237,239,135,103,950,169,973,520,262,916,117,866,665,800,262,556,511,798,424,551,664,817,954,39,190,196,566,661,0,0,0,0,0,0,0,0,0,0,1]
theorem kerVals10_eq : List.ofFn (fun k : Fin 108 => (kernel10 k).val) = kerVals10 := by decide +kernel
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
theorem k10row88 : dotZ (uRowsMod.getD 88 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row89 : dotZ (uRowsMod.getD 89 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row90 : dotZ (uRowsMod.getD 90 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row91 : dotZ (uRowsMod.getD 91 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row92 : dotZ (uRowsMod.getD 92 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row93 : dotZ (uRowsMod.getD 93 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row94 : dotZ (uRowsMod.getD 94 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row95 : dotZ (uRowsMod.getD 95 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem k10row96 : dotZ (uRowsMod.getD 96 []) kerVals10 % 1009 = 0 := by decide +kernel
theorem kernel10_ok : reduceMat 1009 rowMatrix *ᵥ kernel10=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel10 uRowsMod kerVals10 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals10_eq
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
  · exact k10row88
  · exact k10row89
  · exact k10row90
  · exact k10row91
  · exact k10row92
  · exact k10row93
  · exact k10row94
  · exact k10row95
  · exact k10row96


end
end Conjectures.Erdos.P931.IntegerK21L3D9
