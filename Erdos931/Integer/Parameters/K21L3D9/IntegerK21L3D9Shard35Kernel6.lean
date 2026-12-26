module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard34Kernel5

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel6 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (281:ZMod 1009)
    else
      (if i.val < 2 then
      (159:ZMod 1009)
    else
      (476:ZMod 1009)))
    else
      (if i.val < 4 then
      (260:ZMod 1009)
    else
      (if i.val < 5 then
      (104:ZMod 1009)
    else
      (798:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (565:ZMod 1009)
    else
      (if i.val < 8 then
      (759:ZMod 1009)
    else
      (281:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (62:ZMod 1009)
    else
      (732:ZMod 1009))
    else
      (if i.val < 12 then
      (69:ZMod 1009)
    else
      (726:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (654:ZMod 1009)
    else
      (if i.val < 15 then
      (449:ZMod 1009)
    else
      (464:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (222:ZMod 1009)
    else
      (758:ZMod 1009))
    else
      (if i.val < 19 then
      (12:ZMod 1009)
    else
      (437:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (788:ZMod 1009)
    else
      (if i.val < 22 then
      (294:ZMod 1009)
    else
      (507:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (124:ZMod 1009)
    else
      (3:ZMod 1009))
    else
      (if i.val < 26 then
      (576:ZMod 1009)
    else
      (29:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (207:ZMod 1009)
    else
      (if i.val < 29 then
      (747:ZMod 1009)
    else
      (630:ZMod 1009)))
    else
      (if i.val < 31 then
      (996:ZMod 1009)
    else
      (if i.val < 32 then
      (561:ZMod 1009)
    else
      (638:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (841:ZMod 1009)
    else
      (if i.val < 35 then
      (80:ZMod 1009)
    else
      (117:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (732:ZMod 1009)
    else
      (562:ZMod 1009))
    else
      (if i.val < 39 then
      (370:ZMod 1009)
    else
      (234:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (614:ZMod 1009)
    else
      (if i.val < 42 then
      (87:ZMod 1009)
    else
      (597:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (288:ZMod 1009)
    else
      (996:ZMod 1009))
    else
      (if i.val < 46 then
      (982:ZMod 1009)
    else
      (499:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (950:ZMod 1009)
    else
      (if i.val < 49 then
      (533:ZMod 1009)
    else
      (345:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (893:ZMod 1009)
    else
      (278:ZMod 1009))
    else
      (if i.val < 53 then
      (75:ZMod 1009)
    else
      (890:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (938:ZMod 1009)
    else
      (if i.val < 56 then
      (505:ZMod 1009)
    else
      (808:ZMod 1009)))
    else
      (if i.val < 58 then
      (881:ZMod 1009)
    else
      (if i.val < 59 then
      (435:ZMod 1009)
    else
      (842:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (64:ZMod 1009)
    else
      (if i.val < 62 then
      (871:ZMod 1009)
    else
      (396:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (827:ZMod 1009)
    else
      (5:ZMod 1009))
    else
      (if i.val < 66 then
      (514:ZMod 1009)
    else
      (507:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (904:ZMod 1009)
    else
      (if i.val < 69 then
      (661:ZMod 1009)
    else
      (939:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (947:ZMod 1009)
    else
      (250:ZMod 1009))
    else
      (if i.val < 73 then
      (25:ZMod 1009)
    else
      (41:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (990:ZMod 1009)
    else
      (if i.val < 76 then
      (509:ZMod 1009)
    else
      (697:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (985:ZMod 1009)
    else
      (177:ZMod 1009))
    else
      (if i.val < 80 then
      (487:ZMod 1009)
    else
      (525:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (363:ZMod 1009)
    else
      (if i.val < 83 then
      (52:ZMod 1009)
    else
      (791:ZMod 1009)))
    else
      (if i.val < 85 then
      (217:ZMod 1009)
    else
      (if i.val < 86 then
      (775:ZMod 1009)
    else
      (9:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (446:ZMod 1009)
    else
      (if i.val < 89 then
      (654:ZMod 1009)
    else
      (970:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (687:ZMod 1009)
    else
      (232:ZMod 1009))
    else
      (if i.val < 93 then
      (760:ZMod 1009)
    else
      (757:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (180:ZMod 1009)
    else
      (if i.val < 96 then
      (820:ZMod 1009)
    else
      (104:ZMod 1009)))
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
      (1:ZMod 1009)))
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
      (0:ZMod 1009))))))))
def kerVals6 : List ℕ := [281,159,476,260,104,798,565,759,281,62,732,69,726,654,449,464,222,758,12,437,788,294,507,124,3,576,29,207,747,630,996,561,638,841,80,117,732,562,370,234,614,87,597,288,996,982,499,950,533,345,893,278,75,890,938,505,808,881,435,842,64,871,396,827,5,514,507,904,661,939,947,250,25,41,990,509,697,985,177,487,525,363,52,791,217,775,9,446,654,970,687,232,760,757,180,820,104,0,0,0,0,0,0,1,0,0,0,0]
theorem kerVals6_eq : List.ofFn (fun k : Fin 108 => (kernel6 k).val) = kerVals6 := by decide +kernel
theorem k6row0 : dotZ (uRowsMod.getD 0 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row1 : dotZ (uRowsMod.getD 1 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row2 : dotZ (uRowsMod.getD 2 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row3 : dotZ (uRowsMod.getD 3 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row4 : dotZ (uRowsMod.getD 4 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row5 : dotZ (uRowsMod.getD 5 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row6 : dotZ (uRowsMod.getD 6 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row7 : dotZ (uRowsMod.getD 7 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row8 : dotZ (uRowsMod.getD 8 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row9 : dotZ (uRowsMod.getD 9 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row10 : dotZ (uRowsMod.getD 10 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row11 : dotZ (uRowsMod.getD 11 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row12 : dotZ (uRowsMod.getD 12 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row13 : dotZ (uRowsMod.getD 13 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row14 : dotZ (uRowsMod.getD 14 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row15 : dotZ (uRowsMod.getD 15 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row16 : dotZ (uRowsMod.getD 16 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row17 : dotZ (uRowsMod.getD 17 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row18 : dotZ (uRowsMod.getD 18 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row19 : dotZ (uRowsMod.getD 19 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row20 : dotZ (uRowsMod.getD 20 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row21 : dotZ (uRowsMod.getD 21 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row22 : dotZ (uRowsMod.getD 22 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row23 : dotZ (uRowsMod.getD 23 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row24 : dotZ (uRowsMod.getD 24 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row25 : dotZ (uRowsMod.getD 25 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row26 : dotZ (uRowsMod.getD 26 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row27 : dotZ (uRowsMod.getD 27 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row28 : dotZ (uRowsMod.getD 28 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row29 : dotZ (uRowsMod.getD 29 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row30 : dotZ (uRowsMod.getD 30 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row31 : dotZ (uRowsMod.getD 31 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row32 : dotZ (uRowsMod.getD 32 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row33 : dotZ (uRowsMod.getD 33 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row34 : dotZ (uRowsMod.getD 34 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row35 : dotZ (uRowsMod.getD 35 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row36 : dotZ (uRowsMod.getD 36 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row37 : dotZ (uRowsMod.getD 37 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row38 : dotZ (uRowsMod.getD 38 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row39 : dotZ (uRowsMod.getD 39 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row40 : dotZ (uRowsMod.getD 40 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row41 : dotZ (uRowsMod.getD 41 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row42 : dotZ (uRowsMod.getD 42 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row43 : dotZ (uRowsMod.getD 43 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row44 : dotZ (uRowsMod.getD 44 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row45 : dotZ (uRowsMod.getD 45 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row46 : dotZ (uRowsMod.getD 46 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row47 : dotZ (uRowsMod.getD 47 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row48 : dotZ (uRowsMod.getD 48 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row49 : dotZ (uRowsMod.getD 49 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row50 : dotZ (uRowsMod.getD 50 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row51 : dotZ (uRowsMod.getD 51 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row52 : dotZ (uRowsMod.getD 52 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row53 : dotZ (uRowsMod.getD 53 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row54 : dotZ (uRowsMod.getD 54 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row55 : dotZ (uRowsMod.getD 55 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row56 : dotZ (uRowsMod.getD 56 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row57 : dotZ (uRowsMod.getD 57 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row58 : dotZ (uRowsMod.getD 58 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row59 : dotZ (uRowsMod.getD 59 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row60 : dotZ (uRowsMod.getD 60 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row61 : dotZ (uRowsMod.getD 61 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row62 : dotZ (uRowsMod.getD 62 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row63 : dotZ (uRowsMod.getD 63 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row64 : dotZ (uRowsMod.getD 64 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row65 : dotZ (uRowsMod.getD 65 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row66 : dotZ (uRowsMod.getD 66 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row67 : dotZ (uRowsMod.getD 67 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row68 : dotZ (uRowsMod.getD 68 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row69 : dotZ (uRowsMod.getD 69 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row70 : dotZ (uRowsMod.getD 70 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row71 : dotZ (uRowsMod.getD 71 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row72 : dotZ (uRowsMod.getD 72 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row73 : dotZ (uRowsMod.getD 73 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row74 : dotZ (uRowsMod.getD 74 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row75 : dotZ (uRowsMod.getD 75 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row76 : dotZ (uRowsMod.getD 76 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row77 : dotZ (uRowsMod.getD 77 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row78 : dotZ (uRowsMod.getD 78 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row79 : dotZ (uRowsMod.getD 79 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row80 : dotZ (uRowsMod.getD 80 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row81 : dotZ (uRowsMod.getD 81 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row82 : dotZ (uRowsMod.getD 82 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row83 : dotZ (uRowsMod.getD 83 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row84 : dotZ (uRowsMod.getD 84 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row85 : dotZ (uRowsMod.getD 85 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row86 : dotZ (uRowsMod.getD 86 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row87 : dotZ (uRowsMod.getD 87 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row88 : dotZ (uRowsMod.getD 88 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row89 : dotZ (uRowsMod.getD 89 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row90 : dotZ (uRowsMod.getD 90 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row91 : dotZ (uRowsMod.getD 91 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row92 : dotZ (uRowsMod.getD 92 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row93 : dotZ (uRowsMod.getD 93 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row94 : dotZ (uRowsMod.getD 94 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row95 : dotZ (uRowsMod.getD 95 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem k6row96 : dotZ (uRowsMod.getD 96 []) kerVals6 % 1009 = 0 := by decide +kernel
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel6 uRowsMod kerVals6 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals6_eq
  intro i
  fin_cases i
  · exact k6row0
  · exact k6row1
  · exact k6row2
  · exact k6row3
  · exact k6row4
  · exact k6row5
  · exact k6row6
  · exact k6row7
  · exact k6row8
  · exact k6row9
  · exact k6row10
  · exact k6row11
  · exact k6row12
  · exact k6row13
  · exact k6row14
  · exact k6row15
  · exact k6row16
  · exact k6row17
  · exact k6row18
  · exact k6row19
  · exact k6row20
  · exact k6row21
  · exact k6row22
  · exact k6row23
  · exact k6row24
  · exact k6row25
  · exact k6row26
  · exact k6row27
  · exact k6row28
  · exact k6row29
  · exact k6row30
  · exact k6row31
  · exact k6row32
  · exact k6row33
  · exact k6row34
  · exact k6row35
  · exact k6row36
  · exact k6row37
  · exact k6row38
  · exact k6row39
  · exact k6row40
  · exact k6row41
  · exact k6row42
  · exact k6row43
  · exact k6row44
  · exact k6row45
  · exact k6row46
  · exact k6row47
  · exact k6row48
  · exact k6row49
  · exact k6row50
  · exact k6row51
  · exact k6row52
  · exact k6row53
  · exact k6row54
  · exact k6row55
  · exact k6row56
  · exact k6row57
  · exact k6row58
  · exact k6row59
  · exact k6row60
  · exact k6row61
  · exact k6row62
  · exact k6row63
  · exact k6row64
  · exact k6row65
  · exact k6row66
  · exact k6row67
  · exact k6row68
  · exact k6row69
  · exact k6row70
  · exact k6row71
  · exact k6row72
  · exact k6row73
  · exact k6row74
  · exact k6row75
  · exact k6row76
  · exact k6row77
  · exact k6row78
  · exact k6row79
  · exact k6row80
  · exact k6row81
  · exact k6row82
  · exact k6row83
  · exact k6row84
  · exact k6row85
  · exact k6row86
  · exact k6row87
  · exact k6row88
  · exact k6row89
  · exact k6row90
  · exact k6row91
  · exact k6row92
  · exact k6row93
  · exact k6row94
  · exact k6row95
  · exact k6row96
end
end Conjectures.Erdos.P931.IntegerK21L3D9
