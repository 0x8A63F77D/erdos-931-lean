module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard24Kernel5

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel6 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (27:ZMod 1009)
    else
      (530:ZMod 1009))
    else
      (if i.val < 3 then
      (213:ZMod 1009)
    else
      (if i.val < 4 then
      (804:ZMod 1009)
    else
      (312:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (708:ZMod 1009)
    else
      (148:ZMod 1009))
    else
      (if i.val < 8 then
      (56:ZMod 1009)
    else
      (if i.val < 9 then
      (127:ZMod 1009)
    else
      (1004:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (486:ZMod 1009)
    else
      (933:ZMod 1009))
    else
      (if i.val < 13 then
      (556:ZMod 1009)
    else
      (if i.val < 14 then
      (894:ZMod 1009)
    else
      (295:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (640:ZMod 1009)
    else
      (if i.val < 17 then
      (306:ZMod 1009)
    else
      (212:ZMod 1009)))
    else
      (if i.val < 19 then
      (755:ZMod 1009)
    else
      (if i.val < 20 then
      (89:ZMod 1009)
    else
      (496:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (544:ZMod 1009)
    else
      (652:ZMod 1009))
    else
      (if i.val < 24 then
      (898:ZMod 1009)
    else
      (if i.val < 25 then
      (724:ZMod 1009)
    else
      (328:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (376:ZMod 1009)
    else
      (231:ZMod 1009))
    else
      (if i.val < 29 then
      (530:ZMod 1009)
    else
      (if i.val < 30 then
      (508:ZMod 1009)
    else
      (405:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (348:ZMod 1009)
    else
      (968:ZMod 1009))
    else
      (if i.val < 34 then
      (367:ZMod 1009)
    else
      (if i.val < 35 then
      (320:ZMod 1009)
    else
      (471:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (839:ZMod 1009)
    else
      (if i.val < 38 then
      (169:ZMod 1009)
    else
      (636:ZMod 1009)))
    else
      (if i.val < 40 then
      (656:ZMod 1009)
    else
      (if i.val < 41 then
      (478:ZMod 1009)
    else
      (298:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (325:ZMod 1009)
    else
      (507:ZMod 1009))
    else
      (if i.val < 45 then
      (475:ZMod 1009)
    else
      (if i.val < 46 then
      (336:ZMod 1009)
    else
      (250:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (423:ZMod 1009)
    else
      (259:ZMod 1009))
    else
      (if i.val < 50 then
      (701:ZMod 1009)
    else
      (if i.val < 51 then
      (418:ZMod 1009)
    else
      (731:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (187:ZMod 1009)
    else
      (348:ZMod 1009))
    else
      (if i.val < 55 then
      (696:ZMod 1009)
    else
      (if i.val < 56 then
      (530:ZMod 1009)
    else
      (60:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (710:ZMod 1009)
    else
      (if i.val < 59 then
      (86:ZMod 1009)
    else
      (540:ZMod 1009)))
    else
      (if i.val < 61 then
      (751:ZMod 1009)
    else
      (if i.val < 62 then
      (544:ZMod 1009)
    else
      (419:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (687:ZMod 1009)
    else
      (936:ZMod 1009))
    else
      (if i.val < 66 then
      (940:ZMod 1009)
    else
      (if i.val < 67 then
      (621:ZMod 1009)
    else
      (980:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (374:ZMod 1009)
    else
      (767:ZMod 1009))
    else
      (if i.val < 71 then
      (27:ZMod 1009)
    else
      (if i.val < 72 then
      (810:ZMod 1009)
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
      (1:ZMod 1009)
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
def kerVals6 : List ℕ := [27,530,213,804,312,708,148,56,127,1004,486,933,556,894,295,640,306,212,755,89,496,544,652,898,724,328,376,231,530,508,405,348,968,367,320,471,839,169,636,656,478,298,325,507,475,336,250,423,259,701,418,731,187,348,696,530,60,710,86,540,751,544,419,687,936,940,621,980,374,767,27,810,0,0,0,0,0,0,1,0,0,0,0,0]
theorem kerVals6_eq : List.ofFn (fun k : Fin 84 => (kernel6 k).val) = kerVals6 := by decide +kernel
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
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel6 uRowsMod kerVals6 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals6_eq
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
end
end Conjectures.Erdos.P931.IntegerK16L3D7
