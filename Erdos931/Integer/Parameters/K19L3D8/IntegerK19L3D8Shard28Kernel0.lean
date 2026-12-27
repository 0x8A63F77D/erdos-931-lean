module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard27ModAssembly

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (819:ZMod 1009)
    else
      (if i.val < 2 then
      (370:ZMod 1009)
    else
      (336:ZMod 1009)))
    else
      (if i.val < 4 then
      (630:ZMod 1009)
    else
      (if i.val < 5 then
      (1004:ZMod 1009)
    else
      (932:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (252:ZMod 1009)
    else
      (if i.val < 8 then
      (980:ZMod 1009)
    else
      (564:ZMod 1009)))
    else
      (if i.val < 10 then
      (995:ZMod 1009)
    else
      (if i.val < 11 then
      (838:ZMod 1009)
    else
      (628:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (584:ZMod 1009)
    else
      (if i.val < 14 then
      (35:ZMod 1009)
    else
      (993:ZMod 1009)))
    else
      (if i.val < 16 then
      (891:ZMod 1009)
    else
      (if i.val < 17 then
      (665:ZMod 1009)
    else
      (475:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (900:ZMod 1009)
    else
      (if i.val < 20 then
      (59:ZMod 1009)
    else
      (296:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (219:ZMod 1009)
    else
      (792:ZMod 1009))
    else
      (if i.val < 24 then
      (507:ZMod 1009)
    else
      (319:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (707:ZMod 1009)
    else
      (if i.val < 27 then
      (739:ZMod 1009)
    else
      (75:ZMod 1009)))
    else
      (if i.val < 29 then
      (445:ZMod 1009)
    else
      (if i.val < 30 then
      (310:ZMod 1009)
    else
      (675:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (501:ZMod 1009)
    else
      (if i.val < 33 then
      (636:ZMod 1009)
    else
      (373:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (39:ZMod 1009)
    else
      (574:ZMod 1009))
    else
      (if i.val < 37 then
      (380:ZMod 1009)
    else
      (379:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (834:ZMod 1009)
    else
      (if i.val < 40 then
      (638:ZMod 1009)
    else
      (677:ZMod 1009)))
    else
      (if i.val < 42 then
      (583:ZMod 1009)
    else
      (if i.val < 43 then
      (733:ZMod 1009)
    else
      (479:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (546:ZMod 1009)
    else
      (if i.val < 46 then
      (389:ZMod 1009)
    else
      (968:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (993:ZMod 1009)
    else
      (415:ZMod 1009))
    else
      (if i.val < 50 then
      (190:ZMod 1009)
    else
      (539:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (897:ZMod 1009)
    else
      (if i.val < 53 then
      (369:ZMod 1009)
    else
      (655:ZMod 1009)))
    else
      (if i.val < 55 then
      (542:ZMod 1009)
    else
      (if i.val < 56 then
      (326:ZMod 1009)
    else
      (850:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (73:ZMod 1009)
    else
      (if i.val < 59 then
      (880:ZMod 1009)
    else
      (406:ZMod 1009)))
    else
      (if i.val < 61 then
      (231:ZMod 1009)
    else
      (if i.val < 62 then
      (580:ZMod 1009)
    else
      (1003:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (572:ZMod 1009)
    else
      (if i.val < 65 then
      (836:ZMod 1009)
    else
      (333:ZMod 1009)))
    else
      (if i.val < 67 then
      (636:ZMod 1009)
    else
      (if i.val < 68 then
      (340:ZMod 1009)
    else
      (600:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (499:ZMod 1009)
    else
      (if i.val < 71 then
      (799:ZMod 1009)
    else
      (909:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (129:ZMod 1009)
    else
      (679:ZMod 1009))
    else
      (if i.val < 75 then
      (471:ZMod 1009)
    else
      (392:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (172:ZMod 1009)
    else
      (if i.val < 78 then
      (816:ZMod 1009)
    else
      (507:ZMod 1009)))
    else
      (if i.val < 80 then
      (176:ZMod 1009)
    else
      (if i.val < 81 then
      (636:ZMod 1009)
    else
      (488:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (605:ZMod 1009)
    else
      (if i.val < 84 then
      (330:ZMod 1009)
    else
      (131:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (703:ZMod 1009)
    else
      (6:ZMod 1009))
    else
      (if i.val < 88 then
      (281:ZMod 1009)
    else
      (1:ZMod 1009)))))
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals0 : List ℕ := [819,370,336,630,1004,932,252,980,564,995,838,628,584,35,993,891,665,475,900,59,296,219,792,507,319,707,739,75,445,310,675,501,636,373,39,574,380,379,834,638,677,583,733,479,546,389,968,993,415,190,539,897,369,655,542,326,850,73,880,406,231,580,1003,572,836,333,636,340,600,499,799,909,129,679,471,392,172,816,507,176,636,488,605,330,131,703,6,281,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 102 => (kernel0 k).val) = kerVals0 := by decide +kernel
theorem k0row0 : dotZ (uRowsMod.getD 0 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row1 : dotZ (uRowsMod.getD 1 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row2 : dotZ (uRowsMod.getD 2 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row3 : dotZ (uRowsMod.getD 3 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row4 : dotZ (uRowsMod.getD 4 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row5 : dotZ (uRowsMod.getD 5 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row6 : dotZ (uRowsMod.getD 6 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row7 : dotZ (uRowsMod.getD 7 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row8 : dotZ (uRowsMod.getD 8 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row9 : dotZ (uRowsMod.getD 9 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row10 : dotZ (uRowsMod.getD 10 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row11 : dotZ (uRowsMod.getD 11 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row12 : dotZ (uRowsMod.getD 12 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row13 : dotZ (uRowsMod.getD 13 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row14 : dotZ (uRowsMod.getD 14 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row15 : dotZ (uRowsMod.getD 15 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row16 : dotZ (uRowsMod.getD 16 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row17 : dotZ (uRowsMod.getD 17 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row18 : dotZ (uRowsMod.getD 18 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row19 : dotZ (uRowsMod.getD 19 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row20 : dotZ (uRowsMod.getD 20 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row21 : dotZ (uRowsMod.getD 21 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row22 : dotZ (uRowsMod.getD 22 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row23 : dotZ (uRowsMod.getD 23 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row24 : dotZ (uRowsMod.getD 24 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row25 : dotZ (uRowsMod.getD 25 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row26 : dotZ (uRowsMod.getD 26 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row27 : dotZ (uRowsMod.getD 27 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row28 : dotZ (uRowsMod.getD 28 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row29 : dotZ (uRowsMod.getD 29 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row30 : dotZ (uRowsMod.getD 30 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row31 : dotZ (uRowsMod.getD 31 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row32 : dotZ (uRowsMod.getD 32 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row33 : dotZ (uRowsMod.getD 33 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row34 : dotZ (uRowsMod.getD 34 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row35 : dotZ (uRowsMod.getD 35 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row36 : dotZ (uRowsMod.getD 36 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row37 : dotZ (uRowsMod.getD 37 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row38 : dotZ (uRowsMod.getD 38 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row39 : dotZ (uRowsMod.getD 39 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row40 : dotZ (uRowsMod.getD 40 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row41 : dotZ (uRowsMod.getD 41 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row42 : dotZ (uRowsMod.getD 42 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row43 : dotZ (uRowsMod.getD 43 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row44 : dotZ (uRowsMod.getD 44 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row45 : dotZ (uRowsMod.getD 45 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row46 : dotZ (uRowsMod.getD 46 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row47 : dotZ (uRowsMod.getD 47 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row48 : dotZ (uRowsMod.getD 48 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row49 : dotZ (uRowsMod.getD 49 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row50 : dotZ (uRowsMod.getD 50 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row51 : dotZ (uRowsMod.getD 51 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row52 : dotZ (uRowsMod.getD 52 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row53 : dotZ (uRowsMod.getD 53 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row54 : dotZ (uRowsMod.getD 54 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row55 : dotZ (uRowsMod.getD 55 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row56 : dotZ (uRowsMod.getD 56 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row57 : dotZ (uRowsMod.getD 57 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row58 : dotZ (uRowsMod.getD 58 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row59 : dotZ (uRowsMod.getD 59 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row60 : dotZ (uRowsMod.getD 60 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row61 : dotZ (uRowsMod.getD 61 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row62 : dotZ (uRowsMod.getD 62 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row63 : dotZ (uRowsMod.getD 63 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row64 : dotZ (uRowsMod.getD 64 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row65 : dotZ (uRowsMod.getD 65 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row66 : dotZ (uRowsMod.getD 66 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row67 : dotZ (uRowsMod.getD 67 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row68 : dotZ (uRowsMod.getD 68 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row69 : dotZ (uRowsMod.getD 69 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row70 : dotZ (uRowsMod.getD 70 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row71 : dotZ (uRowsMod.getD 71 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row72 : dotZ (uRowsMod.getD 72 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row73 : dotZ (uRowsMod.getD 73 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row74 : dotZ (uRowsMod.getD 74 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row75 : dotZ (uRowsMod.getD 75 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row76 : dotZ (uRowsMod.getD 76 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row77 : dotZ (uRowsMod.getD 77 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row78 : dotZ (uRowsMod.getD 78 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row79 : dotZ (uRowsMod.getD 79 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row80 : dotZ (uRowsMod.getD 80 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row81 : dotZ (uRowsMod.getD 81 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row82 : dotZ (uRowsMod.getD 82 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row83 : dotZ (uRowsMod.getD 83 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row84 : dotZ (uRowsMod.getD 84 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row85 : dotZ (uRowsMod.getD 85 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row86 : dotZ (uRowsMod.getD 86 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row87 : dotZ (uRowsMod.getD 87 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
  intro i
  fin_cases i
  · exact k0row0
  · exact k0row1
  · exact k0row2
  · exact k0row3
  · exact k0row4
  · exact k0row5
  · exact k0row6
  · exact k0row7
  · exact k0row8
  · exact k0row9
  · exact k0row10
  · exact k0row11
  · exact k0row12
  · exact k0row13
  · exact k0row14
  · exact k0row15
  · exact k0row16
  · exact k0row17
  · exact k0row18
  · exact k0row19
  · exact k0row20
  · exact k0row21
  · exact k0row22
  · exact k0row23
  · exact k0row24
  · exact k0row25
  · exact k0row26
  · exact k0row27
  · exact k0row28
  · exact k0row29
  · exact k0row30
  · exact k0row31
  · exact k0row32
  · exact k0row33
  · exact k0row34
  · exact k0row35
  · exact k0row36
  · exact k0row37
  · exact k0row38
  · exact k0row39
  · exact k0row40
  · exact k0row41
  · exact k0row42
  · exact k0row43
  · exact k0row44
  · exact k0row45
  · exact k0row46
  · exact k0row47
  · exact k0row48
  · exact k0row49
  · exact k0row50
  · exact k0row51
  · exact k0row52
  · exact k0row53
  · exact k0row54
  · exact k0row55
  · exact k0row56
  · exact k0row57
  · exact k0row58
  · exact k0row59
  · exact k0row60
  · exact k0row61
  · exact k0row62
  · exact k0row63
  · exact k0row64
  · exact k0row65
  · exact k0row66
  · exact k0row67
  · exact k0row68
  · exact k0row69
  · exact k0row70
  · exact k0row71
  · exact k0row72
  · exact k0row73
  · exact k0row74
  · exact k0row75
  · exact k0row76
  · exact k0row77
  · exact k0row78
  · exact k0row79
  · exact k0row80
  · exact k0row81
  · exact k0row82
  · exact k0row83
  · exact k0row84
  · exact k0row85
  · exact k0row86
  · exact k0row87

def kernel1 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (743:ZMod 1009)
    else
      (if i.val < 2 then
      (83:ZMod 1009)
    else
      (616:ZMod 1009)))
    else
      (if i.val < 4 then
      (296:ZMod 1009)
    else
      (if i.val < 5 then
      (404:ZMod 1009)
    else
      (37:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (5:ZMod 1009)
    else
      (if i.val < 8 then
      (810:ZMod 1009)
    else
      (404:ZMod 1009)))
    else
      (if i.val < 10 then
      (151:ZMod 1009)
    else
      (if i.val < 11 then
      (263:ZMod 1009)
    else
      (262:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (745:ZMod 1009)
    else
      (if i.val < 14 then
      (38:ZMod 1009)
    else
      (139:ZMod 1009)))
    else
      (if i.val < 16 then
      (346:ZMod 1009)
    else
      (if i.val < 17 then
      (120:ZMod 1009)
    else
      (945:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (857:ZMod 1009)
    else
      (if i.val < 20 then
      (987:ZMod 1009)
    else
      (944:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (372:ZMod 1009)
    else
      (907:ZMod 1009))
    else
      (if i.val < 24 then
      (439:ZMod 1009)
    else
      (86:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (350:ZMod 1009)
    else
      (if i.val < 27 then
      (412:ZMod 1009)
    else
      (296:ZMod 1009)))
    else
      (if i.val < 29 then
      (519:ZMod 1009)
    else
      (if i.val < 30 then
      (1000:ZMod 1009)
    else
      (936:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (509:ZMod 1009)
    else
      (if i.val < 33 then
      (953:ZMod 1009)
    else
      (772:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (748:ZMod 1009)
    else
      (441:ZMod 1009))
    else
      (if i.val < 37 then
      (135:ZMod 1009)
    else
      (498:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (350:ZMod 1009)
    else
      (if i.val < 40 then
      (917:ZMod 1009)
    else
      (864:ZMod 1009)))
    else
      (if i.val < 42 then
      (545:ZMod 1009)
    else
      (if i.val < 43 then
      (219:ZMod 1009)
    else
      (354:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (862:ZMod 1009)
    else
      (if i.val < 46 then
      (752:ZMod 1009)
    else
      (283:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (969:ZMod 1009)
    else
      (604:ZMod 1009))
    else
      (if i.val < 50 then
      (490:ZMod 1009)
    else
      (495:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (222:ZMod 1009)
    else
      (if i.val < 53 then
      (292:ZMod 1009)
    else
      (275:ZMod 1009)))
    else
      (if i.val < 55 then
      (359:ZMod 1009)
    else
      (if i.val < 56 then
      (228:ZMod 1009)
    else
      (712:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (855:ZMod 1009)
    else
      (if i.val < 59 then
      (726:ZMod 1009)
    else
      (719:ZMod 1009)))
    else
      (if i.val < 61 then
      (727:ZMod 1009)
    else
      (if i.val < 62 then
      (360:ZMod 1009)
    else
      (33:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (977:ZMod 1009)
    else
      (if i.val < 65 then
      (805:ZMod 1009)
    else
      (379:ZMod 1009)))
    else
      (if i.val < 67 then
      (999:ZMod 1009)
    else
      (if i.val < 68 then
      (418:ZMod 1009)
    else
      (87:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (961:ZMod 1009)
    else
      (if i.val < 71 then
      (605:ZMod 1009)
    else
      (600:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (88:ZMod 1009)
    else
      (840:ZMod 1009))
    else
      (if i.val < 75 then
      (747:ZMod 1009)
    else
      (663:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (39:ZMod 1009)
    else
      (if i.val < 78 then
      (548:ZMod 1009)
    else
      (177:ZMod 1009)))
    else
      (if i.val < 80 then
      (426:ZMod 1009)
    else
      (if i.val < 81 then
      (530:ZMod 1009)
    else
      (889:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (334:ZMod 1009)
    else
      (if i.val < 84 then
      (265:ZMod 1009)
    else
      (557:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (69:ZMod 1009)
    else
      (544:ZMod 1009))
    else
      (if i.val < 88 then
      (59:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (1:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals1 : List ℕ := [743,83,616,296,404,37,5,810,404,151,263,262,745,38,139,346,120,945,857,987,944,372,907,439,86,350,412,296,519,1000,936,509,953,772,748,441,135,498,350,917,864,545,219,354,862,752,283,969,604,490,495,222,292,275,359,228,712,855,726,719,727,360,33,977,805,379,999,418,87,961,605,600,88,840,747,663,39,548,177,426,530,889,334,265,557,69,544,59,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
theorem kerVals1_eq : List.ofFn (fun k : Fin 102 => (kernel1 k).val) = kerVals1 := by decide +kernel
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
theorem k1row79 : dotZ (uRowsMod.getD 79 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row80 : dotZ (uRowsMod.getD 80 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row81 : dotZ (uRowsMod.getD 81 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row82 : dotZ (uRowsMod.getD 82 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row83 : dotZ (uRowsMod.getD 83 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row84 : dotZ (uRowsMod.getD 84 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row85 : dotZ (uRowsMod.getD 85 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row86 : dotZ (uRowsMod.getD 86 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row87 : dotZ (uRowsMod.getD 87 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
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
  · exact k1row79
  · exact k1row80
  · exact k1row81
  · exact k1row82
  · exact k1row83
  · exact k1row84
  · exact k1row85
  · exact k1row86
  · exact k1row87

def kernel2 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (117:ZMod 1009)
    else
      (if i.val < 2 then
      (526:ZMod 1009)
    else
      (103:ZMod 1009)))
    else
      (if i.val < 4 then
      (43:ZMod 1009)
    else
      (if i.val < 5 then
      (73:ZMod 1009)
    else
      (662:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (517:ZMod 1009)
    else
      (if i.val < 8 then
      (706:ZMod 1009)
    else
      (345:ZMod 1009)))
    else
      (if i.val < 10 then
      (894:ZMod 1009)
    else
      (if i.val < 11 then
      (300:ZMod 1009)
    else
      (758:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (650:ZMod 1009)
    else
      (if i.val < 14 then
      (5:ZMod 1009)
    else
      (687:ZMod 1009)))
    else
      (if i.val < 16 then
      (305:ZMod 1009)
    else
      (if i.val < 17 then
      (141:ZMod 1009)
    else
      (681:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (423:ZMod 1009)
    else
      (if i.val < 20 then
      (614:ZMod 1009)
    else
      (195:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (301:ZMod 1009)
    else
      (402:ZMod 1009))
    else
      (if i.val < 24 then
      (172:ZMod 1009)
    else
      (47:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (873:ZMod 1009)
    else
      (if i.val < 27 then
      (494:ZMod 1009)
    else
      (890:ZMod 1009)))
    else
      (if i.val < 29 then
      (878:ZMod 1009)
    else
      (if i.val < 30 then
      (944:ZMod 1009)
    else
      (487:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (433:ZMod 1009)
    else
      (if i.val < 33 then
      (283:ZMod 1009)
    else
      (479:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (712:ZMod 1009)
    else
      (414:ZMod 1009))
    else
      (if i.val < 37 then
      (356:ZMod 1009)
    else
      (75:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (592:ZMod 1009)
    else
      (if i.val < 40 then
      (1004:ZMod 1009)
    else
      (769:ZMod 1009)))
    else
      (if i.val < 42 then
      (819:ZMod 1009)
    else
      (if i.val < 43 then
      (468:ZMod 1009)
    else
      (977:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (265:ZMod 1009)
    else
      (if i.val < 46 then
      (55:ZMod 1009)
    else
      (649:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (559:ZMod 1009)
    else
      (135:ZMod 1009))
    else
      (if i.val < 50 then
      (836:ZMod 1009)
    else
      (545:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (471:ZMod 1009)
    else
      (if i.val < 53 then
      (193:ZMod 1009)
    else
      (373:ZMod 1009)))
    else
      (if i.val < 55 then
      (36:ZMod 1009)
    else
      (if i.val < 56 then
      (939:ZMod 1009)
    else
      (325:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (825:ZMod 1009)
    else
      (if i.val < 59 then
      (289:ZMod 1009)
    else
      (458:ZMod 1009)))
    else
      (if i.val < 61 then
      (970:ZMod 1009)
    else
      (if i.val < 62 then
      (731:ZMod 1009)
    else
      (329:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (148:ZMod 1009)
    else
      (if i.val < 65 then
      (970:ZMod 1009)
    else
      (879:ZMod 1009)))
    else
      (if i.val < 67 then
      (396:ZMod 1009)
    else
      (if i.val < 68 then
      (650:ZMod 1009)
    else
      (308:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (212:ZMod 1009)
    else
      (if i.val < 71 then
      (970:ZMod 1009)
    else
      (930:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (271:ZMod 1009)
    else
      (108:ZMod 1009))
    else
      (if i.val < 75 then
      (383:ZMod 1009)
    else
      (374:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (605:ZMod 1009)
    else
      (if i.val < 78 then
      (872:ZMod 1009)
    else
      (577:ZMod 1009)))
    else
      (if i.val < 80 then
      (777:ZMod 1009)
    else
      (if i.val < 81 then
      (271:ZMod 1009)
    else
      (689:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (464:ZMod 1009)
    else
      (if i.val < 84 then
      (324:ZMod 1009)
    else
      (658:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (433:ZMod 1009)
    else
      (812:ZMod 1009))
    else
      (if i.val < 88 then
      (994:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (0:ZMod 1009)
    else
      (if i.val < 91 then
      (1:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals2 : List ℕ := [117,526,103,43,73,662,517,706,345,894,300,758,650,5,687,305,141,681,423,614,195,301,402,172,47,873,494,890,878,944,487,433,283,479,712,414,356,75,592,1004,769,819,468,977,265,55,649,559,135,836,545,471,193,373,36,939,325,825,289,458,970,731,329,148,970,879,396,650,308,212,970,930,271,108,383,374,605,872,577,777,271,689,464,324,658,433,812,994,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
theorem kerVals2_eq : List.ofFn (fun k : Fin 102 => (kernel2 k).val) = kerVals2 := by decide +kernel
theorem k2row0 : dotZ (uRowsMod.getD 0 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row1 : dotZ (uRowsMod.getD 1 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row2 : dotZ (uRowsMod.getD 2 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row3 : dotZ (uRowsMod.getD 3 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row4 : dotZ (uRowsMod.getD 4 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row5 : dotZ (uRowsMod.getD 5 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row6 : dotZ (uRowsMod.getD 6 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row7 : dotZ (uRowsMod.getD 7 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row8 : dotZ (uRowsMod.getD 8 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row9 : dotZ (uRowsMod.getD 9 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row10 : dotZ (uRowsMod.getD 10 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row11 : dotZ (uRowsMod.getD 11 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row12 : dotZ (uRowsMod.getD 12 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row13 : dotZ (uRowsMod.getD 13 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row14 : dotZ (uRowsMod.getD 14 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row15 : dotZ (uRowsMod.getD 15 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row16 : dotZ (uRowsMod.getD 16 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row17 : dotZ (uRowsMod.getD 17 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row18 : dotZ (uRowsMod.getD 18 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row19 : dotZ (uRowsMod.getD 19 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row20 : dotZ (uRowsMod.getD 20 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row21 : dotZ (uRowsMod.getD 21 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row22 : dotZ (uRowsMod.getD 22 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row23 : dotZ (uRowsMod.getD 23 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row24 : dotZ (uRowsMod.getD 24 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row25 : dotZ (uRowsMod.getD 25 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row26 : dotZ (uRowsMod.getD 26 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row27 : dotZ (uRowsMod.getD 27 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row28 : dotZ (uRowsMod.getD 28 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row29 : dotZ (uRowsMod.getD 29 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row30 : dotZ (uRowsMod.getD 30 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row31 : dotZ (uRowsMod.getD 31 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row32 : dotZ (uRowsMod.getD 32 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row33 : dotZ (uRowsMod.getD 33 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row34 : dotZ (uRowsMod.getD 34 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row35 : dotZ (uRowsMod.getD 35 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row36 : dotZ (uRowsMod.getD 36 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row37 : dotZ (uRowsMod.getD 37 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row38 : dotZ (uRowsMod.getD 38 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row39 : dotZ (uRowsMod.getD 39 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row40 : dotZ (uRowsMod.getD 40 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row41 : dotZ (uRowsMod.getD 41 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row42 : dotZ (uRowsMod.getD 42 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row43 : dotZ (uRowsMod.getD 43 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row44 : dotZ (uRowsMod.getD 44 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row45 : dotZ (uRowsMod.getD 45 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row46 : dotZ (uRowsMod.getD 46 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row47 : dotZ (uRowsMod.getD 47 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row48 : dotZ (uRowsMod.getD 48 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row49 : dotZ (uRowsMod.getD 49 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row50 : dotZ (uRowsMod.getD 50 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row51 : dotZ (uRowsMod.getD 51 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row52 : dotZ (uRowsMod.getD 52 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row53 : dotZ (uRowsMod.getD 53 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row54 : dotZ (uRowsMod.getD 54 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row55 : dotZ (uRowsMod.getD 55 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row56 : dotZ (uRowsMod.getD 56 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row57 : dotZ (uRowsMod.getD 57 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row58 : dotZ (uRowsMod.getD 58 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row59 : dotZ (uRowsMod.getD 59 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row60 : dotZ (uRowsMod.getD 60 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row61 : dotZ (uRowsMod.getD 61 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row62 : dotZ (uRowsMod.getD 62 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row63 : dotZ (uRowsMod.getD 63 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row64 : dotZ (uRowsMod.getD 64 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row65 : dotZ (uRowsMod.getD 65 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row66 : dotZ (uRowsMod.getD 66 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row67 : dotZ (uRowsMod.getD 67 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row68 : dotZ (uRowsMod.getD 68 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row69 : dotZ (uRowsMod.getD 69 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row70 : dotZ (uRowsMod.getD 70 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row71 : dotZ (uRowsMod.getD 71 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row72 : dotZ (uRowsMod.getD 72 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row73 : dotZ (uRowsMod.getD 73 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row74 : dotZ (uRowsMod.getD 74 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row75 : dotZ (uRowsMod.getD 75 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row76 : dotZ (uRowsMod.getD 76 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row77 : dotZ (uRowsMod.getD 77 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row78 : dotZ (uRowsMod.getD 78 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row79 : dotZ (uRowsMod.getD 79 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row80 : dotZ (uRowsMod.getD 80 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row81 : dotZ (uRowsMod.getD 81 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row82 : dotZ (uRowsMod.getD 82 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row83 : dotZ (uRowsMod.getD 83 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row84 : dotZ (uRowsMod.getD 84 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row85 : dotZ (uRowsMod.getD 85 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row86 : dotZ (uRowsMod.getD 86 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row87 : dotZ (uRowsMod.getD 87 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
  intro i
  fin_cases i
  · exact k2row0
  · exact k2row1
  · exact k2row2
  · exact k2row3
  · exact k2row4
  · exact k2row5
  · exact k2row6
  · exact k2row7
  · exact k2row8
  · exact k2row9
  · exact k2row10
  · exact k2row11
  · exact k2row12
  · exact k2row13
  · exact k2row14
  · exact k2row15
  · exact k2row16
  · exact k2row17
  · exact k2row18
  · exact k2row19
  · exact k2row20
  · exact k2row21
  · exact k2row22
  · exact k2row23
  · exact k2row24
  · exact k2row25
  · exact k2row26
  · exact k2row27
  · exact k2row28
  · exact k2row29
  · exact k2row30
  · exact k2row31
  · exact k2row32
  · exact k2row33
  · exact k2row34
  · exact k2row35
  · exact k2row36
  · exact k2row37
  · exact k2row38
  · exact k2row39
  · exact k2row40
  · exact k2row41
  · exact k2row42
  · exact k2row43
  · exact k2row44
  · exact k2row45
  · exact k2row46
  · exact k2row47
  · exact k2row48
  · exact k2row49
  · exact k2row50
  · exact k2row51
  · exact k2row52
  · exact k2row53
  · exact k2row54
  · exact k2row55
  · exact k2row56
  · exact k2row57
  · exact k2row58
  · exact k2row59
  · exact k2row60
  · exact k2row61
  · exact k2row62
  · exact k2row63
  · exact k2row64
  · exact k2row65
  · exact k2row66
  · exact k2row67
  · exact k2row68
  · exact k2row69
  · exact k2row70
  · exact k2row71
  · exact k2row72
  · exact k2row73
  · exact k2row74
  · exact k2row75
  · exact k2row76
  · exact k2row77
  · exact k2row78
  · exact k2row79
  · exact k2row80
  · exact k2row81
  · exact k2row82
  · exact k2row83
  · exact k2row84
  · exact k2row85
  · exact k2row86
  · exact k2row87

def kernel3 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (86:ZMod 1009)
    else
      (if i.val < 2 then
      (130:ZMod 1009)
    else
      (136:ZMod 1009)))
    else
      (if i.val < 4 then
      (586:ZMod 1009)
    else
      (if i.val < 5 then
      (356:ZMod 1009)
    else
      (341:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (311:ZMod 1009)
    else
      (if i.val < 8 then
      (797:ZMod 1009)
    else
      (298:ZMod 1009)))
    else
      (if i.val < 10 then
      (779:ZMod 1009)
    else
      (if i.val < 11 then
      (777:ZMod 1009)
    else
      (173:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (973:ZMod 1009)
    else
      (if i.val < 14 then
      (282:ZMod 1009)
    else
      (146:ZMod 1009)))
    else
      (if i.val < 16 then
      (466:ZMod 1009)
    else
      (if i.val < 17 then
      (912:ZMod 1009)
    else
      (545:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (469:ZMod 1009)
    else
      (if i.val < 20 then
      (260:ZMod 1009)
    else
      (407:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (858:ZMod 1009)
    else
      (693:ZMod 1009))
    else
      (if i.val < 24 then
      (269:ZMod 1009)
    else
      (100:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (513:ZMod 1009)
    else
      (if i.val < 27 then
      (982:ZMod 1009)
    else
      (687:ZMod 1009)))
    else
      (if i.val < 29 then
      (738:ZMod 1009)
    else
      (if i.val < 30 then
      (537:ZMod 1009)
    else
      (606:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (554:ZMod 1009)
    else
      (if i.val < 33 then
      (216:ZMod 1009)
    else
      (208:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (95:ZMod 1009)
    else
      (482:ZMod 1009))
    else
      (if i.val < 37 then
      (544:ZMod 1009)
    else
      (396:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (815:ZMod 1009)
    else
      (if i.val < 40 then
      (731:ZMod 1009)
    else
      (823:ZMod 1009)))
    else
      (if i.val < 42 then
      (796:ZMod 1009)
    else
      (if i.val < 43 then
      (263:ZMod 1009)
    else
      (823:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (117:ZMod 1009)
    else
      (if i.val < 46 then
      (291:ZMod 1009)
    else
      (584:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (506:ZMod 1009)
    else
      (8:ZMod 1009))
    else
      (if i.val < 50 then
      (422:ZMod 1009)
    else
      (532:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (282:ZMod 1009)
    else
      (if i.val < 53 then
      (137:ZMod 1009)
    else
      (458:ZMod 1009)))
    else
      (if i.val < 55 then
      (243:ZMod 1009)
    else
      (if i.val < 56 then
      (349:ZMod 1009)
    else
      (570:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (996:ZMod 1009)
    else
      (if i.val < 59 then
      (276:ZMod 1009)
    else
      (413:ZMod 1009)))
    else
      (if i.val < 61 then
      (76:ZMod 1009)
    else
      (if i.val < 62 then
      (692:ZMod 1009)
    else
      (409:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (196:ZMod 1009)
    else
      (if i.val < 65 then
      (803:ZMod 1009)
    else
      (14:ZMod 1009)))
    else
      (if i.val < 67 then
      (489:ZMod 1009)
    else
      (if i.val < 68 then
      (717:ZMod 1009)
    else
      (868:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (358:ZMod 1009)
    else
      (if i.val < 71 then
      (970:ZMod 1009)
    else
      (502:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (718:ZMod 1009)
    else
      (597:ZMod 1009))
    else
      (if i.val < 75 then
      (492:ZMod 1009)
    else
      (752:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (655:ZMod 1009)
    else
      (if i.val < 78 then
      (203:ZMod 1009)
    else
      (427:ZMod 1009)))
    else
      (if i.val < 80 then
      (563:ZMod 1009)
    else
      (if i.val < 81 then
      (951:ZMod 1009)
    else
      (534:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (541:ZMod 1009)
    else
      (if i.val < 84 then
      (635:ZMod 1009)
    else
      (935:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (931:ZMod 1009)
    else
      (129:ZMod 1009))
    else
      (if i.val < 88 then
      (414:ZMod 1009)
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
      (1:ZMod 1009)))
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals3 : List ℕ := [86,130,136,586,356,341,311,797,298,779,777,173,973,282,146,466,912,545,469,260,407,858,693,269,100,513,982,687,738,537,606,554,216,208,95,482,544,396,815,731,823,796,263,823,117,291,584,506,8,422,532,282,137,458,243,349,570,996,276,413,76,692,409,196,803,14,489,717,868,358,970,502,718,597,492,752,655,203,427,563,951,534,541,635,935,931,129,414,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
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
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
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
end
end Conjectures.Erdos.P931.IntegerK19L3D8
