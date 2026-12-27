module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard28Kernel0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel4 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (469:ZMod 1009)
    else
      (if i.val < 2 then
      (14:ZMod 1009)
    else
      (688:ZMod 1009)))
    else
      (if i.val < 4 then
      (73:ZMod 1009)
    else
      (if i.val < 5 then
      (610:ZMod 1009)
    else
      (633:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (206:ZMod 1009)
    else
      (if i.val < 8 then
      (102:ZMod 1009)
    else
      (990:ZMod 1009)))
    else
      (if i.val < 10 then
      (89:ZMod 1009)
    else
      (if i.val < 11 then
      (796:ZMod 1009)
    else
      (744:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (238:ZMod 1009)
    else
      (if i.val < 14 then
      (690:ZMod 1009)
    else
      (739:ZMod 1009)))
    else
      (if i.val < 16 then
      (898:ZMod 1009)
    else
      (if i.val < 17 then
      (466:ZMod 1009)
    else
      (628:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (220:ZMod 1009)
    else
      (if i.val < 20 then
      (574:ZMod 1009)
    else
      (474:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (698:ZMod 1009)
    else
      (764:ZMod 1009))
    else
      (if i.val < 24 then
      (68:ZMod 1009)
    else
      (521:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (374:ZMod 1009)
    else
      (if i.val < 27 then
      (773:ZMod 1009)
    else
      (491:ZMod 1009)))
    else
      (if i.val < 29 then
      (262:ZMod 1009)
    else
      (if i.val < 30 then
      (548:ZMod 1009)
    else
      (916:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (446:ZMod 1009)
    else
      (if i.val < 33 then
      (449:ZMod 1009)
    else
      (135:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (68:ZMod 1009)
    else
      (709:ZMod 1009))
    else
      (if i.val < 37 then
      (104:ZMod 1009)
    else
      (649:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (850:ZMod 1009)
    else
      (if i.val < 40 then
      (763:ZMod 1009)
    else
      (801:ZMod 1009)))
    else
      (if i.val < 42 then
      (703:ZMod 1009)
    else
      (if i.val < 43 then
      (437:ZMod 1009)
    else
      (982:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (127:ZMod 1009)
    else
      (if i.val < 46 then
      (165:ZMod 1009)
    else
      (832:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (162:ZMod 1009)
    else
      (891:ZMod 1009))
    else
      (if i.val < 50 then
      (518:ZMod 1009)
    else
      (633:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (11:ZMod 1009)
    else
      (if i.val < 53 then
      (443:ZMod 1009)
    else
      (836:ZMod 1009)))
    else
      (if i.val < 55 then
      (318:ZMod 1009)
    else
      (if i.val < 56 then
      (994:ZMod 1009)
    else
      (948:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (404:ZMod 1009)
    else
      (if i.val < 59 then
      (667:ZMod 1009)
    else
      (764:ZMod 1009)))
    else
      (if i.val < 61 then
      (391:ZMod 1009)
    else
      (if i.val < 62 then
      (680:ZMod 1009)
    else
      (921:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (423:ZMod 1009)
    else
      (if i.val < 65 then
      (834:ZMod 1009)
    else
      (301:ZMod 1009)))
    else
      (if i.val < 67 then
      (67:ZMod 1009)
    else
      (if i.val < 68 then
      (530:ZMod 1009)
    else
      (91:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (136:ZMod 1009)
    else
      (if i.val < 71 then
      (853:ZMod 1009)
    else
      (395:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (391:ZMod 1009)
    else
      (94:ZMod 1009))
    else
      (if i.val < 75 then
      (993:ZMod 1009)
    else
      (76:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (64:ZMod 1009)
    else
      (if i.val < 78 then
      (538:ZMod 1009)
    else
      (422:ZMod 1009)))
    else
      (if i.val < 80 then
      (509:ZMod 1009)
    else
      (if i.val < 81 then
      (618:ZMod 1009)
    else
      (312:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (224:ZMod 1009)
    else
      (if i.val < 84 then
      (124:ZMod 1009)
    else
      (465:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (157:ZMod 1009)
    else
      (348:ZMod 1009))
    else
      (if i.val < 88 then
      (1001:ZMod 1009)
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
      (1:ZMod 1009)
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
def kerVals4 : List ℕ := [469,14,688,73,610,633,206,102,990,89,796,744,238,690,739,898,466,628,220,574,474,698,764,68,521,374,773,491,262,548,916,446,449,135,68,709,104,649,850,763,801,703,437,982,127,165,832,162,891,518,633,11,443,836,318,994,948,404,667,764,391,680,921,423,834,301,67,530,91,136,853,395,391,94,993,76,64,538,422,509,618,312,224,124,465,157,348,1001,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
theorem kerVals4_eq : List.ofFn (fun k : Fin 102 => (kernel4 k).val) = kerVals4 := by decide +kernel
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
theorem k4row79 : dotZ (uRowsMod.getD 79 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row80 : dotZ (uRowsMod.getD 80 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row81 : dotZ (uRowsMod.getD 81 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row82 : dotZ (uRowsMod.getD 82 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row83 : dotZ (uRowsMod.getD 83 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row84 : dotZ (uRowsMod.getD 84 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row85 : dotZ (uRowsMod.getD 85 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row86 : dotZ (uRowsMod.getD 86 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row87 : dotZ (uRowsMod.getD 87 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel4 uRowsMod kerVals4 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals4_eq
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
  · exact k4row79
  · exact k4row80
  · exact k4row81
  · exact k4row82
  · exact k4row83
  · exact k4row84
  · exact k4row85
  · exact k4row86
  · exact k4row87

def kernel5 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (815:ZMod 1009)
    else
      (if i.val < 2 then
      (135:ZMod 1009)
    else
      (668:ZMod 1009)))
    else
      (if i.val < 4 then
      (964:ZMod 1009)
    else
      (if i.val < 5 then
      (423:ZMod 1009)
    else
      (630:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (30:ZMod 1009)
    else
      (if i.val < 8 then
      (166:ZMod 1009)
    else
      (759:ZMod 1009)))
    else
      (if i.val < 10 then
      (940:ZMod 1009)
    else
      (if i.val < 11 then
      (43:ZMod 1009)
    else
      (134:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (307:ZMod 1009)
    else
      (if i.val < 14 then
      (771:ZMod 1009)
    else
      (191:ZMod 1009)))
    else
      (if i.val < 16 then
      (352:ZMod 1009)
    else
      (if i.val < 17 then
      (1005:ZMod 1009)
    else
      (428:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (281:ZMod 1009)
    else
      (if i.val < 20 then
      (280:ZMod 1009)
    else
      (531:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (820:ZMod 1009)
    else
      (267:ZMod 1009))
    else
      (if i.val < 24 then
      (462:ZMod 1009)
    else
      (697:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (606:ZMod 1009)
    else
      (if i.val < 27 then
      (341:ZMod 1009)
    else
      (810:ZMod 1009)))
    else
      (if i.val < 29 then
      (535:ZMod 1009)
    else
      (if i.val < 30 then
      (987:ZMod 1009)
    else
      (530:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (274:ZMod 1009)
    else
      (if i.val < 33 then
      (288:ZMod 1009)
    else
      (213:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (434:ZMod 1009)
    else
      (224:ZMod 1009))
    else
      (if i.val < 37 then
      (862:ZMod 1009)
    else
      (162:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (301:ZMod 1009)
    else
      (if i.val < 40 then
      (384:ZMod 1009)
    else
      (75:ZMod 1009)))
    else
      (if i.val < 42 then
      (286:ZMod 1009)
    else
      (if i.val < 43 then
      (228:ZMod 1009)
    else
      (1000:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (902:ZMod 1009)
    else
      (if i.val < 46 then
      (726:ZMod 1009)
    else
      (207:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (767:ZMod 1009)
    else
      (343:ZMod 1009))
    else
      (if i.val < 50 then
      (674:ZMod 1009)
    else
      (35:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (432:ZMod 1009)
    else
      (if i.val < 53 then
      (532:ZMod 1009)
    else
      (1005:ZMod 1009)))
    else
      (if i.val < 55 then
      (691:ZMod 1009)
    else
      (if i.val < 56 then
      (445:ZMod 1009)
    else
      (81:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (504:ZMod 1009)
    else
      (if i.val < 59 then
      (633:ZMod 1009)
    else
      (287:ZMod 1009)))
    else
      (if i.val < 61 then
      (204:ZMod 1009)
    else
      (if i.val < 62 then
      (190:ZMod 1009)
    else
      (203:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (32:ZMod 1009)
    else
      (if i.val < 65 then
      (175:ZMod 1009)
    else
      (26:ZMod 1009)))
    else
      (if i.val < 67 then
      (535:ZMod 1009)
    else
      (if i.val < 68 then
      (839:ZMod 1009)
    else
      (663:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (284:ZMod 1009)
    else
      (if i.val < 71 then
      (709:ZMod 1009)
    else
      (552:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (922:ZMod 1009)
    else
      (279:ZMod 1009))
    else
      (if i.val < 75 then
      (848:ZMod 1009)
    else
      (889:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (165:ZMod 1009)
    else
      (if i.val < 78 then
      (833:ZMod 1009)
    else
      (385:ZMod 1009)))
    else
      (if i.val < 80 then
      (226:ZMod 1009)
    else
      (if i.val < 81 then
      (307:ZMod 1009)
    else
      (667:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (667:ZMod 1009)
    else
      (if i.val < 84 then
      (703:ZMod 1009)
    else
      (173:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (207:ZMod 1009)
    else
      (179:ZMod 1009))
    else
      (if i.val < 88 then
      (701:ZMod 1009)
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
      (1:ZMod 1009)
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
def kerVals5 : List ℕ := [815,135,668,964,423,630,30,166,759,940,43,134,307,771,191,352,1005,428,281,280,531,820,267,462,697,606,341,810,535,987,530,274,288,213,434,224,862,162,301,384,75,286,228,1000,902,726,207,767,343,674,35,432,532,1005,691,445,81,504,633,287,204,190,203,32,175,26,535,839,663,284,709,552,922,279,848,889,165,833,385,226,307,667,667,703,173,207,179,701,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
theorem kerVals5_eq : List.ofFn (fun k : Fin 102 => (kernel5 k).val) = kerVals5 := by decide +kernel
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
theorem k5row72 : dotZ (uRowsMod.getD 72 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row73 : dotZ (uRowsMod.getD 73 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row74 : dotZ (uRowsMod.getD 74 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row75 : dotZ (uRowsMod.getD 75 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row76 : dotZ (uRowsMod.getD 76 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row77 : dotZ (uRowsMod.getD 77 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row78 : dotZ (uRowsMod.getD 78 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row79 : dotZ (uRowsMod.getD 79 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row80 : dotZ (uRowsMod.getD 80 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row81 : dotZ (uRowsMod.getD 81 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row82 : dotZ (uRowsMod.getD 82 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row83 : dotZ (uRowsMod.getD 83 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row84 : dotZ (uRowsMod.getD 84 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row85 : dotZ (uRowsMod.getD 85 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row86 : dotZ (uRowsMod.getD 86 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row87 : dotZ (uRowsMod.getD 87 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel5 uRowsMod kerVals5 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals5_eq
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
  · exact k5row72
  · exact k5row73
  · exact k5row74
  · exact k5row75
  · exact k5row76
  · exact k5row77
  · exact k5row78
  · exact k5row79
  · exact k5row80
  · exact k5row81
  · exact k5row82
  · exact k5row83
  · exact k5row84
  · exact k5row85
  · exact k5row86
  · exact k5row87

def kernel6 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (766:ZMod 1009)
    else
      (if i.val < 2 then
      (111:ZMod 1009)
    else
      (479:ZMod 1009)))
    else
      (if i.val < 4 then
      (500:ZMod 1009)
    else
      (if i.val < 5 then
      (85:ZMod 1009)
    else
      (468:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (182:ZMod 1009)
    else
      (if i.val < 8 then
      (837:ZMod 1009)
    else
      (75:ZMod 1009)))
    else
      (if i.val < 10 then
      (374:ZMod 1009)
    else
      (if i.val < 11 then
      (429:ZMod 1009)
    else
      (595:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (592:ZMod 1009)
    else
      (if i.val < 14 then
      (90:ZMod 1009)
    else
      (625:ZMod 1009)))
    else
      (if i.val < 16 then
      (888:ZMod 1009)
    else
      (if i.val < 17 then
      (496:ZMod 1009)
    else
      (236:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (219:ZMod 1009)
    else
      (if i.val < 20 then
      (826:ZMod 1009)
    else
      (187:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (16:ZMod 1009)
    else
      (142:ZMod 1009))
    else
      (if i.val < 24 then
      (314:ZMod 1009)
    else
      (615:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (971:ZMod 1009)
    else
      (if i.val < 27 then
      (742:ZMod 1009)
    else
      (633:ZMod 1009)))
    else
      (if i.val < 29 then
      (717:ZMod 1009)
    else
      (if i.val < 30 then
      (255:ZMod 1009)
    else
      (76:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (115:ZMod 1009)
    else
      (if i.val < 33 then
      (990:ZMod 1009)
    else
      (304:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (403:ZMod 1009)
    else
      (225:ZMod 1009))
    else
      (if i.val < 37 then
      (945:ZMod 1009)
    else
      (969:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (472:ZMod 1009)
    else
      (if i.val < 40 then
      (652:ZMod 1009)
    else
      (761:ZMod 1009)))
    else
      (if i.val < 42 then
      (612:ZMod 1009)
    else
      (if i.val < 43 then
      (348:ZMod 1009)
    else
      (115:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (157:ZMod 1009)
    else
      (if i.val < 46 then
      (506:ZMod 1009)
    else
      (486:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (692:ZMod 1009)
    else
      (319:ZMod 1009))
    else
      (if i.val < 50 then
      (882:ZMod 1009)
    else
      (70:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (451:ZMod 1009)
    else
      (if i.val < 53 then
      (390:ZMod 1009)
    else
      (698:ZMod 1009)))
    else
      (if i.val < 55 then
      (419:ZMod 1009)
    else
      (if i.val < 56 then
      (856:ZMod 1009)
    else
      (754:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (579:ZMod 1009)
    else
      (if i.val < 59 then
      (155:ZMod 1009)
    else
      (702:ZMod 1009)))
    else
      (if i.val < 61 then
      (630:ZMod 1009)
    else
      (if i.val < 62 then
      (620:ZMod 1009)
    else
      (93:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (347:ZMod 1009)
    else
      (if i.val < 65 then
      (925:ZMod 1009)
    else
      (185:ZMod 1009)))
    else
      (if i.val < 67 then
      (671:ZMod 1009)
    else
      (if i.val < 68 then
      (790:ZMod 1009)
    else
      (519:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (112:ZMod 1009)
    else
      (if i.val < 71 then
      (302:ZMod 1009)
    else
      (533:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (723:ZMod 1009)
    else
      (77:ZMod 1009))
    else
      (if i.val < 75 then
      (771:ZMod 1009)
    else
      (641:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (836:ZMod 1009)
    else
      (if i.val < 78 then
      (623:ZMod 1009)
    else
      (207:ZMod 1009)))
    else
      (if i.val < 80 then
      (540:ZMod 1009)
    else
      (if i.val < 81 then
      (86:ZMod 1009)
    else
      (141:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (574:ZMod 1009)
    else
      (if i.val < 84 then
      (717:ZMod 1009)
    else
      (686:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (792:ZMod 1009)
    else
      (234:ZMod 1009))
    else
      (if i.val < 88 then
      (381:ZMod 1009)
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
      (1:ZMod 1009))))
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
def kerVals6 : List ℕ := [766,111,479,500,85,468,182,837,75,374,429,595,592,90,625,888,496,236,219,826,187,16,142,314,615,971,742,633,717,255,76,115,990,304,403,225,945,969,472,652,761,612,348,115,157,506,486,692,319,882,70,451,390,698,419,856,754,579,155,702,630,620,93,347,925,185,671,790,519,112,302,533,723,77,771,641,836,623,207,540,86,141,574,717,686,792,234,381,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
theorem kerVals6_eq : List.ofFn (fun k : Fin 102 => (kernel6 k).val) = kerVals6 := by decide +kernel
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
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel6 uRowsMod kerVals6 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals6_eq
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

def kernel7 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (866:ZMod 1009)
    else
      (if i.val < 2 then
      (960:ZMod 1009)
    else
      (689:ZMod 1009)))
    else
      (if i.val < 4 then
      (64:ZMod 1009)
    else
      (if i.val < 5 then
      (196:ZMod 1009)
    else
      (7:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (259:ZMod 1009)
    else
      (if i.val < 8 then
      (805:ZMod 1009)
    else
      (436:ZMod 1009)))
    else
      (if i.val < 10 then
      (115:ZMod 1009)
    else
      (if i.val < 11 then
      (603:ZMod 1009)
    else
      (487:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (365:ZMod 1009)
    else
      (if i.val < 14 then
      (192:ZMod 1009)
    else
      (341:ZMod 1009)))
    else
      (if i.val < 16 then
      (864:ZMod 1009)
    else
      (if i.val < 17 then
      (103:ZMod 1009)
    else
      (351:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (867:ZMod 1009)
    else
      (if i.val < 20 then
      (724:ZMod 1009)
    else
      (337:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (225:ZMod 1009)
    else
      (150:ZMod 1009))
    else
      (if i.val < 24 then
      (383:ZMod 1009)
    else
      (954:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (527:ZMod 1009)
    else
      (if i.val < 27 then
      (134:ZMod 1009)
    else
      (96:ZMod 1009)))
    else
      (if i.val < 29 then
      (109:ZMod 1009)
    else
      (if i.val < 30 then
      (487:ZMod 1009)
    else
      (324:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (193:ZMod 1009)
    else
      (if i.val < 33 then
      (454:ZMod 1009)
    else
      (223:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (791:ZMod 1009)
    else
      (933:ZMod 1009))
    else
      (if i.val < 37 then
      (632:ZMod 1009)
    else
      (758:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (693:ZMod 1009)
    else
      (if i.val < 40 then
      (655:ZMod 1009)
    else
      (972:ZMod 1009)))
    else
      (if i.val < 42 then
      (332:ZMod 1009)
    else
      (if i.val < 43 then
      (865:ZMod 1009)
    else
      (717:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (625:ZMod 1009)
    else
      (if i.val < 46 then
      (124:ZMod 1009)
    else
      (767:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (600:ZMod 1009)
    else
      (691:ZMod 1009))
    else
      (if i.val < 50 then
      (548:ZMod 1009)
    else
      (422:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (435:ZMod 1009)
    else
      (if i.val < 53 then
      (866:ZMod 1009)
    else
      (246:ZMod 1009)))
    else
      (if i.val < 55 then
      (895:ZMod 1009)
    else
      (if i.val < 56 then
      (312:ZMod 1009)
    else
      (960:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (533:ZMod 1009)
    else
      (if i.val < 59 then
      (325:ZMod 1009)
    else
      (433:ZMod 1009)))
    else
      (if i.val < 61 then
      (296:ZMod 1009)
    else
      (if i.val < 62 then
      (253:ZMod 1009)
    else
      (249:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (207:ZMod 1009)
    else
      (if i.val < 65 then
      (395:ZMod 1009)
    else
      (604:ZMod 1009)))
    else
      (if i.val < 67 then
      (805:ZMod 1009)
    else
      (if i.val < 68 then
      (686:ZMod 1009)
    else
      (298:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (248:ZMod 1009)
    else
      (if i.val < 71 then
      (508:ZMod 1009)
    else
      (788:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (96:ZMod 1009)
    else
      (676:ZMod 1009))
    else
      (if i.val < 75 then
      (630:ZMod 1009)
    else
      (224:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (2:ZMod 1009)
    else
      (if i.val < 78 then
      (389:ZMod 1009)
    else
      (984:ZMod 1009)))
    else
      (if i.val < 80 then
      (802:ZMod 1009)
    else
      (if i.val < 81 then
      (867:ZMod 1009)
    else
      (984:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (842:ZMod 1009)
    else
      (if i.val < 84 then
      (455:ZMod 1009)
    else
      (191:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (591:ZMod 1009)
    else
      (36:ZMod 1009))
    else
      (if i.val < 88 then
      (892:ZMod 1009)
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
      (1:ZMod 1009)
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
def kerVals7 : List ℕ := [866,960,689,64,196,7,259,805,436,115,603,487,365,192,341,864,103,351,867,724,337,225,150,383,954,527,134,96,109,487,324,193,454,223,791,933,632,758,693,655,972,332,865,717,625,124,767,600,691,548,422,435,866,246,895,312,960,533,325,433,296,253,249,207,395,604,805,686,298,248,508,788,96,676,630,224,2,389,984,802,867,984,842,455,191,591,36,892,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
theorem kerVals7_eq : List.ofFn (fun k : Fin 102 => (kernel7 k).val) = kerVals7 := by decide +kernel
theorem k7row0 : dotZ (uRowsMod.getD 0 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row1 : dotZ (uRowsMod.getD 1 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row2 : dotZ (uRowsMod.getD 2 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row3 : dotZ (uRowsMod.getD 3 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row4 : dotZ (uRowsMod.getD 4 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row5 : dotZ (uRowsMod.getD 5 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row6 : dotZ (uRowsMod.getD 6 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row7 : dotZ (uRowsMod.getD 7 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row8 : dotZ (uRowsMod.getD 8 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row9 : dotZ (uRowsMod.getD 9 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row10 : dotZ (uRowsMod.getD 10 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row11 : dotZ (uRowsMod.getD 11 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row12 : dotZ (uRowsMod.getD 12 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row13 : dotZ (uRowsMod.getD 13 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row14 : dotZ (uRowsMod.getD 14 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row15 : dotZ (uRowsMod.getD 15 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row16 : dotZ (uRowsMod.getD 16 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row17 : dotZ (uRowsMod.getD 17 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row18 : dotZ (uRowsMod.getD 18 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row19 : dotZ (uRowsMod.getD 19 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row20 : dotZ (uRowsMod.getD 20 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row21 : dotZ (uRowsMod.getD 21 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row22 : dotZ (uRowsMod.getD 22 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row23 : dotZ (uRowsMod.getD 23 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row24 : dotZ (uRowsMod.getD 24 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row25 : dotZ (uRowsMod.getD 25 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row26 : dotZ (uRowsMod.getD 26 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row27 : dotZ (uRowsMod.getD 27 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row28 : dotZ (uRowsMod.getD 28 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row29 : dotZ (uRowsMod.getD 29 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row30 : dotZ (uRowsMod.getD 30 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row31 : dotZ (uRowsMod.getD 31 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row32 : dotZ (uRowsMod.getD 32 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row33 : dotZ (uRowsMod.getD 33 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row34 : dotZ (uRowsMod.getD 34 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row35 : dotZ (uRowsMod.getD 35 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row36 : dotZ (uRowsMod.getD 36 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row37 : dotZ (uRowsMod.getD 37 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row38 : dotZ (uRowsMod.getD 38 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row39 : dotZ (uRowsMod.getD 39 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row40 : dotZ (uRowsMod.getD 40 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row41 : dotZ (uRowsMod.getD 41 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row42 : dotZ (uRowsMod.getD 42 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row43 : dotZ (uRowsMod.getD 43 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row44 : dotZ (uRowsMod.getD 44 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row45 : dotZ (uRowsMod.getD 45 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row46 : dotZ (uRowsMod.getD 46 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row47 : dotZ (uRowsMod.getD 47 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row48 : dotZ (uRowsMod.getD 48 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row49 : dotZ (uRowsMod.getD 49 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row50 : dotZ (uRowsMod.getD 50 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row51 : dotZ (uRowsMod.getD 51 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row52 : dotZ (uRowsMod.getD 52 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row53 : dotZ (uRowsMod.getD 53 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row54 : dotZ (uRowsMod.getD 54 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row55 : dotZ (uRowsMod.getD 55 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row56 : dotZ (uRowsMod.getD 56 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row57 : dotZ (uRowsMod.getD 57 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row58 : dotZ (uRowsMod.getD 58 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row59 : dotZ (uRowsMod.getD 59 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row60 : dotZ (uRowsMod.getD 60 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row61 : dotZ (uRowsMod.getD 61 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row62 : dotZ (uRowsMod.getD 62 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row63 : dotZ (uRowsMod.getD 63 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row64 : dotZ (uRowsMod.getD 64 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row65 : dotZ (uRowsMod.getD 65 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row66 : dotZ (uRowsMod.getD 66 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row67 : dotZ (uRowsMod.getD 67 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row68 : dotZ (uRowsMod.getD 68 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row69 : dotZ (uRowsMod.getD 69 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row70 : dotZ (uRowsMod.getD 70 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row71 : dotZ (uRowsMod.getD 71 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row72 : dotZ (uRowsMod.getD 72 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row73 : dotZ (uRowsMod.getD 73 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row74 : dotZ (uRowsMod.getD 74 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row75 : dotZ (uRowsMod.getD 75 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row76 : dotZ (uRowsMod.getD 76 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row77 : dotZ (uRowsMod.getD 77 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row78 : dotZ (uRowsMod.getD 78 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row79 : dotZ (uRowsMod.getD 79 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row80 : dotZ (uRowsMod.getD 80 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row81 : dotZ (uRowsMod.getD 81 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row82 : dotZ (uRowsMod.getD 82 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row83 : dotZ (uRowsMod.getD 83 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row84 : dotZ (uRowsMod.getD 84 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row85 : dotZ (uRowsMod.getD 85 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row86 : dotZ (uRowsMod.getD 86 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row87 : dotZ (uRowsMod.getD 87 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 88) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 88) (N := 102) _ kernel7 uRowsMod kerVals7 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals7_eq
  intro i
  fin_cases i
  · exact k7row0
  · exact k7row1
  · exact k7row2
  · exact k7row3
  · exact k7row4
  · exact k7row5
  · exact k7row6
  · exact k7row7
  · exact k7row8
  · exact k7row9
  · exact k7row10
  · exact k7row11
  · exact k7row12
  · exact k7row13
  · exact k7row14
  · exact k7row15
  · exact k7row16
  · exact k7row17
  · exact k7row18
  · exact k7row19
  · exact k7row20
  · exact k7row21
  · exact k7row22
  · exact k7row23
  · exact k7row24
  · exact k7row25
  · exact k7row26
  · exact k7row27
  · exact k7row28
  · exact k7row29
  · exact k7row30
  · exact k7row31
  · exact k7row32
  · exact k7row33
  · exact k7row34
  · exact k7row35
  · exact k7row36
  · exact k7row37
  · exact k7row38
  · exact k7row39
  · exact k7row40
  · exact k7row41
  · exact k7row42
  · exact k7row43
  · exact k7row44
  · exact k7row45
  · exact k7row46
  · exact k7row47
  · exact k7row48
  · exact k7row49
  · exact k7row50
  · exact k7row51
  · exact k7row52
  · exact k7row53
  · exact k7row54
  · exact k7row55
  · exact k7row56
  · exact k7row57
  · exact k7row58
  · exact k7row59
  · exact k7row60
  · exact k7row61
  · exact k7row62
  · exact k7row63
  · exact k7row64
  · exact k7row65
  · exact k7row66
  · exact k7row67
  · exact k7row68
  · exact k7row69
  · exact k7row70
  · exact k7row71
  · exact k7row72
  · exact k7row73
  · exact k7row74
  · exact k7row75
  · exact k7row76
  · exact k7row77
  · exact k7row78
  · exact k7row79
  · exact k7row80
  · exact k7row81
  · exact k7row82
  · exact k7row83
  · exact k7row84
  · exact k7row85
  · exact k7row86
  · exact k7row87
end
end Conjectures.Erdos.P931.IntegerK19L3D8
