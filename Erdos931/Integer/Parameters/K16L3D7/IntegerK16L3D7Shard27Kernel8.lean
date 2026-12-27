module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard23Kernel4

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel8 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (211:ZMod 1009)
    else
      (692:ZMod 1009))
    else
      (if i.val < 3 then
      (348:ZMod 1009)
    else
      (if i.val < 4 then
      (583:ZMod 1009)
    else
      (614:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (492:ZMod 1009)
    else
      (674:ZMod 1009))
    else
      (if i.val < 8 then
      (856:ZMod 1009)
    else
      (if i.val < 9 then
      (329:ZMod 1009)
    else
      (529:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (296:ZMod 1009)
    else
      (950:ZMod 1009))
    else
      (if i.val < 13 then
      (819:ZMod 1009)
    else
      (if i.val < 14 then
      (660:ZMod 1009)
    else
      (223:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (605:ZMod 1009)
    else
      (if i.val < 17 then
      (445:ZMod 1009)
    else
      (621:ZMod 1009)))
    else
      (if i.val < 19 then
      (43:ZMod 1009)
    else
      (if i.val < 20 then
      (974:ZMod 1009)
    else
      (76:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (782:ZMod 1009)
    else
      (540:ZMod 1009))
    else
      (if i.val < 24 then
      (912:ZMod 1009)
    else
      (if i.val < 25 then
      (168:ZMod 1009)
    else
      (143:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (743:ZMod 1009)
    else
      (133:ZMod 1009))
    else
      (if i.val < 29 then
      (55:ZMod 1009)
    else
      (if i.val < 30 then
      (283:ZMod 1009)
    else
      (229:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (888:ZMod 1009)
    else
      (862:ZMod 1009))
    else
      (if i.val < 34 then
      (826:ZMod 1009)
    else
      (if i.val < 35 then
      (317:ZMod 1009)
    else
      (204:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (318:ZMod 1009)
    else
      (if i.val < 38 then
      (541:ZMod 1009)
    else
      (800:ZMod 1009)))
    else
      (if i.val < 40 then
      (217:ZMod 1009)
    else
      (if i.val < 41 then
      (817:ZMod 1009)
    else
      (52:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (858:ZMod 1009)
    else
      (73:ZMod 1009))
    else
      (if i.val < 45 then
      (543:ZMod 1009)
    else
      (if i.val < 46 then
      (525:ZMod 1009)
    else
      (343:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (422:ZMod 1009)
    else
      (217:ZMod 1009))
    else
      (if i.val < 50 then
      (289:ZMod 1009)
    else
      (if i.val < 51 then
      (323:ZMod 1009)
    else
      (355:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (891:ZMod 1009)
    else
      (272:ZMod 1009))
    else
      (if i.val < 55 then
      (148:ZMod 1009)
    else
      (if i.val < 56 then
      (355:ZMod 1009)
    else
      (202:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (849:ZMod 1009)
    else
      (if i.val < 59 then
      (676:ZMod 1009)
    else
      (474:ZMod 1009)))
    else
      (if i.val < 61 then
      (971:ZMod 1009)
    else
      (if i.val < 62 then
      (965:ZMod 1009)
    else
      (787:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (15:ZMod 1009)
    else
      (160:ZMod 1009))
    else
      (if i.val < 66 then
      (247:ZMod 1009)
    else
      (if i.val < 67 then
      (441:ZMod 1009)
    else
      (539:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (409:ZMod 1009)
    else
      (630:ZMod 1009))
    else
      (if i.val < 71 then
      (777:ZMod 1009)
    else
      (if i.val < 72 then
      (27:ZMod 1009)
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
      (1:ZMod 1009)))
    else
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals8 : List ℕ := [211,692,348,583,614,492,674,856,329,529,296,950,819,660,223,605,445,621,43,974,76,782,540,912,168,143,743,133,55,283,229,888,862,826,317,204,318,541,800,217,817,52,858,73,543,525,343,422,217,289,323,355,891,272,148,355,202,849,676,474,971,965,787,15,160,247,441,539,409,630,777,27,0,0,0,0,0,0,0,0,1,0,0,0]
theorem kerVals8_eq : List.ofFn (fun k : Fin 84 => (kernel8 k).val) = kerVals8 := by decide +kernel
theorem k8row0 : dotZ (uRowsMod.getD 0 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row1 : dotZ (uRowsMod.getD 1 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row2 : dotZ (uRowsMod.getD 2 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row3 : dotZ (uRowsMod.getD 3 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row4 : dotZ (uRowsMod.getD 4 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row5 : dotZ (uRowsMod.getD 5 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row6 : dotZ (uRowsMod.getD 6 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row7 : dotZ (uRowsMod.getD 7 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row8 : dotZ (uRowsMod.getD 8 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row9 : dotZ (uRowsMod.getD 9 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row10 : dotZ (uRowsMod.getD 10 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row11 : dotZ (uRowsMod.getD 11 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row12 : dotZ (uRowsMod.getD 12 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row13 : dotZ (uRowsMod.getD 13 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row14 : dotZ (uRowsMod.getD 14 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row15 : dotZ (uRowsMod.getD 15 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row16 : dotZ (uRowsMod.getD 16 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row17 : dotZ (uRowsMod.getD 17 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row18 : dotZ (uRowsMod.getD 18 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row19 : dotZ (uRowsMod.getD 19 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row20 : dotZ (uRowsMod.getD 20 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row21 : dotZ (uRowsMod.getD 21 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row22 : dotZ (uRowsMod.getD 22 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row23 : dotZ (uRowsMod.getD 23 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row24 : dotZ (uRowsMod.getD 24 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row25 : dotZ (uRowsMod.getD 25 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row26 : dotZ (uRowsMod.getD 26 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row27 : dotZ (uRowsMod.getD 27 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row28 : dotZ (uRowsMod.getD 28 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row29 : dotZ (uRowsMod.getD 29 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row30 : dotZ (uRowsMod.getD 30 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row31 : dotZ (uRowsMod.getD 31 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row32 : dotZ (uRowsMod.getD 32 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row33 : dotZ (uRowsMod.getD 33 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row34 : dotZ (uRowsMod.getD 34 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row35 : dotZ (uRowsMod.getD 35 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row36 : dotZ (uRowsMod.getD 36 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row37 : dotZ (uRowsMod.getD 37 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row38 : dotZ (uRowsMod.getD 38 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row39 : dotZ (uRowsMod.getD 39 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row40 : dotZ (uRowsMod.getD 40 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row41 : dotZ (uRowsMod.getD 41 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row42 : dotZ (uRowsMod.getD 42 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row43 : dotZ (uRowsMod.getD 43 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row44 : dotZ (uRowsMod.getD 44 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row45 : dotZ (uRowsMod.getD 45 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row46 : dotZ (uRowsMod.getD 46 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row47 : dotZ (uRowsMod.getD 47 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row48 : dotZ (uRowsMod.getD 48 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row49 : dotZ (uRowsMod.getD 49 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row50 : dotZ (uRowsMod.getD 50 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row51 : dotZ (uRowsMod.getD 51 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row52 : dotZ (uRowsMod.getD 52 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row53 : dotZ (uRowsMod.getD 53 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row54 : dotZ (uRowsMod.getD 54 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row55 : dotZ (uRowsMod.getD 55 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row56 : dotZ (uRowsMod.getD 56 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row57 : dotZ (uRowsMod.getD 57 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row58 : dotZ (uRowsMod.getD 58 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row59 : dotZ (uRowsMod.getD 59 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row60 : dotZ (uRowsMod.getD 60 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row61 : dotZ (uRowsMod.getD 61 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row62 : dotZ (uRowsMod.getD 62 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row63 : dotZ (uRowsMod.getD 63 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row64 : dotZ (uRowsMod.getD 64 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row65 : dotZ (uRowsMod.getD 65 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row66 : dotZ (uRowsMod.getD 66 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row67 : dotZ (uRowsMod.getD 67 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row68 : dotZ (uRowsMod.getD 68 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row69 : dotZ (uRowsMod.getD 69 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row70 : dotZ (uRowsMod.getD 70 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row71 : dotZ (uRowsMod.getD 71 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel8 uRowsMod kerVals8 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals8_eq
  intro i
  fin_cases i
  · exact k8row0
  · exact k8row1
  · exact k8row2
  · exact k8row3
  · exact k8row4
  · exact k8row5
  · exact k8row6
  · exact k8row7
  · exact k8row8
  · exact k8row9
  · exact k8row10
  · exact k8row11
  · exact k8row12
  · exact k8row13
  · exact k8row14
  · exact k8row15
  · exact k8row16
  · exact k8row17
  · exact k8row18
  · exact k8row19
  · exact k8row20
  · exact k8row21
  · exact k8row22
  · exact k8row23
  · exact k8row24
  · exact k8row25
  · exact k8row26
  · exact k8row27
  · exact k8row28
  · exact k8row29
  · exact k8row30
  · exact k8row31
  · exact k8row32
  · exact k8row33
  · exact k8row34
  · exact k8row35
  · exact k8row36
  · exact k8row37
  · exact k8row38
  · exact k8row39
  · exact k8row40
  · exact k8row41
  · exact k8row42
  · exact k8row43
  · exact k8row44
  · exact k8row45
  · exact k8row46
  · exact k8row47
  · exact k8row48
  · exact k8row49
  · exact k8row50
  · exact k8row51
  · exact k8row52
  · exact k8row53
  · exact k8row54
  · exact k8row55
  · exact k8row56
  · exact k8row57
  · exact k8row58
  · exact k8row59
  · exact k8row60
  · exact k8row61
  · exact k8row62
  · exact k8row63
  · exact k8row64
  · exact k8row65
  · exact k8row66
  · exact k8row67
  · exact k8row68
  · exact k8row69
  · exact k8row70
  · exact k8row71

def kernel9 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (666:ZMod 1009)
    else
      (757:ZMod 1009))
    else
      (if i.val < 3 then
      (888:ZMod 1009)
    else
      (if i.val < 4 then
      (486:ZMod 1009)
    else
      (377:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (760:ZMod 1009)
    else
      (530:ZMod 1009))
    else
      (if i.val < 8 then
      (681:ZMod 1009)
    else
      (if i.val < 9 then
      (126:ZMod 1009)
    else
      (116:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (929:ZMod 1009)
    else
      (512:ZMod 1009))
    else
      (if i.val < 13 then
      (301:ZMod 1009)
    else
      (if i.val < 14 then
      (798:ZMod 1009)
    else
      (445:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (537:ZMod 1009)
    else
      (if i.val < 17 then
      (661:ZMod 1009)
    else
      (411:ZMod 1009)))
    else
      (if i.val < 19 then
      (808:ZMod 1009)
    else
      (if i.val < 20 then
      (597:ZMod 1009)
    else
      (501:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (633:ZMod 1009)
    else
      (944:ZMod 1009))
    else
      (if i.val < 24 then
      (990:ZMod 1009)
    else
      (if i.val < 25 then
      (837:ZMod 1009)
    else
      (367:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (614:ZMod 1009)
    else
      (531:ZMod 1009))
    else
      (if i.val < 29 then
      (664:ZMod 1009)
    else
      (if i.val < 30 then
      (434:ZMod 1009)
    else
      (62:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (17:ZMod 1009)
    else
      (383:ZMod 1009))
    else
      (if i.val < 34 then
      (198:ZMod 1009)
    else
      (if i.val < 35 then
      (158:ZMod 1009)
    else
      (586:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (343:ZMod 1009)
    else
      (if i.val < 38 then
      (137:ZMod 1009)
    else
      (314:ZMod 1009)))
    else
      (if i.val < 40 then
      (278:ZMod 1009)
    else
      (if i.val < 41 then
      (688:ZMod 1009)
    else
      (251:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (680:ZMod 1009)
    else
      (41:ZMod 1009))
    else
      (if i.val < 45 then
      (907:ZMod 1009)
    else
      (if i.val < 46 then
      (983:ZMod 1009)
    else
      (297:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (1006:ZMod 1009)
    else
      (658:ZMod 1009))
    else
      (if i.val < 50 then
      (391:ZMod 1009)
    else
      (if i.val < 51 then
      (669:ZMod 1009)
    else
      (869:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (733:ZMod 1009)
    else
      (425:ZMod 1009))
    else
      (if i.val < 55 then
      (228:ZMod 1009)
    else
      (if i.val < 56 then
      (693:ZMod 1009)
    else
      (293:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (335:ZMod 1009)
    else
      (if i.val < 59 then
      (617:ZMod 1009)
    else
      (635:ZMod 1009)))
    else
      (if i.val < 61 then
      (150:ZMod 1009)
    else
      (if i.val < 62 then
      (738:ZMod 1009)
    else
      (426:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (862:ZMod 1009)
    else
      (506:ZMod 1009))
    else
      (if i.val < 66 then
      (550:ZMod 1009)
    else
      (if i.val < 67 then
      (394:ZMod 1009)
    else
      (625:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (86:ZMod 1009)
    else
      (869:ZMod 1009))
    else
      (if i.val < 71 then
      (267:ZMod 1009)
    else
      (if i.val < 72 then
      (307:ZMod 1009)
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
      (1:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals9 : List ℕ := [666,757,888,486,377,760,530,681,126,116,929,512,301,798,445,537,661,411,808,597,501,633,944,990,837,367,614,531,664,434,62,17,383,198,158,586,343,137,314,278,688,251,680,41,907,983,297,1006,658,391,669,869,733,425,228,693,293,335,617,635,150,738,426,862,506,550,394,625,86,869,267,307,0,0,0,0,0,0,0,0,0,1,0,0]
theorem kerVals9_eq : List.ofFn (fun k : Fin 84 => (kernel9 k).val) = kerVals9 := by decide +kernel
theorem k9row0 : dotZ (uRowsMod.getD 0 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row1 : dotZ (uRowsMod.getD 1 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row2 : dotZ (uRowsMod.getD 2 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row3 : dotZ (uRowsMod.getD 3 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row4 : dotZ (uRowsMod.getD 4 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row5 : dotZ (uRowsMod.getD 5 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row6 : dotZ (uRowsMod.getD 6 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row7 : dotZ (uRowsMod.getD 7 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row8 : dotZ (uRowsMod.getD 8 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row9 : dotZ (uRowsMod.getD 9 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row10 : dotZ (uRowsMod.getD 10 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row11 : dotZ (uRowsMod.getD 11 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row12 : dotZ (uRowsMod.getD 12 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row13 : dotZ (uRowsMod.getD 13 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row14 : dotZ (uRowsMod.getD 14 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row15 : dotZ (uRowsMod.getD 15 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row16 : dotZ (uRowsMod.getD 16 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row17 : dotZ (uRowsMod.getD 17 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row18 : dotZ (uRowsMod.getD 18 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row19 : dotZ (uRowsMod.getD 19 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row20 : dotZ (uRowsMod.getD 20 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row21 : dotZ (uRowsMod.getD 21 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row22 : dotZ (uRowsMod.getD 22 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row23 : dotZ (uRowsMod.getD 23 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row24 : dotZ (uRowsMod.getD 24 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row25 : dotZ (uRowsMod.getD 25 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row26 : dotZ (uRowsMod.getD 26 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row27 : dotZ (uRowsMod.getD 27 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row28 : dotZ (uRowsMod.getD 28 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row29 : dotZ (uRowsMod.getD 29 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row30 : dotZ (uRowsMod.getD 30 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row31 : dotZ (uRowsMod.getD 31 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row32 : dotZ (uRowsMod.getD 32 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row33 : dotZ (uRowsMod.getD 33 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row34 : dotZ (uRowsMod.getD 34 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row35 : dotZ (uRowsMod.getD 35 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row36 : dotZ (uRowsMod.getD 36 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row37 : dotZ (uRowsMod.getD 37 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row38 : dotZ (uRowsMod.getD 38 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row39 : dotZ (uRowsMod.getD 39 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row40 : dotZ (uRowsMod.getD 40 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row41 : dotZ (uRowsMod.getD 41 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row42 : dotZ (uRowsMod.getD 42 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row43 : dotZ (uRowsMod.getD 43 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row44 : dotZ (uRowsMod.getD 44 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row45 : dotZ (uRowsMod.getD 45 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row46 : dotZ (uRowsMod.getD 46 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row47 : dotZ (uRowsMod.getD 47 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row48 : dotZ (uRowsMod.getD 48 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row49 : dotZ (uRowsMod.getD 49 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row50 : dotZ (uRowsMod.getD 50 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row51 : dotZ (uRowsMod.getD 51 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row52 : dotZ (uRowsMod.getD 52 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row53 : dotZ (uRowsMod.getD 53 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row54 : dotZ (uRowsMod.getD 54 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row55 : dotZ (uRowsMod.getD 55 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row56 : dotZ (uRowsMod.getD 56 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row57 : dotZ (uRowsMod.getD 57 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row58 : dotZ (uRowsMod.getD 58 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row59 : dotZ (uRowsMod.getD 59 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row60 : dotZ (uRowsMod.getD 60 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row61 : dotZ (uRowsMod.getD 61 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row62 : dotZ (uRowsMod.getD 62 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row63 : dotZ (uRowsMod.getD 63 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row64 : dotZ (uRowsMod.getD 64 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row65 : dotZ (uRowsMod.getD 65 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row66 : dotZ (uRowsMod.getD 66 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row67 : dotZ (uRowsMod.getD 67 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row68 : dotZ (uRowsMod.getD 68 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row69 : dotZ (uRowsMod.getD 69 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row70 : dotZ (uRowsMod.getD 70 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row71 : dotZ (uRowsMod.getD 71 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel9 uRowsMod kerVals9 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals9_eq
  intro i
  fin_cases i
  · exact k9row0
  · exact k9row1
  · exact k9row2
  · exact k9row3
  · exact k9row4
  · exact k9row5
  · exact k9row6
  · exact k9row7
  · exact k9row8
  · exact k9row9
  · exact k9row10
  · exact k9row11
  · exact k9row12
  · exact k9row13
  · exact k9row14
  · exact k9row15
  · exact k9row16
  · exact k9row17
  · exact k9row18
  · exact k9row19
  · exact k9row20
  · exact k9row21
  · exact k9row22
  · exact k9row23
  · exact k9row24
  · exact k9row25
  · exact k9row26
  · exact k9row27
  · exact k9row28
  · exact k9row29
  · exact k9row30
  · exact k9row31
  · exact k9row32
  · exact k9row33
  · exact k9row34
  · exact k9row35
  · exact k9row36
  · exact k9row37
  · exact k9row38
  · exact k9row39
  · exact k9row40
  · exact k9row41
  · exact k9row42
  · exact k9row43
  · exact k9row44
  · exact k9row45
  · exact k9row46
  · exact k9row47
  · exact k9row48
  · exact k9row49
  · exact k9row50
  · exact k9row51
  · exact k9row52
  · exact k9row53
  · exact k9row54
  · exact k9row55
  · exact k9row56
  · exact k9row57
  · exact k9row58
  · exact k9row59
  · exact k9row60
  · exact k9row61
  · exact k9row62
  · exact k9row63
  · exact k9row64
  · exact k9row65
  · exact k9row66
  · exact k9row67
  · exact k9row68
  · exact k9row69
  · exact k9row70
  · exact k9row71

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

def kernel11 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (905:ZMod 1009)
    else
      (513:ZMod 1009))
    else
      (if i.val < 3 then
      (546:ZMod 1009)
    else
      (if i.val < 4 then
      (260:ZMod 1009)
    else
      (704:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (206:ZMod 1009)
    else
      (218:ZMod 1009))
    else
      (if i.val < 8 then
      (252:ZMod 1009)
    else
      (if i.val < 9 then
      (618:ZMod 1009)
    else
      (841:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (291:ZMod 1009)
    else
      (250:ZMod 1009))
    else
      (if i.val < 13 then
      (169:ZMod 1009)
    else
      (if i.val < 14 then
      (562:ZMod 1009)
    else
      (269:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (244:ZMod 1009)
    else
      (if i.val < 17 then
      (857:ZMod 1009)
    else
      (813:ZMod 1009)))
    else
      (if i.val < 19 then
      (189:ZMod 1009)
    else
      (if i.val < 20 then
      (868:ZMod 1009)
    else
      (275:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (265:ZMod 1009)
    else
      (281:ZMod 1009))
    else
      (if i.val < 24 then
      (286:ZMod 1009)
    else
      (if i.val < 25 then
      (665:ZMod 1009)
    else
      (12:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (960:ZMod 1009)
    else
      (472:ZMod 1009))
    else
      (if i.val < 29 then
      (132:ZMod 1009)
    else
      (if i.val < 30 then
      (205:ZMod 1009)
    else
      (872:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (58:ZMod 1009)
    else
      (201:ZMod 1009))
    else
      (if i.val < 34 then
      (324:ZMod 1009)
    else
      (if i.val < 35 then
      (841:ZMod 1009)
    else
      (370:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (401:ZMod 1009)
    else
      (if i.val < 38 then
      (908:ZMod 1009)
    else
      (479:ZMod 1009)))
    else
      (if i.val < 40 then
      (597:ZMod 1009)
    else
      (if i.val < 41 then
      (732:ZMod 1009)
    else
      (233:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (98:ZMod 1009)
    else
      (783:ZMod 1009))
    else
      (if i.val < 45 then
      (429:ZMod 1009)
    else
      (if i.val < 46 then
      (971:ZMod 1009)
    else
      (914:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (41:ZMod 1009)
    else
      (731:ZMod 1009))
    else
      (if i.val < 50 then
      (39:ZMod 1009)
    else
      (if i.val < 51 then
      (164:ZMod 1009)
    else
      (944:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (366:ZMod 1009)
    else
      (622:ZMod 1009))
    else
      (if i.val < 55 then
      (792:ZMod 1009)
    else
      (if i.val < 56 then
      (182:ZMod 1009)
    else
      (183:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (375:ZMod 1009)
    else
      (if i.val < 59 then
      (690:ZMod 1009)
    else
      (248:ZMod 1009)))
    else
      (if i.val < 61 then
      (160:ZMod 1009)
    else
      (if i.val < 62 then
      (61:ZMod 1009)
    else
      (607:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (68:ZMod 1009)
    else
      (116:ZMod 1009))
    else
      (if i.val < 66 then
      (69:ZMod 1009)
    else
      (if i.val < 67 then
      (142:ZMod 1009)
    else
      (407:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (355:ZMod 1009)
    else
      (332:ZMod 1009))
    else
      (if i.val < 71 then
      (527:ZMod 1009)
    else
      (if i.val < 72 then
      (513:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals11 : List ℕ := [905,513,546,260,704,206,218,252,618,841,291,250,169,562,269,244,857,813,189,868,275,265,281,286,665,12,960,472,132,205,872,58,201,324,841,370,401,908,479,597,732,233,98,783,429,971,914,41,731,39,164,944,366,622,792,182,183,375,690,248,160,61,607,68,116,69,142,407,355,332,527,513,0,0,0,0,0,0,0,0,0,0,0,1]
theorem kerVals11_eq : List.ofFn (fun k : Fin 84 => (kernel11 k).val) = kerVals11 := by decide +kernel
theorem k11row0 : dotZ (uRowsMod.getD 0 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row1 : dotZ (uRowsMod.getD 1 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row2 : dotZ (uRowsMod.getD 2 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row3 : dotZ (uRowsMod.getD 3 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row4 : dotZ (uRowsMod.getD 4 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row5 : dotZ (uRowsMod.getD 5 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row6 : dotZ (uRowsMod.getD 6 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row7 : dotZ (uRowsMod.getD 7 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row8 : dotZ (uRowsMod.getD 8 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row9 : dotZ (uRowsMod.getD 9 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row10 : dotZ (uRowsMod.getD 10 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row11 : dotZ (uRowsMod.getD 11 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row12 : dotZ (uRowsMod.getD 12 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row13 : dotZ (uRowsMod.getD 13 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row14 : dotZ (uRowsMod.getD 14 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row15 : dotZ (uRowsMod.getD 15 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row16 : dotZ (uRowsMod.getD 16 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row17 : dotZ (uRowsMod.getD 17 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row18 : dotZ (uRowsMod.getD 18 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row19 : dotZ (uRowsMod.getD 19 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row20 : dotZ (uRowsMod.getD 20 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row21 : dotZ (uRowsMod.getD 21 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row22 : dotZ (uRowsMod.getD 22 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row23 : dotZ (uRowsMod.getD 23 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row24 : dotZ (uRowsMod.getD 24 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row25 : dotZ (uRowsMod.getD 25 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row26 : dotZ (uRowsMod.getD 26 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row27 : dotZ (uRowsMod.getD 27 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row28 : dotZ (uRowsMod.getD 28 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row29 : dotZ (uRowsMod.getD 29 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row30 : dotZ (uRowsMod.getD 30 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row31 : dotZ (uRowsMod.getD 31 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row32 : dotZ (uRowsMod.getD 32 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row33 : dotZ (uRowsMod.getD 33 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row34 : dotZ (uRowsMod.getD 34 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row35 : dotZ (uRowsMod.getD 35 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row36 : dotZ (uRowsMod.getD 36 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row37 : dotZ (uRowsMod.getD 37 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row38 : dotZ (uRowsMod.getD 38 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row39 : dotZ (uRowsMod.getD 39 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row40 : dotZ (uRowsMod.getD 40 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row41 : dotZ (uRowsMod.getD 41 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row42 : dotZ (uRowsMod.getD 42 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row43 : dotZ (uRowsMod.getD 43 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row44 : dotZ (uRowsMod.getD 44 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row45 : dotZ (uRowsMod.getD 45 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row46 : dotZ (uRowsMod.getD 46 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row47 : dotZ (uRowsMod.getD 47 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row48 : dotZ (uRowsMod.getD 48 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row49 : dotZ (uRowsMod.getD 49 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row50 : dotZ (uRowsMod.getD 50 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row51 : dotZ (uRowsMod.getD 51 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row52 : dotZ (uRowsMod.getD 52 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row53 : dotZ (uRowsMod.getD 53 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row54 : dotZ (uRowsMod.getD 54 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row55 : dotZ (uRowsMod.getD 55 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row56 : dotZ (uRowsMod.getD 56 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row57 : dotZ (uRowsMod.getD 57 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row58 : dotZ (uRowsMod.getD 58 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row59 : dotZ (uRowsMod.getD 59 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row60 : dotZ (uRowsMod.getD 60 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row61 : dotZ (uRowsMod.getD 61 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row62 : dotZ (uRowsMod.getD 62 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row63 : dotZ (uRowsMod.getD 63 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row64 : dotZ (uRowsMod.getD 64 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row65 : dotZ (uRowsMod.getD 65 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row66 : dotZ (uRowsMod.getD 66 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row67 : dotZ (uRowsMod.getD 67 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row68 : dotZ (uRowsMod.getD 68 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row69 : dotZ (uRowsMod.getD 69 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row70 : dotZ (uRowsMod.getD 70 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row71 : dotZ (uRowsMod.getD 71 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem kernel11_ok : reduceMat 1009 rowMatrix *ᵥ kernel11=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel11 uRowsMod kerVals11 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals11_eq
  intro i
  fin_cases i
  · exact k11row0
  · exact k11row1
  · exact k11row2
  · exact k11row3
  · exact k11row4
  · exact k11row5
  · exact k11row6
  · exact k11row7
  · exact k11row8
  · exact k11row9
  · exact k11row10
  · exact k11row11
  · exact k11row12
  · exact k11row13
  · exact k11row14
  · exact k11row15
  · exact k11row16
  · exact k11row17
  · exact k11row18
  · exact k11row19
  · exact k11row20
  · exact k11row21
  · exact k11row22
  · exact k11row23
  · exact k11row24
  · exact k11row25
  · exact k11row26
  · exact k11row27
  · exact k11row28
  · exact k11row29
  · exact k11row30
  · exact k11row31
  · exact k11row32
  · exact k11row33
  · exact k11row34
  · exact k11row35
  · exact k11row36
  · exact k11row37
  · exact k11row38
  · exact k11row39
  · exact k11row40
  · exact k11row41
  · exact k11row42
  · exact k11row43
  · exact k11row44
  · exact k11row45
  · exact k11row46
  · exact k11row47
  · exact k11row48
  · exact k11row49
  · exact k11row50
  · exact k11row51
  · exact k11row52
  · exact k11row53
  · exact k11row54
  · exact k11row55
  · exact k11row56
  · exact k11row57
  · exact k11row58
  · exact k11row59
  · exact k11row60
  · exact k11row61
  · exact k11row62
  · exact k11row63
  · exact k11row64
  · exact k11row65
  · exact k11row66
  · exact k11row67
  · exact k11row68
  · exact k11row69
  · exact k11row70
  · exact k11row71
end
end Conjectures.Erdos.P931.IntegerK16L3D7
