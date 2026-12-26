module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard21Kernel2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel3 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (166:ZMod 1009)
    else
      (862:ZMod 1009))
    else
      (if i.val < 3 then
      (670:ZMod 1009)
    else
      (if i.val < 4 then
      (349:ZMod 1009)
    else
      (723:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (668:ZMod 1009)
    else
      (850:ZMod 1009))
    else
      (if i.val < 8 then
      (439:ZMod 1009)
    else
      (if i.val < 9 then
      (430:ZMod 1009)
    else
      (329:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (541:ZMod 1009)
    else
      (567:ZMod 1009))
    else
      (if i.val < 13 then
      (14:ZMod 1009)
    else
      (if i.val < 14 then
      (378:ZMod 1009)
    else
      (724:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (559:ZMod 1009)
    else
      (if i.val < 17 then
      (790:ZMod 1009)
    else
      (124:ZMod 1009)))
    else
      (if i.val < 19 then
      (491:ZMod 1009)
    else
      (if i.val < 20 then
      (218:ZMod 1009)
    else
      (334:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (588:ZMod 1009)
    else
      (245:ZMod 1009))
    else
      (if i.val < 24 then
      (146:ZMod 1009)
    else
      (if i.val < 25 then
      (245:ZMod 1009)
    else
      (459:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (237:ZMod 1009)
    else
      (656:ZMod 1009))
    else
      (if i.val < 29 then
      (778:ZMod 1009)
    else
      (if i.val < 30 then
      (632:ZMod 1009)
    else
      (531:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (260:ZMod 1009)
    else
      (178:ZMod 1009))
    else
      (if i.val < 34 then
      (810:ZMod 1009)
    else
      (if i.val < 35 then
      (528:ZMod 1009)
    else
      (115:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (834:ZMod 1009)
    else
      (if i.val < 38 then
      (641:ZMod 1009)
    else
      (223:ZMod 1009)))
    else
      (if i.val < 40 then
      (650:ZMod 1009)
    else
      (if i.val < 41 then
      (338:ZMod 1009)
    else
      (9:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (852:ZMod 1009)
    else
      (602:ZMod 1009))
    else
      (if i.val < 45 then
      (417:ZMod 1009)
    else
      (if i.val < 46 then
      (429:ZMod 1009)
    else
      (35:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (860:ZMod 1009)
    else
      (896:ZMod 1009))
    else
      (if i.val < 50 then
      (624:ZMod 1009)
    else
      (if i.val < 51 then
      (806:ZMod 1009)
    else
      (361:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (534:ZMod 1009)
    else
      (442:ZMod 1009))
    else
      (if i.val < 55 then
      (129:ZMod 1009)
    else
      (if i.val < 56 then
      (804:ZMod 1009)
    else
      (685:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (903:ZMod 1009)
    else
      (if i.val < 59 then
      (352:ZMod 1009)
    else
      (651:ZMod 1009)))
    else
      (if i.val < 61 then
      (700:ZMod 1009)
    else
      (if i.val < 62 then
      (278:ZMod 1009)
    else
      (631:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (913:ZMod 1009)
    else
      (443:ZMod 1009))
    else
      (if i.val < 66 then
      (943:ZMod 1009)
    else
      (if i.val < 67 then
      (582:ZMod 1009)
    else
      (199:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (28:ZMod 1009)
    else
      (927:ZMod 1009))
    else
      (if i.val < 71 then
      (818:ZMod 1009)
    else
      (if i.val < 72 then
      (29:ZMod 1009)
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
      (1:ZMod 1009)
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
      (0:ZMod 1009))))))))
def kerVals3 : List ℕ := [166,862,670,349,723,668,850,439,430,329,541,567,14,378,724,559,790,124,491,218,334,588,245,146,245,459,237,656,778,632,531,260,178,810,528,115,834,641,223,650,338,9,852,602,417,429,35,860,896,624,806,361,534,442,129,804,685,903,352,651,700,278,631,913,443,943,582,199,28,927,818,29,0,0,0,1,0,0,0,0,0,0,0,0]
theorem kerVals3_eq : List.ofFn (fun k : Fin 84 => (kernel3 k).val) = kerVals3 := by decide +kernel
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
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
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
end
end Conjectures.Erdos.P931.IntegerK16L3D7
