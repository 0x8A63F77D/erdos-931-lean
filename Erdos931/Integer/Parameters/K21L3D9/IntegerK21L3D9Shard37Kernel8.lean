module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard36Kernel7

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel8 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (67:ZMod 1009)
    else
      (if i.val < 2 then
      (714:ZMod 1009)
    else
      (632:ZMod 1009)))
    else
      (if i.val < 4 then
      (100:ZMod 1009)
    else
      (if i.val < 5 then
      (862:ZMod 1009)
    else
      (74:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (955:ZMod 1009)
    else
      (if i.val < 8 then
      (593:ZMod 1009)
    else
      (113:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (377:ZMod 1009)
    else
      (163:ZMod 1009))
    else
      (if i.val < 12 then
      (828:ZMod 1009)
    else
      (799:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (209:ZMod 1009)
    else
      (if i.val < 15 then
      (751:ZMod 1009)
    else
      (423:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (68:ZMod 1009)
    else
      (667:ZMod 1009))
    else
      (if i.val < 19 then
      (292:ZMod 1009)
    else
      (438:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (165:ZMod 1009)
    else
      (if i.val < 22 then
      (278:ZMod 1009)
    else
      (262:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (790:ZMod 1009)
    else
      (546:ZMod 1009))
    else
      (if i.val < 26 then
      (760:ZMod 1009)
    else
      (863:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (414:ZMod 1009)
    else
      (if i.val < 29 then
      (964:ZMod 1009)
    else
      (828:ZMod 1009)))
    else
      (if i.val < 31 then
      (547:ZMod 1009)
    else
      (if i.val < 32 then
      (501:ZMod 1009)
    else
      (518:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (270:ZMod 1009)
    else
      (if i.val < 35 then
      (411:ZMod 1009)
    else
      (256:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (272:ZMod 1009)
    else
      (405:ZMod 1009))
    else
      (if i.val < 39 then
      (106:ZMod 1009)
    else
      (365:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (683:ZMod 1009)
    else
      (if i.val < 42 then
      (217:ZMod 1009)
    else
      (318:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (805:ZMod 1009)
    else
      (774:ZMod 1009))
    else
      (if i.val < 46 then
      (420:ZMod 1009)
    else
      (236:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (952:ZMod 1009)
    else
      (if i.val < 49 then
      (400:ZMod 1009)
    else
      (239:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (152:ZMod 1009)
    else
      (565:ZMod 1009))
    else
      (if i.val < 53 then
      (630:ZMod 1009)
    else
      (521:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (857:ZMod 1009)
    else
      (if i.val < 56 then
      (710:ZMod 1009)
    else
      (46:ZMod 1009)))
    else
      (if i.val < 58 then
      (238:ZMod 1009)
    else
      (if i.val < 59 then
      (160:ZMod 1009)
    else
      (469:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (891:ZMod 1009)
    else
      (if i.val < 62 then
      (199:ZMod 1009)
    else
      (132:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (750:ZMod 1009)
    else
      (736:ZMod 1009))
    else
      (if i.val < 66 then
      (45:ZMod 1009)
    else
      (490:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (805:ZMod 1009)
    else
      (if i.val < 69 then
      (745:ZMod 1009)
    else
      (671:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (120:ZMod 1009)
    else
      (502:ZMod 1009))
    else
      (if i.val < 73 then
      (830:ZMod 1009)
    else
      (400:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (467:ZMod 1009)
    else
      (if i.val < 76 then
      (25:ZMod 1009)
    else
      (926:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (940:ZMod 1009)
    else
      (97:ZMod 1009))
    else
      (if i.val < 80 then
      (353:ZMod 1009)
    else
      (191:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (217:ZMod 1009)
    else
      (if i.val < 83 then
      (912:ZMod 1009)
    else
      (69:ZMod 1009)))
    else
      (if i.val < 85 then
      (984:ZMod 1009)
    else
      (if i.val < 86 then
      (866:ZMod 1009)
    else
      (606:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (685:ZMod 1009)
    else
      (if i.val < 89 then
      (95:ZMod 1009)
    else
      (250:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (466:ZMod 1009)
    else
      (715:ZMod 1009))
    else
      (if i.val < 93 then
      (990:ZMod 1009)
    else
      (93:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (173:ZMod 1009)
    else
      (if i.val < 96 then
      (18:ZMod 1009)
    else
      (919:ZMod 1009)))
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
      (1:ZMod 1009))
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals8 : List ℕ := [67,714,632,100,862,74,955,593,113,377,163,828,799,209,751,423,68,667,292,438,165,278,262,790,546,760,863,414,964,828,547,501,518,270,411,256,272,405,106,365,683,217,318,805,774,420,236,952,400,239,152,565,630,521,857,710,46,238,160,469,891,199,132,750,736,45,490,805,745,671,120,502,830,400,467,25,926,940,97,353,191,217,912,69,984,866,606,685,95,250,466,715,990,93,173,18,919,0,0,0,0,0,0,0,0,1,0,0]
theorem kerVals8_eq : List.ofFn (fun k : Fin 108 => (kernel8 k).val) = kerVals8 := by decide +kernel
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
theorem k8row72 : dotZ (uRowsMod.getD 72 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row73 : dotZ (uRowsMod.getD 73 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row74 : dotZ (uRowsMod.getD 74 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row75 : dotZ (uRowsMod.getD 75 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row76 : dotZ (uRowsMod.getD 76 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row77 : dotZ (uRowsMod.getD 77 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row78 : dotZ (uRowsMod.getD 78 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row79 : dotZ (uRowsMod.getD 79 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row80 : dotZ (uRowsMod.getD 80 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row81 : dotZ (uRowsMod.getD 81 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row82 : dotZ (uRowsMod.getD 82 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row83 : dotZ (uRowsMod.getD 83 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row84 : dotZ (uRowsMod.getD 84 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row85 : dotZ (uRowsMod.getD 85 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row86 : dotZ (uRowsMod.getD 86 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row87 : dotZ (uRowsMod.getD 87 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row88 : dotZ (uRowsMod.getD 88 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row89 : dotZ (uRowsMod.getD 89 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row90 : dotZ (uRowsMod.getD 90 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row91 : dotZ (uRowsMod.getD 91 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row92 : dotZ (uRowsMod.getD 92 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row93 : dotZ (uRowsMod.getD 93 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row94 : dotZ (uRowsMod.getD 94 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row95 : dotZ (uRowsMod.getD 95 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem k8row96 : dotZ (uRowsMod.getD 96 []) kerVals8 % 1009 = 0 := by decide +kernel
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel8 uRowsMod kerVals8 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals8_eq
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
  · exact k8row72
  · exact k8row73
  · exact k8row74
  · exact k8row75
  · exact k8row76
  · exact k8row77
  · exact k8row78
  · exact k8row79
  · exact k8row80
  · exact k8row81
  · exact k8row82
  · exact k8row83
  · exact k8row84
  · exact k8row85
  · exact k8row86
  · exact k8row87
  · exact k8row88
  · exact k8row89
  · exact k8row90
  · exact k8row91
  · exact k8row92
  · exact k8row93
  · exact k8row94
  · exact k8row95
  · exact k8row96
end
end Conjectures.Erdos.P931.IntegerK21L3D9
