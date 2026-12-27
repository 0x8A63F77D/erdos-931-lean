module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard33Kernel4

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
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

def kernel9 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (7:ZMod 1009)
    else
      (if i.val < 2 then
      (333:ZMod 1009)
    else
      (957:ZMod 1009)))
    else
      (if i.val < 4 then
      (874:ZMod 1009)
    else
      (if i.val < 5 then
      (54:ZMod 1009)
    else
      (326:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (766:ZMod 1009)
    else
      (if i.val < 8 then
      (316:ZMod 1009)
    else
      (645:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (940:ZMod 1009)
    else
      (541:ZMod 1009))
    else
      (if i.val < 12 then
      (919:ZMod 1009)
    else
      (829:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (488:ZMod 1009)
    else
      (if i.val < 15 then
      (38:ZMod 1009)
    else
      (674:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (340:ZMod 1009)
    else
      (411:ZMod 1009))
    else
      (if i.val < 19 then
      (403:ZMod 1009)
    else
      (546:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (933:ZMod 1009)
    else
      (if i.val < 22 then
      (322:ZMod 1009)
    else
      (932:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (973:ZMod 1009)
    else
      (12:ZMod 1009))
    else
      (if i.val < 26 then
      (565:ZMod 1009)
    else
      (466:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (669:ZMod 1009)
    else
      (if i.val < 29 then
      (468:ZMod 1009)
    else
      (525:ZMod 1009)))
    else
      (if i.val < 31 then
      (980:ZMod 1009)
    else
      (if i.val < 32 then
      (552:ZMod 1009)
    else
      (428:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (725:ZMod 1009)
    else
      (if i.val < 35 then
      (969:ZMod 1009)
    else
      (542:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (171:ZMod 1009)
    else
      (926:ZMod 1009))
    else
      (if i.val < 39 then
      (269:ZMod 1009)
    else
      (921:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (344:ZMod 1009)
    else
      (if i.val < 42 then
      (932:ZMod 1009)
    else
      (101:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (927:ZMod 1009)
    else
      (188:ZMod 1009))
    else
      (if i.val < 46 then
      (540:ZMod 1009)
    else
      (669:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (229:ZMod 1009)
    else
      (if i.val < 49 then
      (683:ZMod 1009)
    else
      (602:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (654:ZMod 1009)
    else
      (886:ZMod 1009))
    else
      (if i.val < 53 then
      (80:ZMod 1009)
    else
      (78:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (173:ZMod 1009)
    else
      (if i.val < 56 then
      (197:ZMod 1009)
    else
      (198:ZMod 1009)))
    else
      (if i.val < 58 then
      (665:ZMod 1009)
    else
      (if i.val < 59 then
      (605:ZMod 1009)
    else
      (260:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (190:ZMod 1009)
    else
      (if i.val < 62 then
      (374:ZMod 1009)
    else
      (60:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (103:ZMod 1009)
    else
      (643:ZMod 1009))
    else
      (if i.val < 66 then
      (634:ZMod 1009)
    else
      (979:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (424:ZMod 1009)
    else
      (if i.val < 69 then
      (722:ZMod 1009)
    else
      (538:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (334:ZMod 1009)
    else
      (960:ZMod 1009))
    else
      (if i.val < 73 then
      (895:ZMod 1009)
    else
      (182:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (848:ZMod 1009)
    else
      (if i.val < 76 then
      (744:ZMod 1009)
    else
      (755:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (789:ZMod 1009)
    else
      (245:ZMod 1009))
    else
      (if i.val < 80 then
      (227:ZMod 1009)
    else
      (495:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (555:ZMod 1009)
    else
      (if i.val < 83 then
      (85:ZMod 1009)
    else
      (104:ZMod 1009)))
    else
      (if i.val < 85 then
      (906:ZMod 1009)
    else
      (if i.val < 86 then
      (901:ZMod 1009)
    else
      (348:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (726:ZMod 1009)
    else
      (if i.val < 89 then
      (10:ZMod 1009)
    else
      (851:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (747:ZMod 1009)
    else
      (586:ZMod 1009))
    else
      (if i.val < 93 then
      (1002:ZMod 1009)
    else
      (848:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (482:ZMod 1009)
    else
      (if i.val < 96 then
      (150:ZMod 1009)
    else
      (685:ZMod 1009)))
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
      (1:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals9 : List ℕ := [7,333,957,874,54,326,766,316,645,940,541,919,829,488,38,674,340,411,403,546,933,322,932,973,12,565,466,669,468,525,980,552,428,725,969,542,171,926,269,921,344,932,101,927,188,540,669,229,683,602,654,886,80,78,173,197,198,665,605,260,190,374,60,103,643,634,979,424,722,538,334,960,895,182,848,744,755,789,245,227,495,555,85,104,906,901,348,726,10,851,747,586,1002,848,482,150,685,0,0,0,0,0,0,0,0,0,1,0]
theorem kerVals9_eq : List.ofFn (fun k : Fin 108 => (kernel9 k).val) = kerVals9 := by decide +kernel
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
theorem k9row72 : dotZ (uRowsMod.getD 72 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row73 : dotZ (uRowsMod.getD 73 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row74 : dotZ (uRowsMod.getD 74 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row75 : dotZ (uRowsMod.getD 75 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row76 : dotZ (uRowsMod.getD 76 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row77 : dotZ (uRowsMod.getD 77 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row78 : dotZ (uRowsMod.getD 78 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row79 : dotZ (uRowsMod.getD 79 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row80 : dotZ (uRowsMod.getD 80 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row81 : dotZ (uRowsMod.getD 81 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row82 : dotZ (uRowsMod.getD 82 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row83 : dotZ (uRowsMod.getD 83 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row84 : dotZ (uRowsMod.getD 84 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row85 : dotZ (uRowsMod.getD 85 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row86 : dotZ (uRowsMod.getD 86 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row87 : dotZ (uRowsMod.getD 87 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row88 : dotZ (uRowsMod.getD 88 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row89 : dotZ (uRowsMod.getD 89 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row90 : dotZ (uRowsMod.getD 90 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row91 : dotZ (uRowsMod.getD 91 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row92 : dotZ (uRowsMod.getD 92 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row93 : dotZ (uRowsMod.getD 93 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row94 : dotZ (uRowsMod.getD 94 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row95 : dotZ (uRowsMod.getD 95 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row96 : dotZ (uRowsMod.getD 96 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel9 uRowsMod kerVals9 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals9_eq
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
  · exact k9row72
  · exact k9row73
  · exact k9row74
  · exact k9row75
  · exact k9row76
  · exact k9row77
  · exact k9row78
  · exact k9row79
  · exact k9row80
  · exact k9row81
  · exact k9row82
  · exact k9row83
  · exact k9row84
  · exact k9row85
  · exact k9row86
  · exact k9row87
  · exact k9row88
  · exact k9row89
  · exact k9row90
  · exact k9row91
  · exact k9row92
  · exact k9row93
  · exact k9row94
  · exact k9row95
  · exact k9row96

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
