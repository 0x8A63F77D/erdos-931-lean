module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard30Kernel1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel2 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (478:ZMod 1009)
    else
      (if i.val < 2 then
      (92:ZMod 1009)
    else
      (54:ZMod 1009)))
    else
      (if i.val < 4 then
      (665:ZMod 1009)
    else
      (if i.val < 5 then
      (363:ZMod 1009)
    else
      (98:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (653:ZMod 1009)
    else
      (if i.val < 8 then
      (965:ZMod 1009)
    else
      (467:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (619:ZMod 1009)
    else
      (1008:ZMod 1009))
    else
      (if i.val < 12 then
      (539:ZMod 1009)
    else
      (7:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (118:ZMod 1009)
    else
      (if i.val < 15 then
      (598:ZMod 1009)
    else
      (552:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (884:ZMod 1009)
    else
      (907:ZMod 1009))
    else
      (if i.val < 19 then
      (80:ZMod 1009)
    else
      (446:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (661:ZMod 1009)
    else
      (if i.val < 22 then
      (957:ZMod 1009)
    else
      (988:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (193:ZMod 1009)
    else
      (653:ZMod 1009))
    else
      (if i.val < 26 then
      (681:ZMod 1009)
    else
      (311:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (215:ZMod 1009)
    else
      (if i.val < 29 then
      (234:ZMod 1009)
    else
      (92:ZMod 1009)))
    else
      (if i.val < 31 then
      (559:ZMod 1009)
    else
      (if i.val < 32 then
      (1006:ZMod 1009)
    else
      (309:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (496:ZMod 1009)
    else
      (if i.val < 35 then
      (217:ZMod 1009)
    else
      (229:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (484:ZMod 1009)
    else
      (645:ZMod 1009))
    else
      (if i.val < 39 then
      (463:ZMod 1009)
    else
      (496:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (796:ZMod 1009)
    else
      (if i.val < 42 then
      (457:ZMod 1009)
    else
      (853:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (947:ZMod 1009)
    else
      (353:ZMod 1009))
    else
      (if i.val < 46 then
      (985:ZMod 1009)
    else
      (793:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (937:ZMod 1009)
    else
      (if i.val < 49 then
      (197:ZMod 1009)
    else
      (288:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (27:ZMod 1009)
    else
      (541:ZMod 1009))
    else
      (if i.val < 53 then
      (840:ZMod 1009)
    else
      (692:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (137:ZMod 1009)
    else
      (if i.val < 56 then
      (448:ZMod 1009)
    else
      (549:ZMod 1009)))
    else
      (if i.val < 58 then
      (575:ZMod 1009)
    else
      (if i.val < 59 then
      (885:ZMod 1009)
    else
      (236:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (231:ZMod 1009)
    else
      (if i.val < 62 then
      (1003:ZMod 1009)
    else
      (553:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (388:ZMod 1009)
    else
      (25:ZMod 1009))
    else
      (if i.val < 66 then
      (525:ZMod 1009)
    else
      (15:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (1:ZMod 1009)
    else
      (if i.val < 69 then
      (586:ZMod 1009)
    else
      (198:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (287:ZMod 1009)
    else
      (730:ZMod 1009))
    else
      (if i.val < 73 then
      (250:ZMod 1009)
    else
      (814:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (80:ZMod 1009)
    else
      (if i.val < 76 then
      (719:ZMod 1009)
    else
      (440:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (467:ZMod 1009)
    else
      (6:ZMod 1009))
    else
      (if i.val < 80 then
      (909:ZMod 1009)
    else
      (714:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (501:ZMod 1009)
    else
      (if i.val < 83 then
      (267:ZMod 1009)
    else
      (513:ZMod 1009)))
    else
      (if i.val < 85 then
      (429:ZMod 1009)
    else
      (if i.val < 86 then
      (325:ZMod 1009)
    else
      (1001:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (917:ZMod 1009)
    else
      (if i.val < 89 then
      (18:ZMod 1009)
    else
      (3:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (782:ZMod 1009)
    else
      (148:ZMod 1009))
    else
      (if i.val < 93 then
      (607:ZMod 1009)
    else
      (762:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (847:ZMod 1009)
    else
      (if i.val < 96 then
      (555:ZMod 1009)
    else
      (444:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (1:ZMod 1009)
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
      (0:ZMod 1009))))))))
def kerVals2 : List ℕ := [478,92,54,665,363,98,653,965,467,619,1008,539,7,118,598,552,884,907,80,446,661,957,988,193,653,681,311,215,234,92,559,1006,309,496,217,229,484,645,463,496,796,457,853,947,353,985,793,937,197,288,27,541,840,692,137,448,549,575,885,236,231,1003,553,388,25,525,15,1,586,198,287,730,250,814,80,719,440,467,6,909,714,501,267,513,429,325,1001,917,18,3,782,148,607,762,847,555,444,0,0,1,0,0,0,0,0,0,0,0]
theorem kerVals2_eq : List.ofFn (fun k : Fin 108 => (kernel2 k).val) = kerVals2 := by decide +kernel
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
theorem k2row88 : dotZ (uRowsMod.getD 88 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row89 : dotZ (uRowsMod.getD 89 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row90 : dotZ (uRowsMod.getD 90 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row91 : dotZ (uRowsMod.getD 91 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row92 : dotZ (uRowsMod.getD 92 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row93 : dotZ (uRowsMod.getD 93 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row94 : dotZ (uRowsMod.getD 94 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row95 : dotZ (uRowsMod.getD 95 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem k2row96 : dotZ (uRowsMod.getD 96 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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
  · exact k2row88
  · exact k2row89
  · exact k2row90
  · exact k2row91
  · exact k2row92
  · exact k2row93
  · exact k2row94
  · exact k2row95
  · exact k2row96
end
end Conjectures.Erdos.P931.IntegerK21L3D9
