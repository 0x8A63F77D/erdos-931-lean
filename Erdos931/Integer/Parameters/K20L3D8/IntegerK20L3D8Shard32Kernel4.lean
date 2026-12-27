module
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8Shard28Kernel0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK20L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel4 : Fin 96→ZMod 1009 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (618:ZMod 1009)
    else
      (if i.val < 2 then
      (39:ZMod 1009)
    else
      (228:ZMod 1009)))
    else
      (if i.val < 4 then
      (18:ZMod 1009)
    else
      (if i.val < 5 then
      (91:ZMod 1009)
    else
      (201:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (1002:ZMod 1009)
    else
      (if i.val < 8 then
      (477:ZMod 1009)
    else
      (673:ZMod 1009)))
    else
      (if i.val < 10 then
      (643:ZMod 1009)
    else
      (if i.val < 11 then
      (665:ZMod 1009)
    else
      (641:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (272:ZMod 1009)
    else
      (if i.val < 14 then
      (739:ZMod 1009)
    else
      (594:ZMod 1009)))
    else
      (if i.val < 16 then
      (587:ZMod 1009)
    else
      (if i.val < 17 then
      (697:ZMod 1009)
    else
      (848:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (385:ZMod 1009)
    else
      (if i.val < 20 then
      (100:ZMod 1009)
    else
      (141:ZMod 1009)))
    else
      (if i.val < 22 then
      (958:ZMod 1009)
    else
      (if i.val < 23 then
      (206:ZMod 1009)
    else
      (848:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (11:ZMod 1009)
    else
      (if i.val < 26 then
      (909:ZMod 1009)
    else
      (844:ZMod 1009)))
    else
      (if i.val < 28 then
      (849:ZMod 1009)
    else
      (if i.val < 29 then
      (733:ZMod 1009)
    else
      (522:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (786:ZMod 1009)
    else
      (if i.val < 32 then
      (158:ZMod 1009)
    else
      (721:ZMod 1009)))
    else
      (if i.val < 34 then
      (266:ZMod 1009)
    else
      (if i.val < 35 then
      (183:ZMod 1009)
    else
      (885:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (912:ZMod 1009)
    else
      (if i.val < 38 then
      (465:ZMod 1009)
    else
      (806:ZMod 1009)))
    else
      (if i.val < 40 then
      (752:ZMod 1009)
    else
      (if i.val < 41 then
      (492:ZMod 1009)
    else
      (657:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (635:ZMod 1009)
    else
      (if i.val < 44 then
      (676:ZMod 1009)
    else
      (321:ZMod 1009)))
    else
      (if i.val < 46 then
      (129:ZMod 1009)
    else
      (if i.val < 47 then
      (861:ZMod 1009)
    else
      (685:ZMod 1009)))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      (855:ZMod 1009)
    else
      (if i.val < 50 then
      (680:ZMod 1009)
    else
      (278:ZMod 1009)))
    else
      (if i.val < 52 then
      (753:ZMod 1009)
    else
      (if i.val < 53 then
      (468:ZMod 1009)
    else
      (643:ZMod 1009))))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      (961:ZMod 1009)
    else
      (if i.val < 56 then
      (235:ZMod 1009)
    else
      (957:ZMod 1009)))
    else
      (if i.val < 58 then
      (97:ZMod 1009)
    else
      (if i.val < 59 then
      (236:ZMod 1009)
    else
      (21:ZMod 1009)))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      (439:ZMod 1009)
    else
      (if i.val < 62 then
      (897:ZMod 1009)
    else
      (561:ZMod 1009)))
    else
      (if i.val < 64 then
      (822:ZMod 1009)
    else
      (if i.val < 65 then
      (658:ZMod 1009)
    else
      (363:ZMod 1009))))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      (856:ZMod 1009)
    else
      (if i.val < 68 then
      (680:ZMod 1009)
    else
      (996:ZMod 1009)))
    else
      (if i.val < 70 then
      (146:ZMod 1009)
    else
      (if i.val < 71 then
      (562:ZMod 1009)
    else
      (998:ZMod 1009))))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      (130:ZMod 1009)
    else
      (if i.val < 74 then
      (540:ZMod 1009)
    else
      (410:ZMod 1009)))
    else
      (if i.val < 76 then
      (674:ZMod 1009)
    else
      (if i.val < 77 then
      (523:ZMod 1009)
    else
      (896:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (524:ZMod 1009)
    else
      (if i.val < 80 then
      (133:ZMod 1009)
    else
      (492:ZMod 1009)))
    else
      (if i.val < 82 then
      (606:ZMod 1009)
    else
      (if i.val < 83 then
      (418:ZMod 1009)
    else
      (141:ZMod 1009)))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      (178:ZMod 1009)
    else
      (if i.val < 86 then
      (822:ZMod 1009)
    else
      (455:ZMod 1009)))
    else
      (if i.val < 88 then
      (1007:ZMod 1009)
    else
      (if i.val < 89 then
      (170:ZMod 1009)
    else
      (585:ZMod 1009))))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (if i.val < 92 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (if i.val < 95 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals4 : List ℕ := [618,39,228,18,91,201,1002,477,673,643,665,641,272,739,594,587,697,848,385,100,141,958,206,848,11,909,844,849,733,522,786,158,721,266,183,885,912,465,806,752,492,657,635,676,321,129,861,685,855,680,278,753,468,643,961,235,957,97,236,21,439,897,561,822,658,363,856,680,996,146,562,998,130,540,410,674,523,896,524,133,492,606,418,141,178,822,455,1007,170,585,0,0,0,0,1,0]
theorem kerVals4_eq : List.ofFn (fun k : Fin 96 => (kernel4 k).val) = kerVals4 := by decide +kernel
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
theorem k4row88 : dotZ (uRowsMod.getD 88 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row89 : dotZ (uRowsMod.getD 89 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 90) (colsLen := 96) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 90) (N := 96) _ kernel4 uRowsMod kerVals4 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals4_eq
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
  · exact k4row88
  · exact k4row89

def kernel5 : Fin 96→ZMod 1009 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (38:ZMod 1009)
    else
      (if i.val < 2 then
      (792:ZMod 1009)
    else
      (848:ZMod 1009)))
    else
      (if i.val < 4 then
      (31:ZMod 1009)
    else
      (if i.val < 5 then
      (43:ZMod 1009)
    else
      (9:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (929:ZMod 1009)
    else
      (if i.val < 8 then
      (551:ZMod 1009)
    else
      (740:ZMod 1009)))
    else
      (if i.val < 10 then
      (839:ZMod 1009)
    else
      (if i.val < 11 then
      (1005:ZMod 1009)
    else
      (398:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (231:ZMod 1009)
    else
      (if i.val < 14 then
      (862:ZMod 1009)
    else
      (858:ZMod 1009)))
    else
      (if i.val < 16 then
      (447:ZMod 1009)
    else
      (if i.val < 17 then
      (892:ZMod 1009)
    else
      (406:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (380:ZMod 1009)
    else
      (if i.val < 20 then
      (143:ZMod 1009)
    else
      (282:ZMod 1009)))
    else
      (if i.val < 22 then
      (972:ZMod 1009)
    else
      (if i.val < 23 then
      (674:ZMod 1009)
    else
      (772:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (407:ZMod 1009)
    else
      (if i.val < 26 then
      (403:ZMod 1009)
    else
      (577:ZMod 1009)))
    else
      (if i.val < 28 then
      (402:ZMod 1009)
    else
      (if i.val < 29 then
      (716:ZMod 1009)
    else
      (628:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (766:ZMod 1009)
    else
      (if i.val < 32 then
      (199:ZMod 1009)
    else
      (841:ZMod 1009)))
    else
      (if i.val < 34 then
      (167:ZMod 1009)
    else
      (if i.val < 35 then
      (568:ZMod 1009)
    else
      (61:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (779:ZMod 1009)
    else
      (if i.val < 38 then
      (198:ZMod 1009)
    else
      (922:ZMod 1009)))
    else
      (if i.val < 40 then
      (670:ZMod 1009)
    else
      (if i.val < 41 then
      (683:ZMod 1009)
    else
      (780:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (364:ZMod 1009)
    else
      (if i.val < 44 then
      (43:ZMod 1009)
    else
      (1006:ZMod 1009)))
    else
      (if i.val < 46 then
      (671:ZMod 1009)
    else
      (if i.val < 47 then
      (599:ZMod 1009)
    else
      (392:ZMod 1009)))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      (284:ZMod 1009)
    else
      (if i.val < 50 then
      (821:ZMod 1009)
    else
      (46:ZMod 1009)))
    else
      (if i.val < 52 then
      (130:ZMod 1009)
    else
      (if i.val < 53 then
      (898:ZMod 1009)
    else
      (103:ZMod 1009))))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      (829:ZMod 1009)
    else
      (if i.val < 56 then
      (910:ZMod 1009)
    else
      (914:ZMod 1009)))
    else
      (if i.val < 58 then
      (795:ZMod 1009)
    else
      (if i.val < 59 then
      (325:ZMod 1009)
    else
      (610:ZMod 1009)))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      (642:ZMod 1009)
    else
      (if i.val < 62 then
      (170:ZMod 1009)
    else
      (647:ZMod 1009)))
    else
      (if i.val < 64 then
      (99:ZMod 1009)
    else
      (if i.val < 65 then
      (843:ZMod 1009)
    else
      (107:ZMod 1009))))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      (66:ZMod 1009)
    else
      (if i.val < 68 then
      (256:ZMod 1009)
    else
      (458:ZMod 1009)))
    else
      (if i.val < 70 then
      (513:ZMod 1009)
    else
      (if i.val < 71 then
      (550:ZMod 1009)
    else
      (414:ZMod 1009))))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      (291:ZMod 1009)
    else
      (if i.val < 74 then
      (604:ZMod 1009)
    else
      (340:ZMod 1009)))
    else
      (if i.val < 76 then
      (179:ZMod 1009)
    else
      (if i.val < 77 then
      (166:ZMod 1009)
    else
      (184:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (330:ZMod 1009)
    else
      (if i.val < 80 then
      (33:ZMod 1009)
    else
      (631:ZMod 1009)))
    else
      (if i.val < 82 then
      (598:ZMod 1009)
    else
      (if i.val < 83 then
      (683:ZMod 1009)
    else
      (959:ZMod 1009)))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      (324:ZMod 1009)
    else
      (if i.val < 86 then
      (552:ZMod 1009)
    else
      (47:ZMod 1009)))
    else
      (if i.val < 88 then
      (941:ZMod 1009)
    else
      (if i.val < 89 then
      (353:ZMod 1009)
    else
      (196:ZMod 1009))))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (if i.val < 92 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (if i.val < 95 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals5 : List ℕ := [38,792,848,31,43,9,929,551,740,839,1005,398,231,862,858,447,892,406,380,143,282,972,674,772,407,403,577,402,716,628,766,199,841,167,568,61,779,198,922,670,683,780,364,43,1006,671,599,392,284,821,46,130,898,103,829,910,914,795,325,610,642,170,647,99,843,107,66,256,458,513,550,414,291,604,340,179,166,184,330,33,631,598,683,959,324,552,47,941,353,196,0,0,0,0,0,1]
theorem kerVals5_eq : List.ofFn (fun k : Fin 96 => (kernel5 k).val) = kerVals5 := by decide +kernel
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
theorem k5row88 : dotZ (uRowsMod.getD 88 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row89 : dotZ (uRowsMod.getD 89 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 90) (colsLen := 96) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 90) (N := 96) _ kernel5 uRowsMod kerVals5 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals5_eq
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
  · exact k5row88
  · exact k5row89
end
end Conjectures.Erdos.P931.IntegerK20L3D8
