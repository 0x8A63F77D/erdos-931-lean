module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard29Kernel0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel4 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (360:ZMod 1009)
    else
      (if i.val < 2 then
      (988:ZMod 1009)
    else
      (155:ZMod 1009)))
    else
      (if i.val < 4 then
      (662:ZMod 1009)
    else
      (if i.val < 5 then
      (763:ZMod 1009)
    else
      (921:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (862:ZMod 1009)
    else
      (if i.val < 8 then
      (815:ZMod 1009)
    else
      (318:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (17:ZMod 1009)
    else
      (28:ZMod 1009))
    else
      (if i.val < 12 then
      (598:ZMod 1009)
    else
      (499:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (589:ZMod 1009)
    else
      (if i.val < 15 then
      (828:ZMod 1009)
    else
      (889:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (61:ZMod 1009)
    else
      (574:ZMod 1009))
    else
      (if i.val < 19 then
      (39:ZMod 1009)
    else
      (284:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (395:ZMod 1009)
    else
      (if i.val < 22 then
      (973:ZMod 1009)
    else
      (632:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (616:ZMod 1009)
    else
      (365:ZMod 1009))
    else
      (if i.val < 26 then
      (689:ZMod 1009)
    else
      (939:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (583:ZMod 1009)
    else
      (if i.val < 29 then
      (400:ZMod 1009)
    else
      (233:ZMod 1009)))
    else
      (if i.val < 31 then
      (834:ZMod 1009)
    else
      (if i.val < 32 then
      (118:ZMod 1009)
    else
      (474:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (577:ZMod 1009)
    else
      (if i.val < 35 then
      (810:ZMod 1009)
    else
      (311:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (502:ZMod 1009)
    else
      (835:ZMod 1009))
    else
      (if i.val < 39 then
      (129:ZMod 1009)
    else
      (742:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (321:ZMod 1009)
    else
      (if i.val < 42 then
      (926:ZMod 1009)
    else
      (284:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (556:ZMod 1009)
    else
      (841:ZMod 1009))
    else
      (if i.val < 46 then
      (382:ZMod 1009)
    else
      (749:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (228:ZMod 1009)
    else
      (if i.val < 49 then
      (912:ZMod 1009)
    else
      (942:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (801:ZMod 1009)
    else
      (733:ZMod 1009))
    else
      (if i.val < 53 then
      (404:ZMod 1009)
    else
      (347:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (901:ZMod 1009)
    else
      (if i.val < 56 then
      (424:ZMod 1009)
    else
      (688:ZMod 1009)))
    else
      (if i.val < 58 then
      (19:ZMod 1009)
    else
      (if i.val < 59 then
      (186:ZMod 1009)
    else
      (490:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (663:ZMod 1009)
    else
      (if i.val < 62 then
      (295:ZMod 1009)
    else
      (447:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (223:ZMod 1009)
    else
      (541:ZMod 1009))
    else
      (if i.val < 66 then
      (538:ZMod 1009)
    else
      (728:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (586:ZMod 1009)
    else
      (if i.val < 69 then
      (81:ZMod 1009)
    else
      (985:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (426:ZMod 1009)
    else
      (426:ZMod 1009))
    else
      (if i.val < 73 then
      (755:ZMod 1009)
    else
      (300:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (319:ZMod 1009)
    else
      (if i.val < 76 then
      (379:ZMod 1009)
    else
      (208:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (705:ZMod 1009)
    else
      (275:ZMod 1009))
    else
      (if i.val < 80 then
      (790:ZMod 1009)
    else
      (804:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (513:ZMod 1009)
    else
      (if i.val < 83 then
      (949:ZMod 1009)
    else
      (111:ZMod 1009)))
    else
      (if i.val < 85 then
      (673:ZMod 1009)
    else
      (if i.val < 86 then
      (390:ZMod 1009)
    else
      (653:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (537:ZMod 1009)
    else
      (if i.val < 89 then
      (51:ZMod 1009)
    else
      (956:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (358:ZMod 1009)
    else
      (542:ZMod 1009))
    else
      (if i.val < 93 then
      (328:ZMod 1009)
    else
      (118:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (633:ZMod 1009)
    else
      (if i.val < 96 then
      (481:ZMod 1009)
    else
      (546:ZMod 1009)))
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
      (1:ZMod 1009)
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
def kerVals4 : List ℕ := [360,988,155,662,763,921,862,815,318,17,28,598,499,589,828,889,61,574,39,284,395,973,632,616,365,689,939,583,400,233,834,118,474,577,810,311,502,835,129,742,321,926,284,556,841,382,749,228,912,942,801,733,404,347,901,424,688,19,186,490,663,295,447,223,541,538,728,586,81,985,426,426,755,300,319,379,208,705,275,790,804,513,949,111,673,390,653,537,51,956,358,542,328,118,633,481,546,0,0,0,0,1,0,0,0,0,0,0]
theorem kerVals4_eq : List.ofFn (fun k : Fin 108 => (kernel4 k).val) = kerVals4 := by decide +kernel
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
theorem k4row90 : dotZ (uRowsMod.getD 90 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row91 : dotZ (uRowsMod.getD 91 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row92 : dotZ (uRowsMod.getD 92 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row93 : dotZ (uRowsMod.getD 93 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row94 : dotZ (uRowsMod.getD 94 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row95 : dotZ (uRowsMod.getD 95 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem k4row96 : dotZ (uRowsMod.getD 96 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel4 uRowsMod kerVals4 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals4_eq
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
  · exact k4row90
  · exact k4row91
  · exact k4row92
  · exact k4row93
  · exact k4row94
  · exact k4row95
  · exact k4row96

def kernel5 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (608:ZMod 1009)
    else
      (if i.val < 2 then
      (846:ZMod 1009)
    else
      (770:ZMod 1009)))
    else
      (if i.val < 4 then
      (217:ZMod 1009)
    else
      (if i.val < 5 then
      (300:ZMod 1009)
    else
      (275:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (25:ZMod 1009)
    else
      (if i.val < 8 then
      (530:ZMod 1009)
    else
      (769:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (828:ZMod 1009)
    else
      (169:ZMod 1009))
    else
      (if i.val < 12 then
      (13:ZMod 1009)
    else
      (874:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (384:ZMod 1009)
    else
      (if i.val < 15 then
      (626:ZMod 1009)
    else
      (4:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (506:ZMod 1009)
    else
      (576:ZMod 1009))
    else
      (if i.val < 19 then
      (448:ZMod 1009)
    else
      (187:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (47:ZMod 1009)
    else
      (if i.val < 22 then
      (796:ZMod 1009)
    else
      (502:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (381:ZMod 1009)
    else
      (442:ZMod 1009))
    else
      (if i.val < 26 then
      (517:ZMod 1009)
    else
      (69:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (41:ZMod 1009)
    else
      (if i.val < 29 then
      (996:ZMod 1009)
    else
      (309:ZMod 1009)))
    else
      (if i.val < 31 then
      (620:ZMod 1009)
    else
      (if i.val < 32 then
      (362:ZMod 1009)
    else
      (732:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (322:ZMod 1009)
    else
      (if i.val < 35 then
      (411:ZMod 1009)
    else
      (293:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (685:ZMod 1009)
    else
      (234:ZMod 1009))
    else
      (if i.val < 39 then
      (36:ZMod 1009)
    else
      (84:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (165:ZMod 1009)
    else
      (if i.val < 42 then
      (382:ZMod 1009)
    else
      (337:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (608:ZMod 1009)
    else
      (167:ZMod 1009))
    else
      (if i.val < 46 then
      (328:ZMod 1009)
    else
      (269:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (764:ZMod 1009)
    else
      (if i.val < 49 then
      (138:ZMod 1009)
    else
      (944:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (383:ZMod 1009)
    else
      (132:ZMod 1009))
    else
      (if i.val < 53 then
      (941:ZMod 1009)
    else
      (866:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (308:ZMod 1009)
    else
      (if i.val < 56 then
      (603:ZMod 1009)
    else
      (379:ZMod 1009)))
    else
      (if i.val < 58 then
      (744:ZMod 1009)
    else
      (if i.val < 59 then
      (505:ZMod 1009)
    else
      (46:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (363:ZMod 1009)
    else
      (if i.val < 62 then
      (569:ZMod 1009)
    else
      (855:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (956:ZMod 1009)
    else
      (176:ZMod 1009))
    else
      (if i.val < 66 then
      (621:ZMod 1009)
    else
      (879:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (339:ZMod 1009)
    else
      (if i.val < 69 then
      (112:ZMod 1009)
    else
      (927:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (843:ZMod 1009)
    else
      (359:ZMod 1009))
    else
      (if i.val < 73 then
      (692:ZMod 1009)
    else
      (843:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (682:ZMod 1009)
    else
      (if i.val < 76 then
      (782:ZMod 1009)
    else
      (113:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (41:ZMod 1009)
    else
      (357:ZMod 1009))
    else
      (if i.val < 80 then
      (650:ZMod 1009)
    else
      (833:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (652:ZMod 1009)
    else
      (if i.val < 83 then
      (983:ZMod 1009)
    else
      (961:ZMod 1009)))
    else
      (if i.val < 85 then
      (652:ZMod 1009)
    else
      (if i.val < 86 then
      (314:ZMod 1009)
    else
      (613:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (732:ZMod 1009)
    else
      (if i.val < 89 then
      (102:ZMod 1009)
    else
      (73:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (191:ZMod 1009)
    else
      (405:ZMod 1009))
    else
      (if i.val < 93 then
      (488:ZMod 1009)
    else
      (981:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (310:ZMod 1009)
    else
      (if i.val < 96 then
      (943:ZMod 1009)
    else
      (367:ZMod 1009)))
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
      (1:ZMod 1009)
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
def kerVals5 : List ℕ := [608,846,770,217,300,275,25,530,769,828,169,13,874,384,626,4,506,576,448,187,47,796,502,381,442,517,69,41,996,309,620,362,732,322,411,293,685,234,36,84,165,382,337,608,167,328,269,764,138,944,383,132,941,866,308,603,379,744,505,46,363,569,855,956,176,621,879,339,112,927,843,359,692,843,682,782,113,41,357,650,833,652,983,961,652,314,613,732,102,73,191,405,488,981,310,943,367,0,0,0,0,0,1,0,0,0,0,0]
theorem kerVals5_eq : List.ofFn (fun k : Fin 108 => (kernel5 k).val) = kerVals5 := by decide +kernel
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
theorem k5row90 : dotZ (uRowsMod.getD 90 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row91 : dotZ (uRowsMod.getD 91 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row92 : dotZ (uRowsMod.getD 92 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row93 : dotZ (uRowsMod.getD 93 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row94 : dotZ (uRowsMod.getD 94 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row95 : dotZ (uRowsMod.getD 95 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row96 : dotZ (uRowsMod.getD 96 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel5 uRowsMod kerVals5 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals5_eq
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
  · exact k5row90
  · exact k5row91
  · exact k5row92
  · exact k5row93
  · exact k5row94
  · exact k5row95
  · exact k5row96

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

def kernel7 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (649:ZMod 1009)
    else
      (if i.val < 2 then
      (446:ZMod 1009)
    else
      (457:ZMod 1009)))
    else
      (if i.val < 4 then
      (597:ZMod 1009)
    else
      (if i.val < 5 then
      (496:ZMod 1009)
    else
      (31:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (951:ZMod 1009)
    else
      (if i.val < 8 then
      (929:ZMod 1009)
    else
      (10:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (711:ZMod 1009)
    else
      (18:ZMod 1009))
    else
      (if i.val < 12 then
      (447:ZMod 1009)
    else
      (355:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (654:ZMod 1009)
    else
      (if i.val < 15 then
      (309:ZMod 1009)
    else
      (708:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (113:ZMod 1009)
    else
      (333:ZMod 1009))
    else
      (if i.val < 19 then
      (434:ZMod 1009)
    else
      (673:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (493:ZMod 1009)
    else
      (if i.val < 22 then
      (158:ZMod 1009)
    else
      (930:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (638:ZMod 1009)
    else
      (376:ZMod 1009))
    else
      (if i.val < 26 then
      (42:ZMod 1009)
    else
      (922:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (319:ZMod 1009)
    else
      (if i.val < 29 then
      (307:ZMod 1009)
    else
      (949:ZMod 1009)))
    else
      (if i.val < 31 then
      (489:ZMod 1009)
    else
      (if i.val < 32 then
      (210:ZMod 1009)
    else
      (650:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (471:ZMod 1009)
    else
      (if i.val < 35 then
      (175:ZMod 1009)
    else
      (444:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (74:ZMod 1009)
    else
      (290:ZMod 1009))
    else
      (if i.val < 39 then
      (544:ZMod 1009)
    else
      (678:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (358:ZMod 1009)
    else
      (if i.val < 42 then
      (770:ZMod 1009)
    else
      (830:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (466:ZMod 1009)
    else
      (734:ZMod 1009))
    else
      (if i.val < 46 then
      (450:ZMod 1009)
    else
      (974:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (760:ZMod 1009)
    else
      (if i.val < 49 then
      (523:ZMod 1009)
    else
      (546:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (899:ZMod 1009)
    else
      (222:ZMod 1009))
    else
      (if i.val < 53 then
      (688:ZMod 1009)
    else
      (784:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (941:ZMod 1009)
    else
      (if i.val < 56 then
      (45:ZMod 1009)
    else
      (975:ZMod 1009)))
    else
      (if i.val < 58 then
      (115:ZMod 1009)
    else
      (if i.val < 59 then
      (112:ZMod 1009)
    else
      (439:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (1004:ZMod 1009)
    else
      (if i.val < 62 then
      (737:ZMod 1009)
    else
      (707:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (366:ZMod 1009)
    else
      (928:ZMod 1009))
    else
      (if i.val < 66 then
      (971:ZMod 1009)
    else
      (73:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (386:ZMod 1009)
    else
      (if i.val < 69 then
      (776:ZMod 1009)
    else
      (1007:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (602:ZMod 1009)
    else
      (905:ZMod 1009))
    else
      (if i.val < 73 then
      (889:ZMod 1009)
    else
      (985:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (392:ZMod 1009)
    else
      (if i.val < 76 then
      (937:ZMod 1009)
    else
      (32:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (300:ZMod 1009)
    else
      (683:ZMod 1009))
    else
      (if i.val < 80 then
      (403:ZMod 1009)
    else
      (968:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (119:ZMod 1009)
    else
      (if i.val < 83 then
      (848:ZMod 1009)
    else
      (485:ZMod 1009)))
    else
      (if i.val < 85 then
      (524:ZMod 1009)
    else
      (if i.val < 86 then
      (956:ZMod 1009)
    else
      (36:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (832:ZMod 1009)
    else
      (if i.val < 89 then
      (776:ZMod 1009)
    else
      (953:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (403:ZMod 1009)
    else
      (655:ZMod 1009))
    else
      (if i.val < 93 then
      (910:ZMod 1009)
    else
      (870:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (389:ZMod 1009)
    else
      (if i.val < 96 then
      (448:ZMod 1009)
    else
      (15:ZMod 1009)))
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
      (1:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals7 : List ℕ := [649,446,457,597,496,31,951,929,10,711,18,447,355,654,309,708,113,333,434,673,493,158,930,638,376,42,922,319,307,949,489,210,650,471,175,444,74,290,544,678,358,770,830,466,734,450,974,760,523,546,899,222,688,784,941,45,975,115,112,439,1004,737,707,366,928,971,73,386,776,1007,602,905,889,985,392,937,32,300,683,403,968,119,848,485,524,956,36,832,776,953,403,655,910,870,389,448,15,0,0,0,0,0,0,0,1,0,0,0]
theorem kerVals7_eq : List.ofFn (fun k : Fin 108 => (kernel7 k).val) = kerVals7 := by decide +kernel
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
theorem k7row88 : dotZ (uRowsMod.getD 88 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row89 : dotZ (uRowsMod.getD 89 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row90 : dotZ (uRowsMod.getD 90 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row91 : dotZ (uRowsMod.getD 91 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row92 : dotZ (uRowsMod.getD 92 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row93 : dotZ (uRowsMod.getD 93 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row94 : dotZ (uRowsMod.getD 94 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row95 : dotZ (uRowsMod.getD 95 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem k7row96 : dotZ (uRowsMod.getD 96 []) kerVals7 % 1009 = 0 := by decide +kernel
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel7 uRowsMod kerVals7 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals7_eq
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
  · exact k7row88
  · exact k7row89
  · exact k7row90
  · exact k7row91
  · exact k7row92
  · exact k7row93
  · exact k7row94
  · exact k7row95
  · exact k7row96
end
end Conjectures.Erdos.P931.IntegerK21L3D9
