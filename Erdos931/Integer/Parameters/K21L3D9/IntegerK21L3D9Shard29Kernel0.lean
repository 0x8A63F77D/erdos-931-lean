module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard28ModAssembly

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (284:ZMod 1009)
    else
      (if i.val < 2 then
      (598:ZMod 1009)
    else
      (975:ZMod 1009)))
    else
      (if i.val < 4 then
      (301:ZMod 1009)
    else
      (if i.val < 5 then
      (205:ZMod 1009)
    else
      (238:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (153:ZMod 1009)
    else
      (if i.val < 8 then
      (903:ZMod 1009)
    else
      (206:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (186:ZMod 1009)
    else
      (560:ZMod 1009))
    else
      (if i.val < 12 then
      (77:ZMod 1009)
    else
      (203:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (221:ZMod 1009)
    else
      (if i.val < 15 then
      (826:ZMod 1009)
    else
      (413:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (285:ZMod 1009)
    else
      (529:ZMod 1009))
    else
      (if i.val < 19 then
      (851:ZMod 1009)
    else
      (944:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (50:ZMod 1009)
    else
      (if i.val < 22 then
      (924:ZMod 1009)
    else
      (179:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (953:ZMod 1009)
    else
      (143:ZMod 1009))
    else
      (if i.val < 26 then
      (793:ZMod 1009)
    else
      (805:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (724:ZMod 1009)
    else
      (if i.val < 29 then
      (715:ZMod 1009)
    else
      (41:ZMod 1009)))
    else
      (if i.val < 31 then
      (609:ZMod 1009)
    else
      (if i.val < 32 then
      (725:ZMod 1009)
    else
      (498:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (519:ZMod 1009)
    else
      (if i.val < 35 then
      (361:ZMod 1009)
    else
      (530:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (43:ZMod 1009)
    else
      (582:ZMod 1009))
    else
      (if i.val < 39 then
      (673:ZMod 1009)
    else
      (437:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (146:ZMod 1009)
    else
      (if i.val < 42 then
      (663:ZMod 1009)
    else
      (34:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (747:ZMod 1009)
    else
      (554:ZMod 1009))
    else
      (if i.val < 46 then
      (717:ZMod 1009)
    else
      (859:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (745:ZMod 1009)
    else
      (if i.val < 49 then
      (817:ZMod 1009)
    else
      (862:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (583:ZMod 1009)
    else
      (765:ZMod 1009))
    else
      (if i.val < 53 then
      (275:ZMod 1009)
    else
      (667:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (692:ZMod 1009)
    else
      (if i.val < 56 then
      (689:ZMod 1009)
    else
      (594:ZMod 1009)))
    else
      (if i.val < 58 then
      (495:ZMod 1009)
    else
      (if i.val < 59 then
      (547:ZMod 1009)
    else
      (853:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (409:ZMod 1009)
    else
      (if i.val < 62 then
      (326:ZMod 1009)
    else
      (775:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (309:ZMod 1009)
    else
      (537:ZMod 1009))
    else
      (if i.val < 66 then
      (90:ZMod 1009)
    else
      (583:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (995:ZMod 1009)
    else
      (if i.val < 69 then
      (927:ZMod 1009)
    else
      (959:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (777:ZMod 1009)
    else
      (618:ZMod 1009))
    else
      (if i.val < 73 then
      (769:ZMod 1009)
    else
      (719:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (350:ZMod 1009)
    else
      (if i.val < 76 then
      (528:ZMod 1009)
    else
      (715:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (257:ZMod 1009)
    else
      (556:ZMod 1009))
    else
      (if i.val < 80 then
      (844:ZMod 1009)
    else
      (377:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (956:ZMod 1009)
    else
      (if i.val < 83 then
      (787:ZMod 1009)
    else
      (173:ZMod 1009)))
    else
      (if i.val < 85 then
      (858:ZMod 1009)
    else
      (if i.val < 86 then
      (594:ZMod 1009)
    else
      (422:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (666:ZMod 1009)
    else
      (if i.val < 89 then
      (888:ZMod 1009)
    else
      (109:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (7:ZMod 1009)
    else
      (977:ZMod 1009))
    else
      (if i.val < 93 then
      (621:ZMod 1009)
    else
      (24:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (690:ZMod 1009)
    else
      (if i.val < 96 then
      (132:ZMod 1009)
    else
      (73:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (1:ZMod 1009)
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
      (0:ZMod 1009))))))))
def kerVals0 : List ℕ := [284,598,975,301,205,238,153,903,206,186,560,77,203,221,826,413,285,529,851,944,50,924,179,953,143,793,805,724,715,41,609,725,498,519,361,530,43,582,673,437,146,663,34,747,554,717,859,745,817,862,583,765,275,667,692,689,594,495,547,853,409,326,775,309,537,90,583,995,927,959,777,618,769,719,350,528,715,257,556,844,377,956,787,173,858,594,422,666,888,109,7,977,621,24,690,132,73,1,0,0,0,0,0,0,0,0,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 108 => (kernel0 k).val) = kerVals0 := by decide +kernel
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
theorem k0row88 : dotZ (uRowsMod.getD 88 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row89 : dotZ (uRowsMod.getD 89 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row90 : dotZ (uRowsMod.getD 90 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row91 : dotZ (uRowsMod.getD 91 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row92 : dotZ (uRowsMod.getD 92 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row93 : dotZ (uRowsMod.getD 93 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row94 : dotZ (uRowsMod.getD 94 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row95 : dotZ (uRowsMod.getD 95 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem k0row96 : dotZ (uRowsMod.getD 96 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
  · exact k0row88
  · exact k0row89
  · exact k0row90
  · exact k0row91
  · exact k0row92
  · exact k0row93
  · exact k0row94
  · exact k0row95
  · exact k0row96
end
end Conjectures.Erdos.P931.IntegerK21L3D9
