module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard31Kernel2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel3 : Fin 108→ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (900:ZMod 1009)
    else
      (if i.val < 2 then
      (978:ZMod 1009)
    else
      (861:ZMod 1009)))
    else
      (if i.val < 4 then
      (469:ZMod 1009)
    else
      (if i.val < 5 then
      (715:ZMod 1009)
    else
      (87:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (255:ZMod 1009)
    else
      (if i.val < 8 then
      (673:ZMod 1009)
    else
      (90:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (654:ZMod 1009)
    else
      (724:ZMod 1009))
    else
      (if i.val < 12 then
      (985:ZMod 1009)
    else
      (965:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (136:ZMod 1009)
    else
      (if i.val < 15 then
      (832:ZMod 1009)
    else
      (320:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (44:ZMod 1009)
    else
      (174:ZMod 1009))
    else
      (if i.val < 19 then
      (555:ZMod 1009)
    else
      (628:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (69:ZMod 1009)
    else
      (if i.val < 22 then
      (297:ZMod 1009)
    else
      (985:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (273:ZMod 1009)
    else
      (74:ZMod 1009))
    else
      (if i.val < 26 then
      (611:ZMod 1009)
    else
      (36:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (799:ZMod 1009)
    else
      (if i.val < 29 then
      (39:ZMod 1009)
    else
      (2:ZMod 1009)))
    else
      (if i.val < 31 then
      (876:ZMod 1009)
    else
      (if i.val < 32 then
      (659:ZMod 1009)
    else
      (108:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (778:ZMod 1009)
    else
      (if i.val < 35 then
      (41:ZMod 1009)
    else
      (495:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (18:ZMod 1009)
    else
      (383:ZMod 1009))
    else
      (if i.val < 39 then
      (630:ZMod 1009)
    else
      (460:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (700:ZMod 1009)
    else
      (if i.val < 42 then
      (769:ZMod 1009)
    else
      (1:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (566:ZMod 1009)
    else
      (516:ZMod 1009))
    else
      (if i.val < 46 then
      (881:ZMod 1009)
    else
      (195:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (656:ZMod 1009)
    else
      (if i.val < 49 then
      (235:ZMod 1009)
    else
      (462:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (145:ZMod 1009)
    else
      (620:ZMod 1009))
    else
      (if i.val < 53 then
      (743:ZMod 1009)
    else
      (391:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (668:ZMod 1009)
    else
      (if i.val < 56 then
      (48:ZMod 1009)
    else
      (652:ZMod 1009)))
    else
      (if i.val < 58 then
      (337:ZMod 1009)
    else
      (if i.val < 59 then
      (339:ZMod 1009)
    else
      (429:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (731:ZMod 1009)
    else
      (if i.val < 62 then
      (42:ZMod 1009)
    else
      (90:ZMod 1009)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (207:ZMod 1009)
    else
      (460:ZMod 1009))
    else
      (if i.val < 66 then
      (373:ZMod 1009)
    else
      (698:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (316:ZMod 1009)
    else
      (if i.val < 69 then
      (143:ZMod 1009)
    else
      (360:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (305:ZMod 1009)
    else
      (634:ZMod 1009))
    else
      (if i.val < 73 then
      (301:ZMod 1009)
    else
      (109:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (423:ZMod 1009)
    else
      (if i.val < 76 then
      (963:ZMod 1009)
    else
      (905:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (762:ZMod 1009)
    else
      (927:ZMod 1009))
    else
      (if i.val < 80 then
      (50:ZMod 1009)
    else
      (284:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (703:ZMod 1009)
    else
      (if i.val < 83 then
      (509:ZMod 1009)
    else
      (507:ZMod 1009)))
    else
      (if i.val < 85 then
      (796:ZMod 1009)
    else
      (if i.val < 86 then
      (384:ZMod 1009)
    else
      (225:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (55:ZMod 1009)
    else
      (if i.val < 89 then
      (880:ZMod 1009)
    else
      (524:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (160:ZMod 1009)
    else
      (494:ZMod 1009))
    else
      (if i.val < 93 then
      (409:ZMod 1009)
    else
      (244:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (42:ZMod 1009)
    else
      (if i.val < 96 then
      (391:ZMod 1009)
    else
      (219:ZMod 1009)))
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
      (1:ZMod 1009))))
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
def kerVals3 : List ℕ := [900,978,861,469,715,87,255,673,90,654,724,985,965,136,832,320,44,174,555,628,69,297,985,273,74,611,36,799,39,2,876,659,108,778,41,495,18,383,630,460,700,769,1,566,516,881,195,656,235,462,145,620,743,391,668,48,652,337,339,429,731,42,90,207,460,373,698,316,143,360,305,634,301,109,423,963,905,762,927,50,284,703,509,507,796,384,225,55,880,524,160,494,409,244,42,391,219,0,0,0,1,0,0,0,0,0,0,0]
theorem kerVals3_eq : List.ofFn (fun k : Fin 108 => (kernel3 k).val) = kerVals3 := by decide +kernel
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
theorem k3row88 : dotZ (uRowsMod.getD 88 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row89 : dotZ (uRowsMod.getD 89 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row90 : dotZ (uRowsMod.getD 90 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row91 : dotZ (uRowsMod.getD 91 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row92 : dotZ (uRowsMod.getD 92 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row93 : dotZ (uRowsMod.getD 93 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row94 : dotZ (uRowsMod.getD 94 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row95 : dotZ (uRowsMod.getD 95 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem k3row96 : dotZ (uRowsMod.getD 96 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 97) (N := 108) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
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
  · exact k3row88
  · exact k3row89
  · exact k3row90
  · exact k3row91
  · exact k3row92
  · exact k3row93
  · exact k3row94
  · exact k3row95
  · exact k3row96
end
end Conjectures.Erdos.P931.IntegerK21L3D9
