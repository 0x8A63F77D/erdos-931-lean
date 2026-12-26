module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard34Kernel6

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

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
