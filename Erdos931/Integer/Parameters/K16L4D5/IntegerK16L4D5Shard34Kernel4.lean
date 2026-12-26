module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard33Kernel3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel4 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (162:ZMod 1009)
    else
      (if i.val < 2 then
      (55:ZMod 1009)
    else
      (777:ZMod 1009)))
    else
      (if i.val < 4 then
      (511:ZMod 1009)
    else
      (if i.val < 5 then
      (709:ZMod 1009)
    else
      (2:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (89:ZMod 1009)
    else
      (if i.val < 8 then
      (351:ZMod 1009)
    else
      (385:ZMod 1009)))
    else
      (if i.val < 10 then
      (156:ZMod 1009)
    else
      (if i.val < 11 then
      (588:ZMod 1009)
    else
      (110:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (565:ZMod 1009)
    else
      (if i.val < 14 then
      (260:ZMod 1009)
    else
      (734:ZMod 1009)))
    else
      (if i.val < 16 then
      (904:ZMod 1009)
    else
      (if i.val < 17 then
      (501:ZMod 1009)
    else
      (367:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (817:ZMod 1009)
    else
      (if i.val < 20 then
      (769:ZMod 1009)
    else
      (917:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (24:ZMod 1009)
    else
      (411:ZMod 1009))
    else
      (if i.val < 24 then
      (986:ZMod 1009)
    else
      (270:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (487:ZMod 1009)
    else
      (if i.val < 27 then
      (841:ZMod 1009)
    else
      (888:ZMod 1009)))
    else
      (if i.val < 29 then
      (679:ZMod 1009)
    else
      (if i.val < 30 then
      (198:ZMod 1009)
    else
      (661:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (895:ZMod 1009)
    else
      (if i.val < 33 then
      (356:ZMod 1009)
    else
      (831:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (173:ZMod 1009)
    else
      (282:ZMod 1009))
    else
      (if i.val < 37 then
      (99:ZMod 1009)
    else
      (772:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (392:ZMod 1009)
    else
      (if i.val < 40 then
      (410:ZMod 1009)
    else
      (642:ZMod 1009)))
    else
      (if i.val < 42 then
      (277:ZMod 1009)
    else
      (if i.val < 43 then
      (831:ZMod 1009)
    else
      (863:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (531:ZMod 1009)
    else
      (if i.val < 46 then
      (793:ZMod 1009)
    else
      (852:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (779:ZMod 1009)
    else
      (998:ZMod 1009))
    else
      (if i.val < 50 then
      (988:ZMod 1009)
    else
      (127:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (194:ZMod 1009)
    else
      (if i.val < 53 then
      (1007:ZMod 1009)
    else
      (231:ZMod 1009)))
    else
      (if i.val < 55 then
      (508:ZMod 1009)
    else
      (if i.val < 56 then
      (839:ZMod 1009)
    else
      (966:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (95:ZMod 1009)
    else
      (if i.val < 59 then
      (713:ZMod 1009)
    else
      (411:ZMod 1009)))
    else
      (if i.val < 61 then
      (374:ZMod 1009)
    else
      (if i.val < 62 then
      (437:ZMod 1009)
    else
      (884:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (313:ZMod 1009)
    else
      (if i.val < 65 then
      (780:ZMod 1009)
    else
      (628:ZMod 1009)))
    else
      (if i.val < 67 then
      (459:ZMod 1009)
    else
      (if i.val < 68 then
      (275:ZMod 1009)
    else
      (899:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (648:ZMod 1009)
    else
      (if i.val < 71 then
      (508:ZMod 1009)
    else
      (824:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (123:ZMod 1009)
    else
      (227:ZMod 1009))
    else
      (if i.val < 75 then
      (757:ZMod 1009)
    else
      (564:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (902:ZMod 1009)
    else
      (if i.val < 78 then
      (749:ZMod 1009)
    else
      (28:ZMod 1009)))
    else
      (if i.val < 80 then
      (452:ZMod 1009)
    else
      (if i.val < 81 then
      (899:ZMod 1009)
    else
      (976:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (902:ZMod 1009)
    else
      (if i.val < 84 then
      (191:ZMod 1009)
    else
      (925:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (698:ZMod 1009)
    else
      (364:ZMod 1009))
    else
      (if i.val < 88 then
      (864:ZMod 1009)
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
      (669:ZMod 1009)))
    else
      (if i.val < 93 then
      (740:ZMod 1009)
    else
      (if i.val < 94 then
      (708:ZMod 1009)
    else
      (1000:ZMod 1009))))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      (908:ZMod 1009)
    else
      (if i.val < 97 then
      (276:ZMod 1009)
    else
      (952:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals4 : List ℕ := [162,55,777,511,709,2,89,351,385,156,588,110,565,260,734,904,501,367,817,769,917,24,411,986,270,487,841,888,679,198,661,895,356,831,173,282,99,772,392,410,642,277,831,863,531,793,852,779,998,988,127,194,1007,231,508,839,966,95,713,411,374,437,884,313,780,628,459,275,899,648,508,824,123,227,757,564,902,749,28,452,899,976,902,191,925,698,364,864,0,0,0,669,740,708,1000,908,276,952,1,0,1,0]
theorem kerVals4_eq : List.ofFn (fun k : Fin 102 => (kernel4 k).val) = kerVals4 := by decide +kernel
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
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 96) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 96) (N := 102) _ kernel4 uRowsMod kerVals4 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals4_eq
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
end
end Conjectures.Erdos.P931.IntegerK16L4D5
