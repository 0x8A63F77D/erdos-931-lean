module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard30Kernel0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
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

def kernel5 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (936:ZMod 1009)
    else
      (if i.val < 2 then
      (272:ZMod 1009)
    else
      (477:ZMod 1009)))
    else
      (if i.val < 4 then
      (643:ZMod 1009)
    else
      (if i.val < 5 then
      (383:ZMod 1009)
    else
      (124:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (353:ZMod 1009)
    else
      (if i.val < 8 then
      (451:ZMod 1009)
    else
      (136:ZMod 1009)))
    else
      (if i.val < 10 then
      (9:ZMod 1009)
    else
      (if i.val < 11 then
      (865:ZMod 1009)
    else
      (673:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (329:ZMod 1009)
    else
      (if i.val < 14 then
      (160:ZMod 1009)
    else
      (424:ZMod 1009)))
    else
      (if i.val < 16 then
      (730:ZMod 1009)
    else
      (if i.val < 17 then
      (261:ZMod 1009)
    else
      (757:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (863:ZMod 1009)
    else
      (if i.val < 20 then
      (568:ZMod 1009)
    else
      (957:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (261:ZMod 1009)
    else
      (240:ZMod 1009))
    else
      (if i.val < 24 then
      (913:ZMod 1009)
    else
      (147:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (518:ZMod 1009)
    else
      (if i.val < 27 then
      (799:ZMod 1009)
    else
      (906:ZMod 1009)))
    else
      (if i.val < 29 then
      (202:ZMod 1009)
    else
      (if i.val < 30 then
      (969:ZMod 1009)
    else
      (351:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (335:ZMod 1009)
    else
      (if i.val < 33 then
      (158:ZMod 1009)
    else
      (159:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (578:ZMod 1009)
    else
      (28:ZMod 1009))
    else
      (if i.val < 37 then
      (698:ZMod 1009)
    else
      (126:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (978:ZMod 1009)
    else
      (if i.val < 40 then
      (280:ZMod 1009)
    else
      (492:ZMod 1009)))
    else
      (if i.val < 42 then
      (461:ZMod 1009)
    else
      (if i.val < 43 then
      (588:ZMod 1009)
    else
      (569:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (80:ZMod 1009)
    else
      (if i.val < 46 then
      (824:ZMod 1009)
    else
      (355:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (494:ZMod 1009)
    else
      (89:ZMod 1009))
    else
      (if i.val < 50 then
      (427:ZMod 1009)
    else
      (421:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (94:ZMod 1009)
    else
      (if i.val < 53 then
      (749:ZMod 1009)
    else
      (433:ZMod 1009)))
    else
      (if i.val < 55 then
      (523:ZMod 1009)
    else
      (if i.val < 56 then
      (518:ZMod 1009)
    else
      (828:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (357:ZMod 1009)
    else
      (if i.val < 59 then
      (806:ZMod 1009)
    else
      (343:ZMod 1009)))
    else
      (if i.val < 61 then
      (628:ZMod 1009)
    else
      (if i.val < 62 then
      (5:ZMod 1009)
    else
      (819:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (233:ZMod 1009)
    else
      (if i.val < 65 then
      (989:ZMod 1009)
    else
      (221:ZMod 1009)))
    else
      (if i.val < 67 then
      (742:ZMod 1009)
    else
      (if i.val < 68 then
      (737:ZMod 1009)
    else
      (745:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (901:ZMod 1009)
    else
      (if i.val < 71 then
      (180:ZMod 1009)
    else
      (980:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (194:ZMod 1009)
    else
      (652:ZMod 1009))
    else
      (if i.val < 75 then
      (179:ZMod 1009)
    else
      (218:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (689:ZMod 1009)
    else
      (if i.val < 78 then
      (413:ZMod 1009)
    else
      (296:ZMod 1009)))
    else
      (if i.val < 80 then
      (887:ZMod 1009)
    else
      (if i.val < 81 then
      (615:ZMod 1009)
    else
      (94:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (858:ZMod 1009)
    else
      (if i.val < 84 then
      (287:ZMod 1009)
    else
      (719:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (853:ZMod 1009)
    else
      (881:ZMod 1009))
    else
      (if i.val < 88 then
      (307:ZMod 1009)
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
      (574:ZMod 1009)))
    else
      (if i.val < 93 then
      (31:ZMod 1009)
    else
      (if i.val < 94 then
      (457:ZMod 1009)
    else
      (182:ZMod 1009))))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      (297:ZMod 1009)
    else
      (if i.val < 97 then
      (862:ZMod 1009)
    else
      (653:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (36:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals5 : List ℕ := [936,272,477,643,383,124,353,451,136,9,865,673,329,160,424,730,261,757,863,568,957,261,240,913,147,518,799,906,202,969,351,335,158,159,578,28,698,126,978,280,492,461,588,569,80,824,355,494,89,427,421,94,749,433,523,518,828,357,806,343,628,5,819,233,989,221,742,737,745,901,180,980,194,652,179,218,689,413,296,887,615,94,858,287,719,853,881,307,0,0,0,574,31,457,182,297,862,653,36,0,0,1]
theorem kerVals5_eq : List.ofFn (fun k : Fin 102 => (kernel5 k).val) = kerVals5 := by decide +kernel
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
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 96) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 96) (N := 102) _ kernel5 uRowsMod kerVals5 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals5_eq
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
end
end Conjectures.Erdos.P931.IntegerK16L4D5
