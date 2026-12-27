module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard29ModAssembly

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (579:ZMod 1009)
    else
      (if i.val < 2 then
      (656:ZMod 1009)
    else
      (428:ZMod 1009)))
    else
      (if i.val < 4 then
      (914:ZMod 1009)
    else
      (if i.val < 5 then
      (793:ZMod 1009)
    else
      (595:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (638:ZMod 1009)
    else
      (if i.val < 8 then
      (968:ZMod 1009)
    else
      (204:ZMod 1009)))
    else
      (if i.val < 10 then
      (34:ZMod 1009)
    else
      (if i.val < 11 then
      (959:ZMod 1009)
    else
      (954:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (350:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (706:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (410:ZMod 1009)
    else
      (if i.val < 27 then
      (634:ZMod 1009)
    else
      (494:ZMod 1009)))
    else
      (if i.val < 29 then
      (440:ZMod 1009)
    else
      (if i.val < 30 then
      (541:ZMod 1009)
    else
      (799:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (5:ZMod 1009)
    else
      (if i.val < 33 then
      (905:ZMod 1009)
    else
      (111:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (if i.val < 40 then
      (890:ZMod 1009)
    else
      (743:ZMod 1009)))
    else
      (if i.val < 42 then
      (146:ZMod 1009)
    else
      (if i.val < 43 then
      (832:ZMod 1009)
    else
      (381:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (56:ZMod 1009)
    else
      (if i.val < 46 then
      (460:ZMod 1009)
    else
      (917:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (589:ZMod 1009)
    else
      (156:ZMod 1009))
    else
      (if i.val < 50 then
      (658:ZMod 1009)
    else
      (634:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (601:ZMod 1009)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (318:ZMod 1009)
    else
      (if i.val < 65 then
      (511:ZMod 1009)
    else
      (489:ZMod 1009)))
    else
      (if i.val < 67 then
      (542:ZMod 1009)
    else
      (if i.val < 68 then
      (620:ZMod 1009)
    else
      (465:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (135:ZMod 1009)
    else
      (if i.val < 71 then
      (120:ZMod 1009)
    else
      (950:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (895:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (34:ZMod 1009)))
    else
      (if i.val < 80 then
      (105:ZMod 1009)
    else
      (if i.val < 81 then
      (770:ZMod 1009)
    else
      (942:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (796:ZMod 1009)
    else
      (if i.val < 84 then
      (290:ZMod 1009)
    else
      (973:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (46:ZMod 1009)
    else
      (597:ZMod 1009))
    else
      (if i.val < 88 then
      (491:ZMod 1009)
    else
      (1:ZMod 1009)))))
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
      (0:ZMod 1009)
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
def kerVals0 : List ℕ := [579,656,428,914,793,595,638,968,204,34,959,954,350,0,0,0,0,0,0,0,0,0,0,0,706,410,634,494,440,541,799,5,905,111,0,0,0,0,0,890,743,146,832,381,56,460,917,589,156,658,634,601,0,0,0,0,0,0,0,0,0,0,0,318,511,489,542,620,465,135,120,950,895,0,0,0,0,0,34,105,770,942,796,290,973,46,597,491,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 102 => (kernel0 k).val) = kerVals0 := by decide +kernel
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
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 96) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 96) (N := 102) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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

def kernel1 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (159:ZMod 1009)
    else
      (if i.val < 2 then
      (371:ZMod 1009)
    else
      (553:ZMod 1009)))
    else
      (if i.val < 4 then
      (911:ZMod 1009)
    else
      (if i.val < 5 then
      (908:ZMod 1009)
    else
      (371:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (854:ZMod 1009)
    else
      (if i.val < 8 then
      (546:ZMod 1009)
    else
      (484:ZMod 1009)))
    else
      (if i.val < 10 then
      (683:ZMod 1009)
    else
      (if i.val < 11 then
      (558:ZMod 1009)
    else
      (850:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (824:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (559:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (145:ZMod 1009)
    else
      (if i.val < 27 then
      (886:ZMod 1009)
    else
      (240:ZMod 1009)))
    else
      (if i.val < 29 then
      (725:ZMod 1009)
    else
      (if i.val < 30 then
      (406:ZMod 1009)
    else
      (355:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (711:ZMod 1009)
    else
      (if i.val < 33 then
      (90:ZMod 1009)
    else
      (928:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (if i.val < 40 then
      (372:ZMod 1009)
    else
      (590:ZMod 1009)))
    else
      (if i.val < 42 then
      (253:ZMod 1009)
    else
      (if i.val < 43 then
      (61:ZMod 1009)
    else
      (892:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (498:ZMod 1009)
    else
      (if i.val < 46 then
      (42:ZMod 1009)
    else
      (632:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (24:ZMod 1009)
    else
      (204:ZMod 1009))
    else
      (if i.val < 50 then
      (578:ZMod 1009)
    else
      (3:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (896:ZMod 1009)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (940:ZMod 1009)
    else
      (if i.val < 65 then
      (815:ZMod 1009)
    else
      (953:ZMod 1009)))
    else
      (if i.val < 67 then
      (935:ZMod 1009)
    else
      (if i.val < 68 then
      (912:ZMod 1009)
    else
      (130:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (92:ZMod 1009)
    else
      (if i.val < 71 then
      (536:ZMod 1009)
    else
      (405:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (336:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (870:ZMod 1009)))
    else
      (if i.val < 80 then
      (302:ZMod 1009)
    else
      (if i.val < 81 then
      (988:ZMod 1009)
    else
      (650:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (308:ZMod 1009)
    else
      (if i.val < 84 then
      (642:ZMod 1009)
    else
      (2:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (302:ZMod 1009)
    else
      (653:ZMod 1009))
    else
      (if i.val < 88 then
      (327:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (1:ZMod 1009)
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
      (0:ZMod 1009)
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
def kerVals1 : List ℕ := [159,371,553,911,908,371,854,546,484,683,558,850,824,0,0,0,0,0,0,0,0,0,0,0,559,145,886,240,725,406,355,711,90,928,0,0,0,0,0,372,590,253,61,892,498,42,632,24,204,578,3,896,0,0,0,0,0,0,0,0,0,0,0,940,815,953,935,912,130,92,536,405,336,0,0,0,0,0,870,302,988,650,308,642,2,302,653,327,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
theorem kerVals1_eq : List.ofFn (fun k : Fin 102 => (kernel1 k).val) = kerVals1 := by decide +kernel
theorem k1row0 : dotZ (uRowsMod.getD 0 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row1 : dotZ (uRowsMod.getD 1 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row2 : dotZ (uRowsMod.getD 2 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row3 : dotZ (uRowsMod.getD 3 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row4 : dotZ (uRowsMod.getD 4 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row5 : dotZ (uRowsMod.getD 5 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row6 : dotZ (uRowsMod.getD 6 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row7 : dotZ (uRowsMod.getD 7 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row8 : dotZ (uRowsMod.getD 8 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row9 : dotZ (uRowsMod.getD 9 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row10 : dotZ (uRowsMod.getD 10 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row11 : dotZ (uRowsMod.getD 11 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row12 : dotZ (uRowsMod.getD 12 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row13 : dotZ (uRowsMod.getD 13 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row14 : dotZ (uRowsMod.getD 14 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row15 : dotZ (uRowsMod.getD 15 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row16 : dotZ (uRowsMod.getD 16 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row17 : dotZ (uRowsMod.getD 17 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row18 : dotZ (uRowsMod.getD 18 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row19 : dotZ (uRowsMod.getD 19 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row20 : dotZ (uRowsMod.getD 20 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row21 : dotZ (uRowsMod.getD 21 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row22 : dotZ (uRowsMod.getD 22 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row23 : dotZ (uRowsMod.getD 23 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row24 : dotZ (uRowsMod.getD 24 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row25 : dotZ (uRowsMod.getD 25 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row26 : dotZ (uRowsMod.getD 26 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row27 : dotZ (uRowsMod.getD 27 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row28 : dotZ (uRowsMod.getD 28 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row29 : dotZ (uRowsMod.getD 29 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row30 : dotZ (uRowsMod.getD 30 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row31 : dotZ (uRowsMod.getD 31 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row32 : dotZ (uRowsMod.getD 32 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row33 : dotZ (uRowsMod.getD 33 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row34 : dotZ (uRowsMod.getD 34 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row35 : dotZ (uRowsMod.getD 35 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row36 : dotZ (uRowsMod.getD 36 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row37 : dotZ (uRowsMod.getD 37 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row38 : dotZ (uRowsMod.getD 38 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row39 : dotZ (uRowsMod.getD 39 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row40 : dotZ (uRowsMod.getD 40 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row41 : dotZ (uRowsMod.getD 41 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row42 : dotZ (uRowsMod.getD 42 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row43 : dotZ (uRowsMod.getD 43 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row44 : dotZ (uRowsMod.getD 44 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row45 : dotZ (uRowsMod.getD 45 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row46 : dotZ (uRowsMod.getD 46 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row47 : dotZ (uRowsMod.getD 47 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row48 : dotZ (uRowsMod.getD 48 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row49 : dotZ (uRowsMod.getD 49 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row50 : dotZ (uRowsMod.getD 50 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row51 : dotZ (uRowsMod.getD 51 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row52 : dotZ (uRowsMod.getD 52 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row53 : dotZ (uRowsMod.getD 53 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row54 : dotZ (uRowsMod.getD 54 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row55 : dotZ (uRowsMod.getD 55 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row56 : dotZ (uRowsMod.getD 56 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row57 : dotZ (uRowsMod.getD 57 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row58 : dotZ (uRowsMod.getD 58 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row59 : dotZ (uRowsMod.getD 59 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row60 : dotZ (uRowsMod.getD 60 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row61 : dotZ (uRowsMod.getD 61 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row62 : dotZ (uRowsMod.getD 62 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row63 : dotZ (uRowsMod.getD 63 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row64 : dotZ (uRowsMod.getD 64 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row65 : dotZ (uRowsMod.getD 65 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row66 : dotZ (uRowsMod.getD 66 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row67 : dotZ (uRowsMod.getD 67 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row68 : dotZ (uRowsMod.getD 68 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row69 : dotZ (uRowsMod.getD 69 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row70 : dotZ (uRowsMod.getD 70 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row71 : dotZ (uRowsMod.getD 71 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row72 : dotZ (uRowsMod.getD 72 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row73 : dotZ (uRowsMod.getD 73 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row74 : dotZ (uRowsMod.getD 74 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row75 : dotZ (uRowsMod.getD 75 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row76 : dotZ (uRowsMod.getD 76 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row77 : dotZ (uRowsMod.getD 77 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row78 : dotZ (uRowsMod.getD 78 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row79 : dotZ (uRowsMod.getD 79 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row80 : dotZ (uRowsMod.getD 80 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row81 : dotZ (uRowsMod.getD 81 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row82 : dotZ (uRowsMod.getD 82 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row83 : dotZ (uRowsMod.getD 83 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row84 : dotZ (uRowsMod.getD 84 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row85 : dotZ (uRowsMod.getD 85 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row86 : dotZ (uRowsMod.getD 86 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row87 : dotZ (uRowsMod.getD 87 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row88 : dotZ (uRowsMod.getD 88 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row89 : dotZ (uRowsMod.getD 89 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row90 : dotZ (uRowsMod.getD 90 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row91 : dotZ (uRowsMod.getD 91 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row92 : dotZ (uRowsMod.getD 92 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row93 : dotZ (uRowsMod.getD 93 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row94 : dotZ (uRowsMod.getD 94 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem k1row95 : dotZ (uRowsMod.getD 95 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 96) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 96) (N := 102) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
  intro i
  fin_cases i
  · exact k1row0
  · exact k1row1
  · exact k1row2
  · exact k1row3
  · exact k1row4
  · exact k1row5
  · exact k1row6
  · exact k1row7
  · exact k1row8
  · exact k1row9
  · exact k1row10
  · exact k1row11
  · exact k1row12
  · exact k1row13
  · exact k1row14
  · exact k1row15
  · exact k1row16
  · exact k1row17
  · exact k1row18
  · exact k1row19
  · exact k1row20
  · exact k1row21
  · exact k1row22
  · exact k1row23
  · exact k1row24
  · exact k1row25
  · exact k1row26
  · exact k1row27
  · exact k1row28
  · exact k1row29
  · exact k1row30
  · exact k1row31
  · exact k1row32
  · exact k1row33
  · exact k1row34
  · exact k1row35
  · exact k1row36
  · exact k1row37
  · exact k1row38
  · exact k1row39
  · exact k1row40
  · exact k1row41
  · exact k1row42
  · exact k1row43
  · exact k1row44
  · exact k1row45
  · exact k1row46
  · exact k1row47
  · exact k1row48
  · exact k1row49
  · exact k1row50
  · exact k1row51
  · exact k1row52
  · exact k1row53
  · exact k1row54
  · exact k1row55
  · exact k1row56
  · exact k1row57
  · exact k1row58
  · exact k1row59
  · exact k1row60
  · exact k1row61
  · exact k1row62
  · exact k1row63
  · exact k1row64
  · exact k1row65
  · exact k1row66
  · exact k1row67
  · exact k1row68
  · exact k1row69
  · exact k1row70
  · exact k1row71
  · exact k1row72
  · exact k1row73
  · exact k1row74
  · exact k1row75
  · exact k1row76
  · exact k1row77
  · exact k1row78
  · exact k1row79
  · exact k1row80
  · exact k1row81
  · exact k1row82
  · exact k1row83
  · exact k1row84
  · exact k1row85
  · exact k1row86
  · exact k1row87
  · exact k1row88
  · exact k1row89
  · exact k1row90
  · exact k1row91
  · exact k1row92
  · exact k1row93
  · exact k1row94
  · exact k1row95

def kernel2 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (222:ZMod 1009)
    else
      (if i.val < 2 then
      (564:ZMod 1009)
    else
      (183:ZMod 1009)))
    else
      (if i.val < 4 then
      (739:ZMod 1009)
    else
      (if i.val < 5 then
      (530:ZMod 1009)
    else
      (934:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (657:ZMod 1009)
    else
      (if i.val < 8 then
      (501:ZMod 1009)
    else
      (249:ZMod 1009)))
    else
      (if i.val < 10 then
      (161:ZMod 1009)
    else
      (if i.val < 11 then
      (758:ZMod 1009)
    else
      (126:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (430:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (900:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (97:ZMod 1009)
    else
      (if i.val < 27 then
      (560:ZMod 1009)
    else
      (629:ZMod 1009)))
    else
      (if i.val < 29 then
      (14:ZMod 1009)
    else
      (if i.val < 30 then
      (131:ZMod 1009)
    else
      (599:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (156:ZMod 1009)
    else
      (if i.val < 33 then
      (516:ZMod 1009)
    else
      (434:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (if i.val < 40 then
      (499:ZMod 1009)
    else
      (266:ZMod 1009)))
    else
      (if i.val < 42 then
      (156:ZMod 1009)
    else
      (if i.val < 43 then
      (123:ZMod 1009)
    else
      (823:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (984:ZMod 1009)
    else
      (if i.val < 46 then
      (992:ZMod 1009)
    else
      (822:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (182:ZMod 1009)
    else
      (28:ZMod 1009))
    else
      (if i.val < 50 then
      (835:ZMod 1009)
    else
      (819:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (534:ZMod 1009)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (148:ZMod 1009)
    else
      (if i.val < 65 then
      (510:ZMod 1009)
    else
      (219:ZMod 1009)))
    else
      (if i.val < 67 then
      (735:ZMod 1009)
    else
      (if i.val < 68 then
      (244:ZMod 1009)
    else
      (432:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (464:ZMod 1009)
    else
      (if i.val < 71 then
      (611:ZMod 1009)
    else
      (324:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (349:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (310:ZMod 1009)))
    else
      (if i.val < 80 then
      (734:ZMod 1009)
    else
      (if i.val < 81 then
      (597:ZMod 1009)
    else
      (657:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (820:ZMod 1009)
    else
      (if i.val < 84 then
      (366:ZMod 1009)
    else
      (189:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (192:ZMod 1009)
    else
      (893:ZMod 1009))
    else
      (if i.val < 88 then
      (286:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (0:ZMod 1009)
    else
      (if i.val < 91 then
      (1:ZMod 1009)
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
      (0:ZMod 1009)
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
def kerVals2 : List ℕ := [222,564,183,739,530,934,657,501,249,161,758,126,430,0,0,0,0,0,0,0,0,0,0,0,900,97,560,629,14,131,599,156,516,434,0,0,0,0,0,499,266,156,123,823,984,992,822,182,28,835,819,534,0,0,0,0,0,0,0,0,0,0,0,148,510,219,735,244,432,464,611,324,349,0,0,0,0,0,310,734,597,657,820,366,189,192,893,286,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
theorem kerVals2_eq : List.ofFn (fun k : Fin 102 => (kernel2 k).val) = kerVals2 := by decide +kernel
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
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 96) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 96) (N := 102) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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

def kernel3 : Fin 102→ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (878:ZMod 1009)
    else
      (if i.val < 2 then
      (640:ZMod 1009)
    else
      (587:ZMod 1009)))
    else
      (if i.val < 4 then
      (2:ZMod 1009)
    else
      (if i.val < 5 then
      (208:ZMod 1009)
    else
      (513:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (1005:ZMod 1009)
    else
      (if i.val < 8 then
      (925:ZMod 1009)
    else
      (451:ZMod 1009)))
    else
      (if i.val < 10 then
      (293:ZMod 1009)
    else
      (if i.val < 11 then
      (700:ZMod 1009)
    else
      (408:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (670:ZMod 1009)
    else
      (if i.val < 14 then
      (581:ZMod 1009)
    else
      (659:ZMod 1009)))
    else
      (if i.val < 16 then
      (485:ZMod 1009)
    else
      (if i.val < 17 then
      (645:ZMod 1009)
    else
      (495:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (325:ZMod 1009)
    else
      (if i.val < 20 then
      (926:ZMod 1009)
    else
      (990:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (857:ZMod 1009)
    else
      (751:ZMod 1009))
    else
      (if i.val < 24 then
      (448:ZMod 1009)
    else
      (384:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (514:ZMod 1009)
    else
      (if i.val < 27 then
      (622:ZMod 1009)
    else
      (353:ZMod 1009)))
    else
      (if i.val < 29 then
      (477:ZMod 1009)
    else
      (if i.val < 30 then
      (62:ZMod 1009)
    else
      (57:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (287:ZMod 1009)
    else
      (if i.val < 33 then
      (397:ZMod 1009)
    else
      (280:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (105:ZMod 1009)
    else
      (685:ZMod 1009))
    else
      (if i.val < 37 then
      (712:ZMod 1009)
    else
      (864:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (954:ZMod 1009)
    else
      (if i.val < 40 then
      (972:ZMod 1009)
    else
      (924:ZMod 1009)))
    else
      (if i.val < 42 then
      (531:ZMod 1009)
    else
      (if i.val < 43 then
      (578:ZMod 1009)
    else
      (822:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (395:ZMod 1009)
    else
      (if i.val < 46 then
      (874:ZMod 1009)
    else
      (328:ZMod 1009)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (818:ZMod 1009)
    else
      (545:ZMod 1009))
    else
      (if i.val < 50 then
      (620:ZMod 1009)
    else
      (761:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (283:ZMod 1009)
    else
      (if i.val < 53 then
      (985:ZMod 1009)
    else
      (232:ZMod 1009)))
    else
      (if i.val < 55 then
      (252:ZMod 1009)
    else
      (if i.val < 56 then
      (672:ZMod 1009)
    else
      (70:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (605:ZMod 1009)
    else
      (if i.val < 59 then
      (364:ZMod 1009)
    else
      (264:ZMod 1009)))
    else
      (if i.val < 61 then
      (570:ZMod 1009)
    else
      (if i.val < 62 then
      (901:ZMod 1009)
    else
      (531:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (160:ZMod 1009)
    else
      (if i.val < 65 then
      (814:ZMod 1009)
    else
      (559:ZMod 1009)))
    else
      (if i.val < 67 then
      (52:ZMod 1009)
    else
      (if i.val < 68 then
      (9:ZMod 1009)
    else
      (1006:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (417:ZMod 1009)
    else
      (if i.val < 71 then
      (79:ZMod 1009)
    else
      (242:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (40:ZMod 1009)
    else
      (567:ZMod 1009))
    else
      (if i.val < 75 then
      (881:ZMod 1009)
    else
      (403:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (617:ZMod 1009)
    else
      (if i.val < 78 then
      (938:ZMod 1009)
    else
      (707:ZMod 1009)))
    else
      (if i.val < 80 then
      (152:ZMod 1009)
    else
      (if i.val < 81 then
      (303:ZMod 1009)
    else
      (451:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (569:ZMod 1009)
    else
      (if i.val < 84 then
      (740:ZMod 1009)
    else
      (716:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (59:ZMod 1009)
    else
      (187:ZMod 1009))
    else
      (if i.val < 88 then
      (51:ZMod 1009)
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
      (918:ZMod 1009)))
    else
      (if i.val < 93 then
      (273:ZMod 1009)
    else
      (if i.val < 94 then
      (225:ZMod 1009)
    else
      (426:ZMod 1009))))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      (877:ZMod 1009)
    else
      (if i.val < 97 then
      (426:ZMod 1009)
    else
      (892:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (920:ZMod 1009)
    else
      (1:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals3 : List ℕ := [878,640,587,2,208,513,1005,925,451,293,700,408,670,581,659,485,645,495,325,926,990,857,751,448,384,514,622,353,477,62,57,287,397,280,105,685,712,864,954,972,924,531,578,822,395,874,328,818,545,620,761,283,985,232,252,672,70,605,364,264,570,901,531,160,814,559,52,9,1006,417,79,242,40,567,881,403,617,938,707,152,303,451,569,740,716,59,187,51,0,0,0,918,273,225,426,877,426,892,920,1,0,0]
theorem kerVals3_eq : List.ofFn (fun k : Fin 102 => (kernel3 k).val) = kerVals3 := by decide +kernel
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
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 96) (colsLen := 102) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 96) (N := 102) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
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
end
end Conjectures.Erdos.P931.IntegerK16L4D5
