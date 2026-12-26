module
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6Shard25Kernel6

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel7 : Fin 78→ZMod 1009 := fun i =>
  (if i.val < 39 then
      (if i.val < 19 then
      (if i.val < 9 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      (836:ZMod 1009)
    else
      (54:ZMod 1009))
    else
      (if i.val < 3 then
      (990:ZMod 1009)
    else
      (640:ZMod 1009)))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      (957:ZMod 1009)
    else
      (453:ZMod 1009))
    else
      (if i.val < 7 then
      (745:ZMod 1009)
    else
      (if i.val < 8 then
      (123:ZMod 1009)
    else
      (913:ZMod 1009)))))
    else
      (if i.val < 14 then
      (if i.val < 11 then
      (if i.val < 10 then
      (198:ZMod 1009)
    else
      (50:ZMod 1009))
    else
      (if i.val < 12 then
      (783:ZMod 1009)
    else
      (if i.val < 13 then
      (410:ZMod 1009)
    else
      (857:ZMod 1009))))
    else
      (if i.val < 16 then
      (if i.val < 15 then
      (264:ZMod 1009)
    else
      (612:ZMod 1009))
    else
      (if i.val < 17 then
      (257:ZMod 1009)
    else
      (if i.val < 18 then
      (14:ZMod 1009)
    else
      (741:ZMod 1009))))))
    else
      (if i.val < 29 then
      (if i.val < 24 then
      (if i.val < 21 then
      (if i.val < 20 then
      (685:ZMod 1009)
    else
      (42:ZMod 1009))
    else
      (if i.val < 22 then
      (861:ZMod 1009)
    else
      (if i.val < 23 then
      (139:ZMod 1009)
    else
      (49:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 25 then
      (278:ZMod 1009)
    else
      (976:ZMod 1009))
    else
      (if i.val < 27 then
      (897:ZMod 1009)
    else
      (if i.val < 28 then
      (978:ZMod 1009)
    else
      (976:ZMod 1009)))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (444:ZMod 1009)
    else
      (964:ZMod 1009))
    else
      (if i.val < 32 then
      (727:ZMod 1009)
    else
      (if i.val < 33 then
      (27:ZMod 1009)
    else
      (274:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (7:ZMod 1009)
    else
      (481:ZMod 1009))
    else
      (if i.val < 37 then
      (990:ZMod 1009)
    else
      (if i.val < 38 then
      (942:ZMod 1009)
    else
      (597:ZMod 1009)))))))
    else
      (if i.val < 58 then
      (if i.val < 48 then
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      (166:ZMod 1009)
    else
      (656:ZMod 1009))
    else
      (if i.val < 42 then
      (499:ZMod 1009)
    else
      (623:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (616:ZMod 1009)
    else
      (179:ZMod 1009))
    else
      (if i.val < 46 then
      (520:ZMod 1009)
    else
      (if i.val < 47 then
      (494:ZMod 1009)
    else
      (155:ZMod 1009)))))
    else
      (if i.val < 53 then
      (if i.val < 50 then
      (if i.val < 49 then
      (175:ZMod 1009)
    else
      (995:ZMod 1009))
    else
      (if i.val < 51 then
      (449:ZMod 1009)
    else
      (if i.val < 52 then
      (880:ZMod 1009)
    else
      (863:ZMod 1009))))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (120:ZMod 1009)
    else
      (697:ZMod 1009))
    else
      (if i.val < 56 then
      (341:ZMod 1009)
    else
      (if i.val < 57 then
      (929:ZMod 1009)
    else
      (727:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (634:ZMod 1009)
    else
      (627:ZMod 1009))
    else
      (if i.val < 61 then
      (639:ZMod 1009)
    else
      (if i.val < 62 then
      (139:ZMod 1009)
    else
      (927:ZMod 1009))))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (796:ZMod 1009)
    else
      (147:ZMod 1009))
    else
      (if i.val < 66 then
      (841:ZMod 1009)
    else
      (if i.val < 67 then
      (102:ZMod 1009)
    else
      (881:ZMod 1009)))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (86:ZMod 1009)
    else
      (212:ZMod 1009))
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 75 then
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 76 then
      (0:ZMod 1009)
    else
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals7 : List ℕ := [836,54,990,640,957,453,745,123,913,198,50,783,410,857,264,612,257,14,741,685,42,861,139,49,278,976,897,978,976,444,964,727,27,274,7,481,990,942,597,166,656,499,623,616,179,520,494,155,175,995,449,880,863,120,697,341,929,727,634,627,639,139,927,796,147,841,102,881,86,212,0,0,0,0,0,0,0,1]
theorem kerVals7_eq : List.ofFn (fun k : Fin 78 => (kernel7 k).val) = kerVals7 := by decide +kernel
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
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 70) (colsLen := 78) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 70) (N := 78) _ kernel7 uRowsMod kerVals7 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals7_eq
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


end
end Conjectures.Erdos.P931.IntegerK15L3D6
