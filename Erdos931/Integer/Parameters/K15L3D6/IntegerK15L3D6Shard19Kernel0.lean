module
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6Shard18ModAssembly

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 78→ZMod 1009 := fun i =>
  (if i.val < 39 then
      (if i.val < 19 then
      (if i.val < 9 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      (416:ZMod 1009)
    else
      (757:ZMod 1009))
    else
      (if i.val < 3 then
      (131:ZMod 1009)
    else
      (447:ZMod 1009)))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      (258:ZMod 1009)
    else
      (80:ZMod 1009))
    else
      (if i.val < 7 then
      (292:ZMod 1009)
    else
      (if i.val < 8 then
      (192:ZMod 1009)
    else
      (689:ZMod 1009)))))
    else
      (if i.val < 14 then
      (if i.val < 11 then
      (if i.val < 10 then
      (390:ZMod 1009)
    else
      (825:ZMod 1009))
    else
      (if i.val < 12 then
      (952:ZMod 1009)
    else
      (if i.val < 13 then
      (101:ZMod 1009)
    else
      (386:ZMod 1009))))
    else
      (if i.val < 16 then
      (if i.val < 15 then
      (190:ZMod 1009)
    else
      (581:ZMod 1009))
    else
      (if i.val < 17 then
      (242:ZMod 1009)
    else
      (if i.val < 18 then
      (355:ZMod 1009)
    else
      (422:ZMod 1009))))))
    else
      (if i.val < 29 then
      (if i.val < 24 then
      (if i.val < 21 then
      (if i.val < 20 then
      (956:ZMod 1009)
    else
      (109:ZMod 1009))
    else
      (if i.val < 22 then
      (464:ZMod 1009)
    else
      (if i.val < 23 then
      (473:ZMod 1009)
    else
      (30:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 25 then
      (444:ZMod 1009)
    else
      (229:ZMod 1009))
    else
      (if i.val < 27 then
      (918:ZMod 1009)
    else
      (if i.val < 28 then
      (710:ZMod 1009)
    else
      (921:ZMod 1009)))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (159:ZMod 1009)
    else
      (889:ZMod 1009))
    else
      (if i.val < 32 then
      (257:ZMod 1009)
    else
      (if i.val < 33 then
      (945:ZMod 1009)
    else
      (927:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (966:ZMod 1009)
    else
      (602:ZMod 1009))
    else
      (if i.val < 37 then
      (473:ZMod 1009)
    else
      (if i.val < 38 then
      (526:ZMod 1009)
    else
      (110:ZMod 1009)))))))
    else
      (if i.val < 58 then
      (if i.val < 48 then
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      (193:ZMod 1009)
    else
      (679:ZMod 1009))
    else
      (if i.val < 42 then
      (608:ZMod 1009)
    else
      (799:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (610:ZMod 1009)
    else
      (726:ZMod 1009))
    else
      (if i.val < 46 then
      (728:ZMod 1009)
    else
      (if i.val < 47 then
      (306:ZMod 1009)
    else
      (174:ZMod 1009)))))
    else
      (if i.val < 53 then
      (if i.val < 50 then
      (if i.val < 49 then
      (524:ZMod 1009)
    else
      (983:ZMod 1009))
    else
      (if i.val < 51 then
      (539:ZMod 1009)
    else
      (if i.val < 52 then
      (51:ZMod 1009)
    else
      (415:ZMod 1009))))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (318:ZMod 1009)
    else
      (245:ZMod 1009))
    else
      (if i.val < 56 then
      (611:ZMod 1009)
    else
      (if i.val < 57 then
      (851:ZMod 1009)
    else
      (125:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (932:ZMod 1009)
    else
      (196:ZMod 1009))
    else
      (if i.val < 61 then
      (953:ZMod 1009)
    else
      (if i.val < 62 then
      (998:ZMod 1009)
    else
      (160:ZMod 1009))))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (403:ZMod 1009)
    else
      (201:ZMod 1009))
    else
      (if i.val < 66 then
      (246:ZMod 1009)
    else
      (if i.val < 67 then
      (517:ZMod 1009)
    else
      (907:ZMod 1009)))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (181:ZMod 1009)
    else
      (159:ZMod 1009))
    else
      (if i.val < 71 then
      (1:ZMod 1009)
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
      (0:ZMod 1009))))))))
def kerVals0 : List ℕ := [416,757,131,447,258,80,292,192,689,390,825,952,101,386,190,581,242,355,422,956,109,464,473,30,444,229,918,710,921,159,889,257,945,927,966,602,473,526,110,193,679,608,799,610,726,728,306,174,524,983,539,51,415,318,245,611,851,125,932,196,953,998,160,403,201,246,517,907,181,159,1,0,0,0,0,0,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 78 => (kernel0 k).val) = kerVals0 := by decide +kernel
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
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 70) (colsLen := 78) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 70) (N := 78) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
end
end Conjectures.Erdos.P931.IntegerK15L3D6
