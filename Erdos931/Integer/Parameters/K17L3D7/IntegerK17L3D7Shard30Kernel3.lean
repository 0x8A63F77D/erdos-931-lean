module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard29Kernel2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel3 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (418:ZMod 1009)
    else
      (536:ZMod 1009))
    else
      (if i.val < 3 then
      (592:ZMod 1009)
    else
      (if i.val < 4 then
      (522:ZMod 1009)
    else
      (394:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (591:ZMod 1009)
    else
      (562:ZMod 1009))
    else
      (if i.val < 8 then
      (207:ZMod 1009)
    else
      (if i.val < 9 then
      (704:ZMod 1009)
    else
      (774:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (174:ZMod 1009)
    else
      (943:ZMod 1009))
    else
      (if i.val < 13 then
      (995:ZMod 1009)
    else
      (if i.val < 14 then
      (247:ZMod 1009)
    else
      (900:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (197:ZMod 1009)
    else
      (if i.val < 17 then
      (595:ZMod 1009)
    else
      (757:ZMod 1009)))
    else
      (if i.val < 19 then
      (120:ZMod 1009)
    else
      (if i.val < 20 then
      (698:ZMod 1009)
    else
      (770:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (328:ZMod 1009)
    else
      (316:ZMod 1009))
    else
      (if i.val < 24 then
      (466:ZMod 1009)
    else
      (if i.val < 25 then
      (266:ZMod 1009)
    else
      (842:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (256:ZMod 1009)
    else
      (122:ZMod 1009))
    else
      (if i.val < 29 then
      (751:ZMod 1009)
    else
      (if i.val < 30 then
      (985:ZMod 1009)
    else
      (528:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (158:ZMod 1009)
    else
      (41:ZMod 1009))
    else
      (if i.val < 34 then
      (570:ZMod 1009)
    else
      (if i.val < 35 then
      (509:ZMod 1009)
    else
      (191:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (390:ZMod 1009)
    else
      (if i.val < 38 then
      (568:ZMod 1009)
    else
      (919:ZMod 1009)))
    else
      (if i.val < 40 then
      (125:ZMod 1009)
    else
      (if i.val < 41 then
      (597:ZMod 1009)
    else
      (19:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (235:ZMod 1009)
    else
      (13:ZMod 1009))
    else
      (if i.val < 45 then
      (933:ZMod 1009)
    else
      (if i.val < 46 then
      (490:ZMod 1009)
    else
      (253:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (819:ZMod 1009)
    else
      (163:ZMod 1009))
    else
      (if i.val < 50 then
      (927:ZMod 1009)
    else
      (if i.val < 51 then
      (143:ZMod 1009)
    else
      (477:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (677:ZMod 1009)
    else
      (588:ZMod 1009))
    else
      (if i.val < 55 then
      (372:ZMod 1009)
    else
      (if i.val < 56 then
      (909:ZMod 1009)
    else
      (1007:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (534:ZMod 1009)
    else
      (if i.val < 59 then
      (714:ZMod 1009)
    else
      (856:ZMod 1009)))
    else
      (if i.val < 61 then
      (108:ZMod 1009)
    else
      (if i.val < 62 then
      (642:ZMod 1009)
    else
      (260:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (264:ZMod 1009)
    else
      (643:ZMod 1009))
    else
      (if i.val < 66 then
      (46:ZMod 1009)
    else
      (if i.val < 67 then
      (656:ZMod 1009)
    else
      (621:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (826:ZMod 1009)
    else
      (655:ZMod 1009))
    else
      (if i.val < 71 then
      (122:ZMod 1009)
    else
      (if i.val < 72 then
      (987:ZMod 1009)
    else
      (598:ZMod 1009)))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (608:ZMod 1009)
    else
      (294:ZMod 1009))
    else
      (if i.val < 76 then
      (141:ZMod 1009)
    else
      (if i.val < 77 then
      (863:ZMod 1009)
    else
      (75:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (515:ZMod 1009)
    else
      (if i.val < 80 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals3 : List ℕ := [418,536,592,522,394,591,562,207,704,774,174,943,995,247,900,197,595,757,120,698,770,328,316,466,266,842,256,122,751,985,528,158,41,570,509,191,390,568,919,125,597,19,235,13,933,490,253,819,163,927,143,477,677,588,372,909,1007,534,714,856,108,642,260,264,643,46,656,621,826,655,122,987,598,608,294,141,863,75,515,0,0,0,1,0]
theorem kerVals3_eq : List.ofFn (fun k : Fin 84 => (kernel3 k).val) = kerVals3 := by decide +kernel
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
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 79) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 79) (N := 84) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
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
end
end Conjectures.Erdos.P931.IntegerK17L3D7
