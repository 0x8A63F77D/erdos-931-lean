module
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6Shard20Kernel1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK14L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel2 : Fin 66→ZMod 1009 := fun i =>
  (if i.val < 33 then
      (if i.val < 16 then
      (if i.val < 8 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      (730:ZMod 1009)
    else
      (764:ZMod 1009))
    else
      (if i.val < 3 then
      (725:ZMod 1009)
    else
      (349:ZMod 1009)))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      (819:ZMod 1009)
    else
      (732:ZMod 1009))
    else
      (if i.val < 7 then
      (248:ZMod 1009)
    else
      (836:ZMod 1009))))
    else
      (if i.val < 12 then
      (if i.val < 10 then
      (if i.val < 9 then
      (642:ZMod 1009)
    else
      (978:ZMod 1009))
    else
      (if i.val < 11 then
      (300:ZMod 1009)
    else
      (415:ZMod 1009)))
    else
      (if i.val < 14 then
      (if i.val < 13 then
      (308:ZMod 1009)
    else
      (360:ZMod 1009))
    else
      (if i.val < 15 then
      (94:ZMod 1009)
    else
      (905:ZMod 1009)))))
    else
      (if i.val < 24 then
      (if i.val < 20 then
      (if i.val < 18 then
      (if i.val < 17 then
      (737:ZMod 1009)
    else
      (554:ZMod 1009))
    else
      (if i.val < 19 then
      (655:ZMod 1009)
    else
      (69:ZMod 1009)))
    else
      (if i.val < 22 then
      (if i.val < 21 then
      (535:ZMod 1009)
    else
      (712:ZMod 1009))
    else
      (if i.val < 23 then
      (238:ZMod 1009)
    else
      (203:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 26 then
      (if i.val < 25 then
      (693:ZMod 1009)
    else
      (355:ZMod 1009))
    else
      (if i.val < 27 then
      (518:ZMod 1009)
    else
      (66:ZMod 1009)))
    else
      (if i.val < 30 then
      (if i.val < 29 then
      (417:ZMod 1009)
    else
      (901:ZMod 1009))
    else
      (if i.val < 31 then
      (302:ZMod 1009)
    else
      (if i.val < 32 then
      (294:ZMod 1009)
    else
      (937:ZMod 1009)))))))
    else
      (if i.val < 49 then
      (if i.val < 41 then
      (if i.val < 37 then
      (if i.val < 35 then
      (if i.val < 34 then
      (325:ZMod 1009)
    else
      (281:ZMod 1009))
    else
      (if i.val < 36 then
      (139:ZMod 1009)
    else
      (787:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (311:ZMod 1009)
    else
      (260:ZMod 1009))
    else
      (if i.val < 40 then
      (609:ZMod 1009)
    else
      (178:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (if i.val < 42 then
      (743:ZMod 1009)
    else
      (329:ZMod 1009))
    else
      (if i.val < 44 then
      (666:ZMod 1009)
    else
      (253:ZMod 1009)))
    else
      (if i.val < 47 then
      (if i.val < 46 then
      (653:ZMod 1009)
    else
      (337:ZMod 1009))
    else
      (if i.val < 48 then
      (128:ZMod 1009)
    else
      (667:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 53 then
      (if i.val < 51 then
      (if i.val < 50 then
      (901:ZMod 1009)
    else
      (259:ZMod 1009))
    else
      (if i.val < 52 then
      (251:ZMod 1009)
    else
      (852:ZMod 1009)))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (18:ZMod 1009)
    else
      (26:ZMod 1009))
    else
      (if i.val < 56 then
      (379:ZMod 1009)
    else
      (305:ZMod 1009))))
    else
      (if i.val < 61 then
      (if i.val < 59 then
      (if i.val < 58 then
      (472:ZMod 1009)
    else
      (413:ZMod 1009))
    else
      (if i.val < 60 then
      (557:ZMod 1009)
    else
      (785:ZMod 1009)))
    else
      (if i.val < 63 then
      (if i.val < 62 then
      (646:ZMod 1009)
    else
      (631:ZMod 1009))
    else
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (if i.val < 65 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals2 : List ℕ := [730,764,725,349,819,732,248,836,642,978,300,415,308,360,94,905,737,554,655,69,535,712,238,203,693,355,518,66,417,901,302,294,937,325,281,139,787,311,260,609,178,743,329,666,253,653,337,128,667,901,259,251,852,18,26,379,305,472,413,557,785,646,631,0,0,1]
theorem kerVals2_eq : List.ofFn (fun k : Fin 66 => (kernel2 k).val) = kerVals2 := by decide +kernel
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
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 63) (colsLen := 66) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 63) (N := 66) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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


end
end Conjectures.Erdos.P931.IntegerK14L3D6
