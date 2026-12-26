module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard18ModAssembly

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 63→ZMod 1009 := fun i =>
  (if i.val < 31 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (899:ZMod 1009)
    else
      (if i.val < 2 then
      (136:ZMod 1009)
    else
      (411:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (214:ZMod 1009)
    else
      (171:ZMod 1009))
    else
      (if i.val < 6 then
      (655:ZMod 1009)
    else
      (364:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (177:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 23 then
      (if i.val < 19 then
      (if i.val < 17 then
      (if i.val < 16 then
      (2:ZMod 1009)
    else
      (377:ZMod 1009))
    else
      (if i.val < 18 then
      (379:ZMod 1009)
    else
      (111:ZMod 1009)))
    else
      (if i.val < 21 then
      (if i.val < 20 then
      (510:ZMod 1009)
    else
      (639:ZMod 1009))
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 27 then
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (925:ZMod 1009))
    else
      (if i.val < 26 then
      (591:ZMod 1009)
    else
      (392:ZMod 1009)))
    else
      (if i.val < 29 then
      (if i.val < 28 then
      (417:ZMod 1009)
    else
      (661:ZMod 1009))
    else
      (if i.val < 30 then
      (775:ZMod 1009)
    else
      (446:ZMod 1009))))))
    else
      (if i.val < 47 then
      (if i.val < 39 then
      (if i.val < 35 then
      (if i.val < 33 then
      (if i.val < 32 then
      (838:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 37 then
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      (468:ZMod 1009)
    else
      (435:ZMod 1009))
    else
      (if i.val < 42 then
      (903:ZMod 1009)
    else
      (749:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (278:ZMod 1009)
    else
      (194:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 55 then
      (if i.val < 51 then
      (if i.val < 49 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (344:ZMod 1009))
    else
      (if i.val < 50 then
      (42:ZMod 1009)
    else
      (329:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (270:ZMod 1009)
    else
      (240:ZMod 1009))
    else
      (if i.val < 54 then
      (516:ZMod 1009)
    else
      (276:ZMod 1009))))
    else
      (if i.val < 59 then
      (if i.val < 57 then
      (if i.val < 56 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 61 then
      (if i.val < 60 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals0 : List ℕ := [899,136,411,214,171,655,364,177,0,0,0,0,0,0,0,2,377,379,111,510,639,0,0,0,925,591,392,417,661,775,446,838,0,0,0,0,0,0,0,468,435,903,749,278,194,0,0,0,344,42,329,270,240,516,276,1,0,0,0,0,0,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 63 => (kernel0 k).val) = kerVals0 := by decide +kernel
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
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 60) (colsLen := 63) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 60) (N := 63) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
end
end Conjectures.Erdos.P931.IntegerK10L4D3
