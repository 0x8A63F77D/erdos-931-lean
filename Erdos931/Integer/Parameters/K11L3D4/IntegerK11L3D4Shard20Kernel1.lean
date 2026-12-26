module
public import Erdos931.Integer.Parameters.K11L3D4.IntegerK11L3D4Shard19Kernel0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel1 : Fin 55→ZMod 1009 := fun i =>
  (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (404:ZMod 1009)
    else
      (if i.val < 2 then
      (601:ZMod 1009)
    else
      (688:ZMod 1009)))
    else
      (if i.val < 4 then
      (476:ZMod 1009)
    else
      (if i.val < 5 then
      (492:ZMod 1009)
    else
      (508:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (585:ZMod 1009)
    else
      (if i.val < 8 then
      (511:ZMod 1009)
    else
      (129:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (636:ZMod 1009)
    else
      (174:ZMod 1009))
    else
      (if i.val < 12 then
      (648:ZMod 1009)
    else
      (893:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (757:ZMod 1009)
    else
      (if i.val < 15 then
      (766:ZMod 1009)
    else
      (347:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (362:ZMod 1009)
    else
      (570:ZMod 1009))
    else
      (if i.val < 19 then
      (94:ZMod 1009)
    else
      (214:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (717:ZMod 1009)
    else
      (if i.val < 22 then
      (957:ZMod 1009)
    else
      (360:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (951:ZMod 1009)
    else
      (805:ZMod 1009))
    else
      (if i.val < 26 then
      (543:ZMod 1009)
    else
      (119:ZMod 1009))))))
    else
      (if i.val < 41 then
      (if i.val < 34 then
      (if i.val < 30 then
      (if i.val < 28 then
      (103:ZMod 1009)
    else
      (if i.val < 29 then
      (194:ZMod 1009)
    else
      (854:ZMod 1009)))
    else
      (if i.val < 32 then
      (if i.val < 31 then
      (407:ZMod 1009)
    else
      (840:ZMod 1009))
    else
      (if i.val < 33 then
      (217:ZMod 1009)
    else
      (97:ZMod 1009))))
    else
      (if i.val < 37 then
      (if i.val < 35 then
      (127:ZMod 1009)
    else
      (if i.val < 36 then
      (49:ZMod 1009)
    else
      (946:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (772:ZMod 1009)
    else
      (883:ZMod 1009))
    else
      (if i.val < 40 then
      (108:ZMod 1009)
    else
      (201:ZMod 1009)))))
    else
      (if i.val < 48 then
      (if i.val < 44 then
      (if i.val < 42 then
      (622:ZMod 1009)
    else
      (if i.val < 43 then
      (374:ZMod 1009)
    else
      (990:ZMod 1009)))
    else
      (if i.val < 46 then
      (if i.val < 45 then
      (370:ZMod 1009)
    else
      (330:ZMod 1009))
    else
      (if i.val < 47 then
      (441:ZMod 1009)
    else
      (205:ZMod 1009))))
    else
      (if i.val < 51 then
      (if i.val < 49 then
      (100:ZMod 1009)
    else
      (if i.val < 50 then
      (343:ZMod 1009)
    else
      (224:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (671:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 54 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals1 : List ℕ := [404,601,688,476,492,508,585,511,129,636,174,648,893,757,766,347,362,570,94,214,717,957,360,951,805,543,119,103,194,854,407,840,217,97,127,49,946,772,883,108,201,622,374,990,370,330,441,205,100,343,224,671,0,1,0]
theorem kerVals1_eq : List.ofFn (fun k : Fin 55 => (kernel1 k).val) = kerVals1 := by decide +kernel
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
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 52) (colsLen := 55) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 52) (N := 55) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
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
end
end Conjectures.Erdos.P931.IntegerK11L3D4
