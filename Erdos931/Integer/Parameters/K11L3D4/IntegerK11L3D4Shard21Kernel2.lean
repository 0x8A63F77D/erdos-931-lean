module
public import Erdos931.Integer.Parameters.K11L3D4.IntegerK11L3D4Shard20Kernel1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel2 : Fin 55→ZMod 1009 := fun i =>
  (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (118:ZMod 1009)
    else
      (if i.val < 2 then
      (906:ZMod 1009)
    else
      (141:ZMod 1009)))
    else
      (if i.val < 4 then
      (832:ZMod 1009)
    else
      (if i.val < 5 then
      (919:ZMod 1009)
    else
      (875:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (268:ZMod 1009)
    else
      (if i.val < 8 then
      (203:ZMod 1009)
    else
      (913:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (966:ZMod 1009)
    else
      (811:ZMod 1009))
    else
      (if i.val < 12 then
      (937:ZMod 1009)
    else
      (540:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (466:ZMod 1009)
    else
      (if i.val < 15 then
      (870:ZMod 1009)
    else
      (710:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (229:ZMod 1009)
    else
      (539:ZMod 1009))
    else
      (if i.val < 19 then
      (225:ZMod 1009)
    else
      (859:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (61:ZMod 1009)
    else
      (if i.val < 22 then
      (880:ZMod 1009)
    else
      (292:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (112:ZMod 1009)
    else
      (778:ZMod 1009))
    else
      (if i.val < 26 then
      (384:ZMod 1009)
    else
      (959:ZMod 1009))))))
    else
      (if i.val < 41 then
      (if i.val < 34 then
      (if i.val < 30 then
      (if i.val < 28 then
      (139:ZMod 1009)
    else
      (if i.val < 29 then
      (157:ZMod 1009)
    else
      (362:ZMod 1009)))
    else
      (if i.val < 32 then
      (if i.val < 31 then
      (743:ZMod 1009)
    else
      (264:ZMod 1009))
    else
      (if i.val < 33 then
      (145:ZMod 1009)
    else
      (484:ZMod 1009))))
    else
      (if i.val < 37 then
      (if i.val < 35 then
      (764:ZMod 1009)
    else
      (if i.val < 36 then
      (810:ZMod 1009)
    else
      (49:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (416:ZMod 1009)
    else
      (557:ZMod 1009))
    else
      (if i.val < 40 then
      (254:ZMod 1009)
    else
      (863:ZMod 1009)))))
    else
      (if i.val < 48 then
      (if i.val < 44 then
      (if i.val < 42 then
      (293:ZMod 1009)
    else
      (if i.val < 43 then
      (694:ZMod 1009)
    else
      (496:ZMod 1009)))
    else
      (if i.val < 46 then
      (if i.val < 45 then
      (809:ZMod 1009)
    else
      (909:ZMod 1009))
    else
      (if i.val < 47 then
      (176:ZMod 1009)
    else
      (834:ZMod 1009))))
    else
      (if i.val < 51 then
      (if i.val < 49 then
      (500:ZMod 1009)
    else
      (if i.val < 50 then
      (96:ZMod 1009)
    else
      (256:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (432:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 54 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))))))
def kerVals2 : List ℕ := [118,906,141,832,919,875,268,203,913,966,811,937,540,466,870,710,229,539,225,859,61,880,292,112,778,384,959,139,157,362,743,264,145,484,764,810,49,416,557,254,863,293,694,496,809,909,176,834,500,96,256,432,0,0,1]
theorem kerVals2_eq : List.ofFn (fun k : Fin 55 => (kernel2 k).val) = kerVals2 := by decide +kernel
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
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 52) (colsLen := 55) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 52) (N := 55) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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


end
end Conjectures.Erdos.P931.IntegerK11L3D4
