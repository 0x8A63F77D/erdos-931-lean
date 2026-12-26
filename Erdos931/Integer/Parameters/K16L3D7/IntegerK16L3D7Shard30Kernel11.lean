module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard29Kernel10

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel11 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (905:ZMod 1009)
    else
      (513:ZMod 1009))
    else
      (if i.val < 3 then
      (546:ZMod 1009)
    else
      (if i.val < 4 then
      (260:ZMod 1009)
    else
      (704:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (206:ZMod 1009)
    else
      (218:ZMod 1009))
    else
      (if i.val < 8 then
      (252:ZMod 1009)
    else
      (if i.val < 9 then
      (618:ZMod 1009)
    else
      (841:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (291:ZMod 1009)
    else
      (250:ZMod 1009))
    else
      (if i.val < 13 then
      (169:ZMod 1009)
    else
      (if i.val < 14 then
      (562:ZMod 1009)
    else
      (269:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (244:ZMod 1009)
    else
      (if i.val < 17 then
      (857:ZMod 1009)
    else
      (813:ZMod 1009)))
    else
      (if i.val < 19 then
      (189:ZMod 1009)
    else
      (if i.val < 20 then
      (868:ZMod 1009)
    else
      (275:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (265:ZMod 1009)
    else
      (281:ZMod 1009))
    else
      (if i.val < 24 then
      (286:ZMod 1009)
    else
      (if i.val < 25 then
      (665:ZMod 1009)
    else
      (12:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (960:ZMod 1009)
    else
      (472:ZMod 1009))
    else
      (if i.val < 29 then
      (132:ZMod 1009)
    else
      (if i.val < 30 then
      (205:ZMod 1009)
    else
      (872:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (58:ZMod 1009)
    else
      (201:ZMod 1009))
    else
      (if i.val < 34 then
      (324:ZMod 1009)
    else
      (if i.val < 35 then
      (841:ZMod 1009)
    else
      (370:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (401:ZMod 1009)
    else
      (if i.val < 38 then
      (908:ZMod 1009)
    else
      (479:ZMod 1009)))
    else
      (if i.val < 40 then
      (597:ZMod 1009)
    else
      (if i.val < 41 then
      (732:ZMod 1009)
    else
      (233:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (98:ZMod 1009)
    else
      (783:ZMod 1009))
    else
      (if i.val < 45 then
      (429:ZMod 1009)
    else
      (if i.val < 46 then
      (971:ZMod 1009)
    else
      (914:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (41:ZMod 1009)
    else
      (731:ZMod 1009))
    else
      (if i.val < 50 then
      (39:ZMod 1009)
    else
      (if i.val < 51 then
      (164:ZMod 1009)
    else
      (944:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (366:ZMod 1009)
    else
      (622:ZMod 1009))
    else
      (if i.val < 55 then
      (792:ZMod 1009)
    else
      (if i.val < 56 then
      (182:ZMod 1009)
    else
      (183:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (375:ZMod 1009)
    else
      (if i.val < 59 then
      (690:ZMod 1009)
    else
      (248:ZMod 1009)))
    else
      (if i.val < 61 then
      (160:ZMod 1009)
    else
      (if i.val < 62 then
      (61:ZMod 1009)
    else
      (607:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (68:ZMod 1009)
    else
      (116:ZMod 1009))
    else
      (if i.val < 66 then
      (69:ZMod 1009)
    else
      (if i.val < 67 then
      (142:ZMod 1009)
    else
      (407:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (355:ZMod 1009)
    else
      (332:ZMod 1009))
    else
      (if i.val < 71 then
      (527:ZMod 1009)
    else
      (if i.val < 72 then
      (513:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 78 then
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
      (0:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (1:ZMod 1009))))))))
def kerVals11 : List ℕ := [905,513,546,260,704,206,218,252,618,841,291,250,169,562,269,244,857,813,189,868,275,265,281,286,665,12,960,472,132,205,872,58,201,324,841,370,401,908,479,597,732,233,98,783,429,971,914,41,731,39,164,944,366,622,792,182,183,375,690,248,160,61,607,68,116,69,142,407,355,332,527,513,0,0,0,0,0,0,0,0,0,0,0,1]
theorem kerVals11_eq : List.ofFn (fun k : Fin 84 => (kernel11 k).val) = kerVals11 := by decide +kernel
theorem k11row0 : dotZ (uRowsMod.getD 0 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row1 : dotZ (uRowsMod.getD 1 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row2 : dotZ (uRowsMod.getD 2 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row3 : dotZ (uRowsMod.getD 3 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row4 : dotZ (uRowsMod.getD 4 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row5 : dotZ (uRowsMod.getD 5 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row6 : dotZ (uRowsMod.getD 6 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row7 : dotZ (uRowsMod.getD 7 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row8 : dotZ (uRowsMod.getD 8 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row9 : dotZ (uRowsMod.getD 9 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row10 : dotZ (uRowsMod.getD 10 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row11 : dotZ (uRowsMod.getD 11 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row12 : dotZ (uRowsMod.getD 12 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row13 : dotZ (uRowsMod.getD 13 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row14 : dotZ (uRowsMod.getD 14 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row15 : dotZ (uRowsMod.getD 15 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row16 : dotZ (uRowsMod.getD 16 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row17 : dotZ (uRowsMod.getD 17 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row18 : dotZ (uRowsMod.getD 18 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row19 : dotZ (uRowsMod.getD 19 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row20 : dotZ (uRowsMod.getD 20 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row21 : dotZ (uRowsMod.getD 21 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row22 : dotZ (uRowsMod.getD 22 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row23 : dotZ (uRowsMod.getD 23 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row24 : dotZ (uRowsMod.getD 24 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row25 : dotZ (uRowsMod.getD 25 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row26 : dotZ (uRowsMod.getD 26 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row27 : dotZ (uRowsMod.getD 27 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row28 : dotZ (uRowsMod.getD 28 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row29 : dotZ (uRowsMod.getD 29 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row30 : dotZ (uRowsMod.getD 30 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row31 : dotZ (uRowsMod.getD 31 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row32 : dotZ (uRowsMod.getD 32 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row33 : dotZ (uRowsMod.getD 33 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row34 : dotZ (uRowsMod.getD 34 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row35 : dotZ (uRowsMod.getD 35 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row36 : dotZ (uRowsMod.getD 36 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row37 : dotZ (uRowsMod.getD 37 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row38 : dotZ (uRowsMod.getD 38 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row39 : dotZ (uRowsMod.getD 39 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row40 : dotZ (uRowsMod.getD 40 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row41 : dotZ (uRowsMod.getD 41 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row42 : dotZ (uRowsMod.getD 42 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row43 : dotZ (uRowsMod.getD 43 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row44 : dotZ (uRowsMod.getD 44 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row45 : dotZ (uRowsMod.getD 45 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row46 : dotZ (uRowsMod.getD 46 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row47 : dotZ (uRowsMod.getD 47 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row48 : dotZ (uRowsMod.getD 48 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row49 : dotZ (uRowsMod.getD 49 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row50 : dotZ (uRowsMod.getD 50 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row51 : dotZ (uRowsMod.getD 51 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row52 : dotZ (uRowsMod.getD 52 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row53 : dotZ (uRowsMod.getD 53 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row54 : dotZ (uRowsMod.getD 54 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row55 : dotZ (uRowsMod.getD 55 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row56 : dotZ (uRowsMod.getD 56 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row57 : dotZ (uRowsMod.getD 57 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row58 : dotZ (uRowsMod.getD 58 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row59 : dotZ (uRowsMod.getD 59 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row60 : dotZ (uRowsMod.getD 60 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row61 : dotZ (uRowsMod.getD 61 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row62 : dotZ (uRowsMod.getD 62 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row63 : dotZ (uRowsMod.getD 63 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row64 : dotZ (uRowsMod.getD 64 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row65 : dotZ (uRowsMod.getD 65 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row66 : dotZ (uRowsMod.getD 66 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row67 : dotZ (uRowsMod.getD 67 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row68 : dotZ (uRowsMod.getD 68 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row69 : dotZ (uRowsMod.getD 69 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row70 : dotZ (uRowsMod.getD 70 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem k11row71 : dotZ (uRowsMod.getD 71 []) kerVals11 % 1009 = 0 := by decide +kernel
theorem kernel11_ok : reduceMat 1009 rowMatrix *ᵥ kernel11=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel11 uRowsMod kerVals11 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals11_eq
  intro i
  fin_cases i
  · exact k11row0
  · exact k11row1
  · exact k11row2
  · exact k11row3
  · exact k11row4
  · exact k11row5
  · exact k11row6
  · exact k11row7
  · exact k11row8
  · exact k11row9
  · exact k11row10
  · exact k11row11
  · exact k11row12
  · exact k11row13
  · exact k11row14
  · exact k11row15
  · exact k11row16
  · exact k11row17
  · exact k11row18
  · exact k11row19
  · exact k11row20
  · exact k11row21
  · exact k11row22
  · exact k11row23
  · exact k11row24
  · exact k11row25
  · exact k11row26
  · exact k11row27
  · exact k11row28
  · exact k11row29
  · exact k11row30
  · exact k11row31
  · exact k11row32
  · exact k11row33
  · exact k11row34
  · exact k11row35
  · exact k11row36
  · exact k11row37
  · exact k11row38
  · exact k11row39
  · exact k11row40
  · exact k11row41
  · exact k11row42
  · exact k11row43
  · exact k11row44
  · exact k11row45
  · exact k11row46
  · exact k11row47
  · exact k11row48
  · exact k11row49
  · exact k11row50
  · exact k11row51
  · exact k11row52
  · exact k11row53
  · exact k11row54
  · exact k11row55
  · exact k11row56
  · exact k11row57
  · exact k11row58
  · exact k11row59
  · exact k11row60
  · exact k11row61
  · exact k11row62
  · exact k11row63
  · exact k11row64
  · exact k11row65
  · exact k11row66
  · exact k11row67
  · exact k11row68
  · exact k11row69
  · exact k11row70
  · exact k11row71


end
end Conjectures.Erdos.P931.IntegerK16L3D7
