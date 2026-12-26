module
public import Erdos931.Integer.Parameters.K11L3D4.IntegerK11L3D4Shard18ModAssembly

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel0 : Fin 55→ZMod 1009 := fun i =>
  (if i.val < 27 then
      (if i.val < 13 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (289:ZMod 1009)
    else
      (if i.val < 2 then
      (254:ZMod 1009)
    else
      (606:ZMod 1009)))
    else
      (if i.val < 4 then
      (612:ZMod 1009)
    else
      (if i.val < 5 then
      (829:ZMod 1009)
    else
      (662:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (54:ZMod 1009)
    else
      (if i.val < 8 then
      (692:ZMod 1009)
    else
      (81:ZMod 1009)))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      (752:ZMod 1009)
    else
      (167:ZMod 1009))
    else
      (if i.val < 12 then
      (700:ZMod 1009)
    else
      (687:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (73:ZMod 1009)
    else
      (if i.val < 15 then
      (445:ZMod 1009)
    else
      (242:ZMod 1009)))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (109:ZMod 1009)
    else
      (376:ZMod 1009))
    else
      (if i.val < 19 then
      (179:ZMod 1009)
    else
      (34:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (932:ZMod 1009)
    else
      (if i.val < 22 then
      (663:ZMod 1009)
    else
      (679:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (172:ZMod 1009)
    else
      (532:ZMod 1009))
    else
      (if i.val < 26 then
      (727:ZMod 1009)
    else
      (889:ZMod 1009))))))
    else
      (if i.val < 41 then
      (if i.val < 34 then
      (if i.val < 30 then
      (if i.val < 28 then
      (767:ZMod 1009)
    else
      (if i.val < 29 then
      (50:ZMod 1009)
    else
      (761:ZMod 1009)))
    else
      (if i.val < 32 then
      (if i.val < 31 then
      (57:ZMod 1009)
    else
      (792:ZMod 1009))
    else
      (if i.val < 33 then
      (364:ZMod 1009)
    else
      (878:ZMod 1009))))
    else
      (if i.val < 37 then
      (if i.val < 35 then
      (359:ZMod 1009)
    else
      (if i.val < 36 then
      (517:ZMod 1009)
    else
      (614:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (521:ZMod 1009)
    else
      (745:ZMod 1009))
    else
      (if i.val < 40 then
      (222:ZMod 1009)
    else
      (518:ZMod 1009)))))
    else
      (if i.val < 48 then
      (if i.val < 44 then
      (if i.val < 42 then
      (465:ZMod 1009)
    else
      (if i.val < 43 then
      (426:ZMod 1009)
    else
      (982:ZMod 1009)))
    else
      (if i.val < 46 then
      (if i.val < 45 then
      (402:ZMod 1009)
    else
      (617:ZMod 1009))
    else
      (if i.val < 47 then
      (331:ZMod 1009)
    else
      (174:ZMod 1009))))
    else
      (if i.val < 51 then
      (if i.val < 49 then
      (666:ZMod 1009)
    else
      (if i.val < 50 then
      (876:ZMod 1009)
    else
      (348:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (711:ZMod 1009)
    else
      (1:ZMod 1009))
    else
      (if i.val < 54 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals0 : List ℕ := [289,254,606,612,829,662,54,692,81,752,167,700,687,73,445,242,109,376,179,34,932,663,679,172,532,727,889,767,50,761,57,792,364,878,359,517,614,521,745,222,518,465,426,982,402,617,331,174,666,876,348,711,1,0,0]
theorem kerVals0_eq : List.ofFn (fun k : Fin 55 => (kernel0 k).val) = kerVals0 := by decide +kernel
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
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 52) (colsLen := 55) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 52) (N := 55) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
end
end Conjectures.Erdos.P931.IntegerK11L3D4
