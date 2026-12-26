module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard23Kernel4

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel5 : Fin 60→ZMod 1009 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (160:ZMod 1009)
    else
      (if i.val < 2 then
      (368:ZMod 1009)
    else
      (69:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (854:ZMod 1009)
    else
      (67:ZMod 1009))
    else
      (if i.val < 6 then
      (167:ZMod 1009)
    else
      (986:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (403:ZMod 1009)
    else
      (783:ZMod 1009))
    else
      (if i.val < 10 then
      (451:ZMod 1009)
    else
      (81:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (774:ZMod 1009)
    else
      (682:ZMod 1009))
    else
      (if i.val < 14 then
      (544:ZMod 1009)
    else
      (113:ZMod 1009)))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (829:ZMod 1009)
    else
      (if i.val < 17 then
      (580:ZMod 1009)
    else
      (917:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (26:ZMod 1009)
    else
      (624:ZMod 1009))
    else
      (if i.val < 21 then
      (56:ZMod 1009)
    else
      (557:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (611:ZMod 1009)
    else
      (491:ZMod 1009))
    else
      (if i.val < 25 then
      (351:ZMod 1009)
    else
      (245:ZMod 1009)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (442:ZMod 1009)
    else
      (45:ZMod 1009))
    else
      (if i.val < 29 then
      (759:ZMod 1009)
    else
      (254:ZMod 1009))))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      (183:ZMod 1009)
    else
      (if i.val < 32 then
      (748:ZMod 1009)
    else
      (428:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (765:ZMod 1009)
    else
      (465:ZMod 1009))
    else
      (if i.val < 36 then
      (934:ZMod 1009)
    else
      (637:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (222:ZMod 1009)
    else
      (602:ZMod 1009))
    else
      (if i.val < 40 then
      (135:ZMod 1009)
    else
      (566:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (379:ZMod 1009)
    else
      (383:ZMod 1009))
    else
      (if i.val < 44 then
      (805:ZMod 1009)
    else
      (939:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (211:ZMod 1009)
    else
      (if i.val < 47 then
      (614:ZMod 1009)
    else
      (738:ZMod 1009)))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (104:ZMod 1009)
    else
      (151:ZMod 1009))
    else
      (if i.val < 51 then
      (603:ZMod 1009)
    else
      (405:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (354:ZMod 1009)
    else
      (871:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))))))
def kerVals5 : List ℕ := [160,368,69,854,67,167,986,403,783,451,81,774,682,544,113,829,580,917,26,624,56,557,611,491,351,245,442,45,759,254,183,748,428,765,465,934,637,222,602,135,566,379,383,805,939,211,614,738,104,151,603,405,354,871,0,0,0,0,0,1]
theorem kerVals5_eq : List.ofFn (fun k : Fin 60 => (kernel5 k).val) = kerVals5 := by decide +kernel
theorem k5row0 : dotZ (uRowsMod.getD 0 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row1 : dotZ (uRowsMod.getD 1 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row2 : dotZ (uRowsMod.getD 2 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row3 : dotZ (uRowsMod.getD 3 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row4 : dotZ (uRowsMod.getD 4 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row5 : dotZ (uRowsMod.getD 5 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row6 : dotZ (uRowsMod.getD 6 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row7 : dotZ (uRowsMod.getD 7 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row8 : dotZ (uRowsMod.getD 8 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row9 : dotZ (uRowsMod.getD 9 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row10 : dotZ (uRowsMod.getD 10 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row11 : dotZ (uRowsMod.getD 11 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row12 : dotZ (uRowsMod.getD 12 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row13 : dotZ (uRowsMod.getD 13 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row14 : dotZ (uRowsMod.getD 14 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row15 : dotZ (uRowsMod.getD 15 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row16 : dotZ (uRowsMod.getD 16 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row17 : dotZ (uRowsMod.getD 17 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row18 : dotZ (uRowsMod.getD 18 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row19 : dotZ (uRowsMod.getD 19 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row20 : dotZ (uRowsMod.getD 20 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row21 : dotZ (uRowsMod.getD 21 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row22 : dotZ (uRowsMod.getD 22 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row23 : dotZ (uRowsMod.getD 23 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row24 : dotZ (uRowsMod.getD 24 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row25 : dotZ (uRowsMod.getD 25 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row26 : dotZ (uRowsMod.getD 26 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row27 : dotZ (uRowsMod.getD 27 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row28 : dotZ (uRowsMod.getD 28 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row29 : dotZ (uRowsMod.getD 29 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row30 : dotZ (uRowsMod.getD 30 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row31 : dotZ (uRowsMod.getD 31 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row32 : dotZ (uRowsMod.getD 32 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row33 : dotZ (uRowsMod.getD 33 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row34 : dotZ (uRowsMod.getD 34 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row35 : dotZ (uRowsMod.getD 35 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row36 : dotZ (uRowsMod.getD 36 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row37 : dotZ (uRowsMod.getD 37 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row38 : dotZ (uRowsMod.getD 38 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row39 : dotZ (uRowsMod.getD 39 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row40 : dotZ (uRowsMod.getD 40 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row41 : dotZ (uRowsMod.getD 41 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row42 : dotZ (uRowsMod.getD 42 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row43 : dotZ (uRowsMod.getD 43 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row44 : dotZ (uRowsMod.getD 44 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row45 : dotZ (uRowsMod.getD 45 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row46 : dotZ (uRowsMod.getD 46 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row47 : dotZ (uRowsMod.getD 47 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row48 : dotZ (uRowsMod.getD 48 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row49 : dotZ (uRowsMod.getD 49 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row50 : dotZ (uRowsMod.getD 50 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row51 : dotZ (uRowsMod.getD 51 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row52 : dotZ (uRowsMod.getD 52 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem k5row53 : dotZ (uRowsMod.getD 53 []) kerVals5 % 1009 = 0 := by decide +kernel
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 54) (colsLen := 60) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 54) (N := 60) _ kernel5 uRowsMod kerVals5 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals5_eq
  intro i
  fin_cases i
  · exact k5row0
  · exact k5row1
  · exact k5row2
  · exact k5row3
  · exact k5row4
  · exact k5row5
  · exact k5row6
  · exact k5row7
  · exact k5row8
  · exact k5row9
  · exact k5row10
  · exact k5row11
  · exact k5row12
  · exact k5row13
  · exact k5row14
  · exact k5row15
  · exact k5row16
  · exact k5row17
  · exact k5row18
  · exact k5row19
  · exact k5row20
  · exact k5row21
  · exact k5row22
  · exact k5row23
  · exact k5row24
  · exact k5row25
  · exact k5row26
  · exact k5row27
  · exact k5row28
  · exact k5row29
  · exact k5row30
  · exact k5row31
  · exact k5row32
  · exact k5row33
  · exact k5row34
  · exact k5row35
  · exact k5row36
  · exact k5row37
  · exact k5row38
  · exact k5row39
  · exact k5row40
  · exact k5row41
  · exact k5row42
  · exact k5row43
  · exact k5row44
  · exact k5row45
  · exact k5row46
  · exact k5row47
  · exact k5row48
  · exact k5row49
  · exact k5row50
  · exact k5row51
  · exact k5row52
  · exact k5row53


end
end Conjectures.Erdos.P931.IntegerK12L3D5
