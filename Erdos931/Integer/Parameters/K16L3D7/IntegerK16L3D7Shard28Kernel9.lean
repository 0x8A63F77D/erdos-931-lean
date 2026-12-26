module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard27Kernel8

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def kernel9 : Fin 84→ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (666:ZMod 1009)
    else
      (757:ZMod 1009))
    else
      (if i.val < 3 then
      (888:ZMod 1009)
    else
      (if i.val < 4 then
      (486:ZMod 1009)
    else
      (377:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (760:ZMod 1009)
    else
      (530:ZMod 1009))
    else
      (if i.val < 8 then
      (681:ZMod 1009)
    else
      (if i.val < 9 then
      (126:ZMod 1009)
    else
      (116:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (929:ZMod 1009)
    else
      (512:ZMod 1009))
    else
      (if i.val < 13 then
      (301:ZMod 1009)
    else
      (if i.val < 14 then
      (798:ZMod 1009)
    else
      (445:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (537:ZMod 1009)
    else
      (if i.val < 17 then
      (661:ZMod 1009)
    else
      (411:ZMod 1009)))
    else
      (if i.val < 19 then
      (808:ZMod 1009)
    else
      (if i.val < 20 then
      (597:ZMod 1009)
    else
      (501:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (633:ZMod 1009)
    else
      (944:ZMod 1009))
    else
      (if i.val < 24 then
      (990:ZMod 1009)
    else
      (if i.val < 25 then
      (837:ZMod 1009)
    else
      (367:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (614:ZMod 1009)
    else
      (531:ZMod 1009))
    else
      (if i.val < 29 then
      (664:ZMod 1009)
    else
      (if i.val < 30 then
      (434:ZMod 1009)
    else
      (62:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (17:ZMod 1009)
    else
      (383:ZMod 1009))
    else
      (if i.val < 34 then
      (198:ZMod 1009)
    else
      (if i.val < 35 then
      (158:ZMod 1009)
    else
      (586:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (343:ZMod 1009)
    else
      (if i.val < 38 then
      (137:ZMod 1009)
    else
      (314:ZMod 1009)))
    else
      (if i.val < 40 then
      (278:ZMod 1009)
    else
      (if i.val < 41 then
      (688:ZMod 1009)
    else
      (251:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (680:ZMod 1009)
    else
      (41:ZMod 1009))
    else
      (if i.val < 45 then
      (907:ZMod 1009)
    else
      (if i.val < 46 then
      (983:ZMod 1009)
    else
      (297:ZMod 1009))))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (1006:ZMod 1009)
    else
      (658:ZMod 1009))
    else
      (if i.val < 50 then
      (391:ZMod 1009)
    else
      (if i.val < 51 then
      (669:ZMod 1009)
    else
      (869:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (733:ZMod 1009)
    else
      (425:ZMod 1009))
    else
      (if i.val < 55 then
      (228:ZMod 1009)
    else
      (if i.val < 56 then
      (693:ZMod 1009)
    else
      (293:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (335:ZMod 1009)
    else
      (if i.val < 59 then
      (617:ZMod 1009)
    else
      (635:ZMod 1009)))
    else
      (if i.val < 61 then
      (150:ZMod 1009)
    else
      (if i.val < 62 then
      (738:ZMod 1009)
    else
      (426:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (862:ZMod 1009)
    else
      (506:ZMod 1009))
    else
      (if i.val < 66 then
      (550:ZMod 1009)
    else
      (if i.val < 67 then
      (394:ZMod 1009)
    else
      (625:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (86:ZMod 1009)
    else
      (869:ZMod 1009))
    else
      (if i.val < 71 then
      (267:ZMod 1009)
    else
      (if i.val < 72 then
      (307:ZMod 1009)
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
      (1:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))))
def kerVals9 : List ℕ := [666,757,888,486,377,760,530,681,126,116,929,512,301,798,445,537,661,411,808,597,501,633,944,990,837,367,614,531,664,434,62,17,383,198,158,586,343,137,314,278,688,251,680,41,907,983,297,1006,658,391,669,869,733,425,228,693,293,335,617,635,150,738,426,862,506,550,394,625,86,869,267,307,0,0,0,0,0,0,0,0,0,1,0,0]
theorem kerVals9_eq : List.ofFn (fun k : Fin 84 => (kernel9 k).val) = kerVals9 := by decide +kernel
theorem k9row0 : dotZ (uRowsMod.getD 0 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row1 : dotZ (uRowsMod.getD 1 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row2 : dotZ (uRowsMod.getD 2 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row3 : dotZ (uRowsMod.getD 3 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row4 : dotZ (uRowsMod.getD 4 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row5 : dotZ (uRowsMod.getD 5 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row6 : dotZ (uRowsMod.getD 6 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row7 : dotZ (uRowsMod.getD 7 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row8 : dotZ (uRowsMod.getD 8 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row9 : dotZ (uRowsMod.getD 9 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row10 : dotZ (uRowsMod.getD 10 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row11 : dotZ (uRowsMod.getD 11 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row12 : dotZ (uRowsMod.getD 12 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row13 : dotZ (uRowsMod.getD 13 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row14 : dotZ (uRowsMod.getD 14 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row15 : dotZ (uRowsMod.getD 15 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row16 : dotZ (uRowsMod.getD 16 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row17 : dotZ (uRowsMod.getD 17 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row18 : dotZ (uRowsMod.getD 18 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row19 : dotZ (uRowsMod.getD 19 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row20 : dotZ (uRowsMod.getD 20 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row21 : dotZ (uRowsMod.getD 21 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row22 : dotZ (uRowsMod.getD 22 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row23 : dotZ (uRowsMod.getD 23 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row24 : dotZ (uRowsMod.getD 24 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row25 : dotZ (uRowsMod.getD 25 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row26 : dotZ (uRowsMod.getD 26 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row27 : dotZ (uRowsMod.getD 27 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row28 : dotZ (uRowsMod.getD 28 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row29 : dotZ (uRowsMod.getD 29 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row30 : dotZ (uRowsMod.getD 30 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row31 : dotZ (uRowsMod.getD 31 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row32 : dotZ (uRowsMod.getD 32 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row33 : dotZ (uRowsMod.getD 33 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row34 : dotZ (uRowsMod.getD 34 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row35 : dotZ (uRowsMod.getD 35 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row36 : dotZ (uRowsMod.getD 36 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row37 : dotZ (uRowsMod.getD 37 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row38 : dotZ (uRowsMod.getD 38 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row39 : dotZ (uRowsMod.getD 39 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row40 : dotZ (uRowsMod.getD 40 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row41 : dotZ (uRowsMod.getD 41 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row42 : dotZ (uRowsMod.getD 42 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row43 : dotZ (uRowsMod.getD 43 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row44 : dotZ (uRowsMod.getD 44 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row45 : dotZ (uRowsMod.getD 45 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row46 : dotZ (uRowsMod.getD 46 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row47 : dotZ (uRowsMod.getD 47 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row48 : dotZ (uRowsMod.getD 48 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row49 : dotZ (uRowsMod.getD 49 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row50 : dotZ (uRowsMod.getD 50 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row51 : dotZ (uRowsMod.getD 51 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row52 : dotZ (uRowsMod.getD 52 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row53 : dotZ (uRowsMod.getD 53 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row54 : dotZ (uRowsMod.getD 54 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row55 : dotZ (uRowsMod.getD 55 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row56 : dotZ (uRowsMod.getD 56 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row57 : dotZ (uRowsMod.getD 57 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row58 : dotZ (uRowsMod.getD 58 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row59 : dotZ (uRowsMod.getD 59 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row60 : dotZ (uRowsMod.getD 60 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row61 : dotZ (uRowsMod.getD 61 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row62 : dotZ (uRowsMod.getD 62 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row63 : dotZ (uRowsMod.getD 63 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row64 : dotZ (uRowsMod.getD 64 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row65 : dotZ (uRowsMod.getD 65 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row66 : dotZ (uRowsMod.getD 66 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row67 : dotZ (uRowsMod.getD 67 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row68 : dotZ (uRowsMod.getD 68 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row69 : dotZ (uRowsMod.getD 69 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row70 : dotZ (uRowsMod.getD 70 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem k9row71 : dotZ (uRowsMod.getD 71 []) kerVals9 % 1009 = 0 := by decide +kernel
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 72) (colsLen := 84) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 72) (N := 84) _ kernel9 uRowsMod kerVals9 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals9_eq
  intro i
  fin_cases i
  · exact k9row0
  · exact k9row1
  · exact k9row2
  · exact k9row3
  · exact k9row4
  · exact k9row5
  · exact k9row6
  · exact k9row7
  · exact k9row8
  · exact k9row9
  · exact k9row10
  · exact k9row11
  · exact k9row12
  · exact k9row13
  · exact k9row14
  · exact k9row15
  · exact k9row16
  · exact k9row17
  · exact k9row18
  · exact k9row19
  · exact k9row20
  · exact k9row21
  · exact k9row22
  · exact k9row23
  · exact k9row24
  · exact k9row25
  · exact k9row26
  · exact k9row27
  · exact k9row28
  · exact k9row29
  · exact k9row30
  · exact k9row31
  · exact k9row32
  · exact k9row33
  · exact k9row34
  · exact k9row35
  · exact k9row36
  · exact k9row37
  · exact k9row38
  · exact k9row39
  · exact k9row40
  · exact k9row41
  · exact k9row42
  · exact k9row43
  · exact k9row44
  · exact k9row45
  · exact k9row46
  · exact k9row47
  · exact k9row48
  · exact k9row49
  · exact k9row50
  · exact k9row51
  · exact k9row52
  · exact k9row53
  · exact k9row54
  · exact k9row55
  · exact k9row56
  · exact k9row57
  · exact k9row58
  · exact k9row59
  · exact k9row60
  · exact k9row61
  · exact k9row62
  · exact k9row63
  · exact k9row64
  · exact k9row65
  · exact k9row66
  · exact k9row67
  · exact k9row68
  · exact k9row69
  · exact k9row70
  · exact k9row71
end
end Conjectures.Erdos.P931.IntegerK16L3D7
