module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 10+3, integer slope 4: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK10L3D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 48→Col 5 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      ⟨1,0,0,by decide⟩
    else
      (if i.val < 2 then
      ⟨3,0,0,by decide⟩
    else
      ⟨5,0,0,by decide⟩))
    else
      (if i.val < 4 then
      ⟨7,0,0,by decide⟩
    else
      (if i.val < 5 then
      ⟨9,0,0,by decide⟩
    else
      ⟨11,0,0,by decide⟩)))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      ⟨13,0,0,by decide⟩
    else
      (if i.val < 8 then
      ⟨1,2,0,by decide⟩
    else
      ⟨3,2,0,by decide⟩))
    else
      (if i.val < 10 then
      ⟨5,2,0,by decide⟩
    else
      (if i.val < 11 then
      ⟨0,0,1,by decide⟩
    else
      ⟨2,0,1,by decide⟩))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      ⟨4,0,1,by decide⟩
    else
      (if i.val < 14 then
      ⟨6,0,1,by decide⟩
    else
      ⟨8,0,1,by decide⟩))
    else
      (if i.val < 16 then
      ⟨10,0,1,by decide⟩
    else
      (if i.val < 17 then
      ⟨12,0,1,by decide⟩
    else
      ⟨0,2,1,by decide⟩)))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      ⟨2,2,1,by decide⟩
    else
      (if i.val < 20 then
      ⟨4,2,1,by decide⟩
    else
      ⟨1,0,2,by decide⟩))
    else
      (if i.val < 22 then
      ⟨3,0,2,by decide⟩
    else
      (if i.val < 23 then
      ⟨5,0,2,by decide⟩
    else
      ⟨7,0,2,by decide⟩)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      ⟨9,0,2,by decide⟩
    else
      (if i.val < 26 then
      ⟨11,0,2,by decide⟩
    else
      ⟨1,2,2,by decide⟩))
    else
      (if i.val < 28 then
      ⟨3,2,2,by decide⟩
    else
      (if i.val < 29 then
      ⟨0,0,3,by decide⟩
    else
      ⟨2,0,3,by decide⟩)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      ⟨4,0,3,by decide⟩
    else
      (if i.val < 32 then
      ⟨6,0,3,by decide⟩
    else
      ⟨8,0,3,by decide⟩))
    else
      (if i.val < 34 then
      ⟨10,0,3,by decide⟩
    else
      (if i.val < 35 then
      ⟨0,2,3,by decide⟩
    else
      ⟨2,2,3,by decide⟩))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      ⟨1,0,4,by decide⟩
    else
      (if i.val < 38 then
      ⟨3,0,4,by decide⟩
    else
      ⟨5,0,4,by decide⟩))
    else
      (if i.val < 40 then
      ⟨7,0,4,by decide⟩
    else
      (if i.val < 41 then
      ⟨9,0,4,by decide⟩
    else
      ⟨1,2,4,by decide⟩)))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      ⟨0,0,5,by decide⟩
    else
      (if i.val < 44 then
      ⟨2,0,5,by decide⟩
    else
      ⟨4,0,5,by decide⟩))
    else
      (if i.val < 46 then
      ⟨6,0,5,by decide⟩
    else
      (if i.val < 47 then
      ⟨8,0,5,by decide⟩
    else
      ⟨0,2,5,by decide⟩))))))
def rowRow0 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (-368640:ℤ)
    else
      (-368640:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-368640:ℤ)
    else
      (if j.val < 14 then
      (-368640:ℤ)
    else
      (-368640:ℤ)))
    else
      (if j.val < 16 then
      (-368640:ℤ)
    else
      (if j.val < 17 then
      (-368640:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (135895449600:ℤ)))
    else
      (if j.val < 22 then
      (135895449600:ℤ)
    else
      (if j.val < 23 then
      (135895449600:ℤ)
    else
      (135895449600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (135895449600:ℤ)
    else
      (if j.val < 26 then
      (135895449600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-50096498540544000:ℤ)
    else
      (-50096498540544000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-50096498540544000:ℤ)
    else
      (if j.val < 32 then
      (-50096498540544000:ℤ)
    else
      (-50096498540544000:ℤ)))
    else
      (if j.val < 34 then
      (-50096498540544000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (18467573221986140160000:ℤ)
    else
      (if j.val < 38 then
      (18467573221986140160000:ℤ)
    else
      (18467573221986140160000:ℤ)))
    else
      (if j.val < 40 then
      (18467573221986140160000:ℤ)
    else
      (if j.val < 41 then
      (18467573221986140160000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-6807886192552970708582400000:ℤ)
    else
      (if j.val < 44 then
      (-6807886192552970708582400000:ℤ)
    else
      (-6807886192552970708582400000:ℤ)))
    else
      (if j.val < 46 then
      (-6807886192552970708582400000:ℤ)
    else
      (if j.val < 47 then
      (-6807886192552970708582400000:ℤ)
    else
      (0:ℤ)))))))
def rowRow1 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (1:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 16 then
      (1:ℤ)
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (-737280:ℤ)))
    else
      (if j.val < 22 then
      (-737280:ℤ)
    else
      (if j.val < 23 then
      (-737280:ℤ)
    else
      (-737280:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-737280:ℤ)
    else
      (if j.val < 26 then
      (-737280:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (407686348800:ℤ)
    else
      (407686348800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (407686348800:ℤ)
    else
      (if j.val < 32 then
      (407686348800:ℤ)
    else
      (407686348800:ℤ)))
    else
      (if j.val < 34 then
      (407686348800:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-200385994162176000:ℤ)
    else
      (if j.val < 38 then
      (-200385994162176000:ℤ)
    else
      (-200385994162176000:ℤ)))
    else
      (if j.val < 40 then
      (-200385994162176000:ℤ)
    else
      (if j.val < 41 then
      (-200385994162176000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (92337866109930700800000:ℤ)
    else
      (if j.val < 44 then
      (92337866109930700800000:ℤ)
    else
      (92337866109930700800000:ℤ)))
    else
      (if j.val < 46 then
      (92337866109930700800000:ℤ)
    else
      (if j.val < 47 then
      (92337866109930700800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow2 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (-737280:ℤ)
    else
      (-737280:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-737280:ℤ)
    else
      (if j.val < 14 then
      (-737280:ℤ)
    else
      (-737280:ℤ)))
    else
      (if j.val < 16 then
      (-737280:ℤ)
    else
      (if j.val < 17 then
      (-737280:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (543581798400:ℤ)))
    else
      (if j.val < 22 then
      (543581798400:ℤ)
    else
      (if j.val < 23 then
      (543581798400:ℤ)
    else
      (543581798400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (543581798400:ℤ)
    else
      (if j.val < 26 then
      (543581798400:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-400771988324352000:ℤ)
    else
      (-400771988324352000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-400771988324352000:ℤ)
    else
      (if j.val < 32 then
      (-400771988324352000:ℤ)
    else
      (-400771988324352000:ℤ)))
    else
      (if j.val < 34 then
      (-400771988324352000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (295481171551778242560000:ℤ)
    else
      (if j.val < 38 then
      (295481171551778242560000:ℤ)
    else
      (295481171551778242560000:ℤ)))
    else
      (if j.val < 40 then
      (295481171551778242560000:ℤ)
    else
      (if j.val < 41 then
      (295481171551778242560000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-217852358161695062674636800000:ℤ)
    else
      (if j.val < 44 then
      (-217852358161695062674636800000:ℤ)
    else
      (-217852358161695062674636800000:ℤ)))
    else
      (if j.val < 46 then
      (-217852358161695062674636800000:ℤ)
    else
      (if j.val < 47 then
      (-217852358161695062674636800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow3 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (if j.val < 11 then
      (184320:ℤ)
    else
      (184320:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (184320:ℤ)
    else
      (if j.val < 14 then
      (184320:ℤ)
    else
      (184320:ℤ)))
    else
      (if j.val < 16 then
      (184320:ℤ)
    else
      (if j.val < 17 then
      (184320:ℤ)
    else
      (737280:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (737280:ℤ)
    else
      (if j.val < 20 then
      (737280:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 22 then
      (33973862400:ℤ)
    else
      (if j.val < 23 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (33973862400:ℤ)
    else
      (if j.val < 26 then
      (33973862400:ℤ)
    else
      (135895449600:ℤ)))
    else
      (if j.val < 28 then
      (135895449600:ℤ)
    else
      (if j.val < 29 then
      (6262062317568000:ℤ)
    else
      (6262062317568000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (6262062317568000:ℤ)
    else
      (if j.val < 32 then
      (6262062317568000:ℤ)
    else
      (6262062317568000:ℤ)))
    else
      (if j.val < 34 then
      (6262062317568000:ℤ)
    else
      (if j.val < 35 then
      (25048249270272000:ℤ)
    else
      (25048249270272000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1154223326374133760000:ℤ)
    else
      (if j.val < 38 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ)))
    else
      (if j.val < 40 then
      (1154223326374133760000:ℤ)
    else
      (if j.val < 41 then
      (1154223326374133760000:ℤ)
    else
      (4616893305496535040000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (212746443517280334643200000:ℤ)
    else
      (if j.val < 44 then
      (212746443517280334643200000:ℤ)
    else
      (212746443517280334643200000:ℤ)))
    else
      (if j.val < 46 then
      (212746443517280334643200000:ℤ)
    else
      (if j.val < 47 then
      (212746443517280334643200000:ℤ)
    else
      (850985774069121338572800000:ℤ)))))))
def rowRow4 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (1:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 16 then
      (1:ℤ)
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (4:ℤ)
    else
      (if j.val < 20 then
      (4:ℤ)
    else
      (368640:ℤ)))
    else
      (if j.val < 22 then
      (368640:ℤ)
    else
      (if j.val < 23 then
      (368640:ℤ)
    else
      (368640:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (368640:ℤ)
    else
      (if j.val < 26 then
      (368640:ℤ)
    else
      (1474560:ℤ)))
    else
      (if j.val < 28 then
      (1474560:ℤ)
    else
      (if j.val < 29 then
      (101921587200:ℤ)
    else
      (101921587200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (101921587200:ℤ)
    else
      (if j.val < 32 then
      (101921587200:ℤ)
    else
      (101921587200:ℤ)))
    else
      (if j.val < 34 then
      (101921587200:ℤ)
    else
      (if j.val < 35 then
      (407686348800:ℤ)
    else
      (407686348800:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (25048249270272000:ℤ)
    else
      (if j.val < 38 then
      (25048249270272000:ℤ)
    else
      (25048249270272000:ℤ)))
    else
      (if j.val < 40 then
      (25048249270272000:ℤ)
    else
      (if j.val < 41 then
      (25048249270272000:ℤ)
    else
      (100192997081088000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (5771116631870668800000:ℤ)
    else
      (if j.val < 44 then
      (5771116631870668800000:ℤ)
    else
      (5771116631870668800000:ℤ)))
    else
      (if j.val < 46 then
      (5771116631870668800000:ℤ)
    else
      (if j.val < 47 then
      (5771116631870668800000:ℤ)
    else
      (23084466527482675200000:ℤ)))))))
def rowRow5 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (if j.val < 11 then
      (368640:ℤ)
    else
      (368640:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (368640:ℤ)
    else
      (if j.val < 14 then
      (368640:ℤ)
    else
      (368640:ℤ)))
    else
      (if j.val < 16 then
      (368640:ℤ)
    else
      (if j.val < 17 then
      (368640:ℤ)
    else
      (1474560:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1474560:ℤ)
    else
      (if j.val < 20 then
      (1474560:ℤ)
    else
      (135895449600:ℤ)))
    else
      (if j.val < 22 then
      (135895449600:ℤ)
    else
      (if j.val < 23 then
      (135895449600:ℤ)
    else
      (135895449600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (135895449600:ℤ)
    else
      (if j.val < 26 then
      (135895449600:ℤ)
    else
      (543581798400:ℤ)))
    else
      (if j.val < 28 then
      (543581798400:ℤ)
    else
      (if j.val < 29 then
      (50096498540544000:ℤ)
    else
      (50096498540544000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (50096498540544000:ℤ)
    else
      (if j.val < 32 then
      (50096498540544000:ℤ)
    else
      (50096498540544000:ℤ)))
    else
      (if j.val < 34 then
      (50096498540544000:ℤ)
    else
      (if j.val < 35 then
      (200385994162176000:ℤ)
    else
      (200385994162176000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (18467573221986140160000:ℤ)
    else
      (if j.val < 38 then
      (18467573221986140160000:ℤ)
    else
      (18467573221986140160000:ℤ)))
    else
      (if j.val < 40 then
      (18467573221986140160000:ℤ)
    else
      (if j.val < 41 then
      (18467573221986140160000:ℤ)
    else
      (73870292887944560640000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (6807886192552970708582400000:ℤ)
    else
      (if j.val < 44 then
      (6807886192552970708582400000:ℤ)
    else
      (6807886192552970708582400000:ℤ)))
    else
      (if j.val < 46 then
      (6807886192552970708582400000:ℤ)
    else
      (if j.val < 47 then
      (6807886192552970708582400000:ℤ)
    else
      (27231544770211882834329600000:ℤ)))))))
def rowRow6 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (737280:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (737280:ℤ)
    else
      (if j.val < 20 then
      (737280:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (135895449600:ℤ)))
    else
      (if j.val < 28 then
      (135895449600:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (25048249270272000:ℤ)
    else
      (25048249270272000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (4616893305496535040000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (850985774069121338572800000:ℤ)))))))
def rowRow7 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (3:ℤ)
    else
      (5:ℤ)))
    else
      (if j.val < 4 then
      (7:ℤ)
    else
      (if j.val < 5 then
      (9:ℤ)
    else
      (11:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (-737280:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-1474560:ℤ)
    else
      (if j.val < 14 then
      (-2211840:ℤ)
    else
      (-2949120:ℤ)))
    else
      (if j.val < 16 then
      (-3686400:ℤ)
    else
      (if j.val < 17 then
      (-4423680:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (135895449600:ℤ)))
    else
      (if j.val < 22 then
      (407686348800:ℤ)
    else
      (if j.val < 23 then
      (679477248000:ℤ)
    else
      (951268147200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1223059046400:ℤ)
    else
      (if j.val < 26 then
      (1494849945600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (-100192997081088000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-200385994162176000:ℤ)
    else
      (if j.val < 32 then
      (-300578991243264000:ℤ)
    else
      (-400771988324352000:ℤ)))
    else
      (if j.val < 34 then
      (-500964985405440000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (18467573221986140160000:ℤ)
    else
      (if j.val < 38 then
      (55402719665958420480000:ℤ)
    else
      (92337866109930700800000:ℤ)))
    else
      (if j.val < 40 then
      (129273012553902981120000:ℤ)
    else
      (if j.val < 41 then
      (166208158997875261440000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (-13615772385105941417164800000:ℤ)
    else
      (-27231544770211882834329600000:ℤ)))
    else
      (if j.val < 46 then
      (-40847317155317824251494400000:ℤ)
    else
      (if j.val < 47 then
      (-54463089540423765668659200000:ℤ)
    else
      (0:ℤ)))))))
def rowRow8 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (3:ℤ)
    else
      (5:ℤ)))
    else
      (if j.val < 4 then
      (7:ℤ)
    else
      (if j.val < 5 then
      (9:ℤ)
    else
      (11:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (12:ℤ)))
    else
      (if j.val < 10 then
      (20:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (368640:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (737280:ℤ)
    else
      (if j.val < 14 then
      (1105920:ℤ)
    else
      (1474560:ℤ)))
    else
      (if j.val < 16 then
      (1843200:ℤ)
    else
      (if j.val < 17 then
      (2211840:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1474560:ℤ)
    else
      (if j.val < 20 then
      (2949120:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 22 then
      (101921587200:ℤ)
    else
      (if j.val < 23 then
      (169869312000:ℤ)
    else
      (237817036800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (305764761600:ℤ)
    else
      (if j.val < 26 then
      (373712486400:ℤ)
    else
      (135895449600:ℤ)))
    else
      (if j.val < 28 then
      (407686348800:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (12524124635136000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (25048249270272000:ℤ)
    else
      (if j.val < 32 then
      (37572373905408000:ℤ)
    else
      (50096498540544000:ℤ)))
    else
      (if j.val < 34 then
      (62620623175680000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (50096498540544000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1154223326374133760000:ℤ)
    else
      (if j.val < 38 then
      (3462669979122401280000:ℤ)
    else
      (5771116631870668800000:ℤ)))
    else
      (if j.val < 40 then
      (8079563284618936320000:ℤ)
    else
      (if j.val < 41 then
      (10388009937367203840000:ℤ)
    else
      (4616893305496535040000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (425492887034560669286400000:ℤ)
    else
      (850985774069121338572800000:ℤ)))
    else
      (if j.val < 46 then
      (1276478661103682007859200000:ℤ)
    else
      (if j.val < 47 then
      (1701971548138242677145600000:ℤ)
    else
      (0:ℤ)))))))
def rowRow9 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (3:ℤ)
    else
      (if j.val < 2 then
      (27:ℤ)
    else
      (243:ℤ)))
    else
      (if j.val < 4 then
      (2187:ℤ)
    else
      (if j.val < 5 then
      (19683:ℤ)
    else
      (177147:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1594323:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (552960:ℤ)
    else
      (4976640:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (44789760:ℤ)
    else
      (if j.val < 14 then
      (403107840:ℤ)
    else
      (3627970560:ℤ)))
    else
      (if j.val < 16 then
      (32651735040:ℤ)
    else
      (if j.val < 17 then
      (293865615360:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (917294284800:ℤ)))
    else
      (if j.val < 22 then
      (8255648563200:ℤ)
    else
      (if j.val < 23 then
      (74300837068800:ℤ)
    else
      (668707533619200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (6018367802572800:ℤ)
    else
      (if j.val < 26 then
      (54165310223155200:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (169075682574336000:ℤ)
    else
      (1521681143169024000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (13695130288521216000:ℤ)
    else
      (if j.val < 32 then
      (123256172596690944000:ℤ)
    else
      (1109305553370218496000:ℤ)))
    else
      (if j.val < 34 then
      (9983749980331966464000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (280476268308914503680000:ℤ)
    else
      (if j.val < 38 then
      (2524286414780230533120000:ℤ)
    else
      (22718577733022074798080000:ℤ)))
    else
      (if j.val < 40 then
      (204467199597198673182720000:ℤ)
    else
      (if j.val < 41 then
      (1840204796374788058644480000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (51697385774699121318297600000:ℤ)
    else
      (if j.val < 44 then
      (465276471972292091864678400000:ℤ)
    else
      (4187488247750628826782105600000:ℤ)))
    else
      (if j.val < 46 then
      (37687394229755659441038950400000:ℤ)
    else
      (if j.val < 47 then
      (339186548067800934969350553600000:ℤ)
    else
      (0:ℤ)))))))
def rowRow10 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (9:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (81:ℤ)
    else
      (if j.val < 14 then
      (729:ℤ)
    else
      (6561:ℤ)))
    else
      (if j.val < 16 then
      (59049:ℤ)
    else
      (if j.val < 17 then
      (531441:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (3317760:ℤ)))
    else
      (if j.val < 22 then
      (29859840:ℤ)
    else
      (if j.val < 23 then
      (268738560:ℤ)
    else
      (2418647040:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (21767823360:ℤ)
    else
      (if j.val < 26 then
      (195910410240:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (917294284800:ℤ)
    else
      (8255648563200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (74300837068800:ℤ)
    else
      (if j.val < 32 then
      (668707533619200:ℤ)
    else
      (6018367802572800:ℤ)))
    else
      (if j.val < 34 then
      (54165310223155200:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (2028908190892032000:ℤ)
    else
      (if j.val < 38 then
      (18260173718028288000:ℤ)
    else
      (164341563462254592000:ℤ)))
    else
      (if j.val < 40 then
      (1479074071160291328000:ℤ)
    else
      (if j.val < 41 then
      (13311666640442621952000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (467460447181524172800000:ℤ)
    else
      (if j.val < 44 then
      (4207144024633717555200000:ℤ)
    else
      (37864296221703457996800000:ℤ)))
    else
      (if j.val < 46 then
      (340778665995331121971200000:ℤ)
    else
      (if j.val < 47 then
      (3067007993957980097740800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow11 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (3:ℤ)
    else
      (if j.val < 2 then
      (27:ℤ)
    else
      (243:ℤ)))
    else
      (if j.val < 4 then
      (2187:ℤ)
    else
      (if j.val < 5 then
      (19683:ℤ)
    else
      (177147:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1594323:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1105920:ℤ)
    else
      (9953280:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (89579520:ℤ)
    else
      (if j.val < 14 then
      (806215680:ℤ)
    else
      (7255941120:ℤ)))
    else
      (if j.val < 16 then
      (65303470080:ℤ)
    else
      (if j.val < 17 then
      (587731230720:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (3669177139200:ℤ)))
    else
      (if j.val < 22 then
      (33022594252800:ℤ)
    else
      (if j.val < 23 then
      (297203348275200:ℤ)
    else
      (2674830134476800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (24073471210291200:ℤ)
    else
      (if j.val < 26 then
      (216661240892620800:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (1352605460594688000:ℤ)
    else
      (12173449145352192000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (109561042308169728000:ℤ)
    else
      (if j.val < 32 then
      (986049380773527552000:ℤ)
    else
      (8874444426961747968000:ℤ)))
    else
      (if j.val < 34 then
      (79869999842655731712000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4487620292942632058880000:ℤ)
    else
      (if j.val < 38 then
      (40388582636483688529920000:ℤ)
    else
      (363497243728353196769280000:ℤ)))
    else
      (if j.val < 40 then
      (3271475193555178770923520000:ℤ)
    else
      (if j.val < 41 then
      (29443276741996608938311680000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (1654316344790371882185523200000:ℤ)
    else
      (if j.val < 44 then
      (14888847103113346939669708800000:ℤ)
    else
      (133999623928020122457027379200000:ℤ)))
    else
      (if j.val < 46 then
      (1205996615352181102113246412800000:ℤ)
    else
      (if j.val < 47 then
      (10853969538169629919019217715200000:ℤ)
    else
      (0:ℤ)))))))
def rowRow12 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (3:ℤ)
    else
      (if j.val < 2 then
      (27:ℤ)
    else
      (243:ℤ)))
    else
      (if j.val < 4 then
      (2187:ℤ)
    else
      (if j.val < 5 then
      (19683:ℤ)
    else
      (177147:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1594323:ℤ)
    else
      (if j.val < 8 then
      (12:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 10 then
      (972:ℤ)
    else
      (if j.val < 11 then
      (-276480:ℤ)
    else
      (-2488320:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-22394880:ℤ)
    else
      (if j.val < 14 then
      (-201553920:ℤ)
    else
      (-1813985280:ℤ)))
    else
      (if j.val < 16 then
      (-16325867520:ℤ)
    else
      (if j.val < 17 then
      (-146932807680:ℤ)
    else
      (-1105920:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-9953280:ℤ)
    else
      (if j.val < 20 then
      (-89579520:ℤ)
    else
      (229323571200:ℤ)))
    else
      (if j.val < 22 then
      (2063912140800:ℤ)
    else
      (if j.val < 23 then
      (18575209267200:ℤ)
    else
      (167176883404800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1504591950643200:ℤ)
    else
      (if j.val < 26 then
      (13541327555788800:ℤ)
    else
      (917294284800:ℤ)))
    else
      (if j.val < 28 then
      (8255648563200:ℤ)
    else
      (if j.val < 29 then
      (-21134460321792000:ℤ)
    else
      (-190210142896128000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-1711891286065152000:ℤ)
    else
      (if j.val < 32 then
      (-15407021574586368000:ℤ)
    else
      (-138663194171277312000:ℤ)))
    else
      (if j.val < 34 then
      (-1247968747541495808000:ℤ)
    else
      (if j.val < 35 then
      (-84537841287168000:ℤ)
    else
      (-760840571584512000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (17529766769307156480000:ℤ)
    else
      (if j.val < 38 then
      (157767900923764408320000:ℤ)
    else
      (1419911108313879674880000:ℤ)))
    else
      (if j.val < 40 then
      (12779199974824917073920000:ℤ)
    else
      (if j.val < 41 then
      (115012799773424253665280000:ℤ)
    else
      (70119067077228625920000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-1615543305459347541196800000:ℤ)
    else
      (if j.val < 44 then
      (-14539889749134127870771200000:ℤ)
    else
      (-130859007742207150836940800000:ℤ)))
    else
      (if j.val < 46 then
      (-1177731069679864357532467200000:ℤ)
    else
      (if j.val < 47 then
      (-10599579627118779217792204800000:ℤ)
    else
      (-6462173221837390164787200000:ℤ)))))))
def rowRow13 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (9:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (81:ℤ)
    else
      (if j.val < 14 then
      (729:ℤ)
    else
      (6561:ℤ)))
    else
      (if j.val < 16 then
      (59049:ℤ)
    else
      (if j.val < 17 then
      (531441:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (36:ℤ)
    else
      (if j.val < 20 then
      (324:ℤ)
    else
      (-1658880:ℤ)))
    else
      (if j.val < 22 then
      (-14929920:ℤ)
    else
      (if j.val < 23 then
      (-134369280:ℤ)
    else
      (-1209323520:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-10883911680:ℤ)
    else
      (if j.val < 26 then
      (-97955205120:ℤ)
    else
      (-6635520:ℤ)))
    else
      (if j.val < 28 then
      (-59719680:ℤ)
    else
      (if j.val < 29 then
      (229323571200:ℤ)
    else
      (2063912140800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (18575209267200:ℤ)
    else
      (if j.val < 32 then
      (167176883404800:ℤ)
    else
      (1504591950643200:ℤ)))
    else
      (if j.val < 34 then
      (13541327555788800:ℤ)
    else
      (if j.val < 35 then
      (917294284800:ℤ)
    else
      (8255648563200:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-253613523861504000:ℤ)
    else
      (if j.val < 38 then
      (-2282521714753536000:ℤ)
    else
      (-20542695432781824000:ℤ)))
    else
      (if j.val < 40 then
      (-184884258895036416000:ℤ)
    else
      (if j.val < 41 then
      (-1663958330055327744000:ℤ)
    else
      (-1014454095446016000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (29216277948845260800000:ℤ)
    else
      (if j.val < 44 then
      (262946501539607347200000:ℤ)
    else
      (2366518513856466124800000:ℤ)))
    else
      (if j.val < 46 then
      (21298666624708195123200000:ℤ)
    else
      (if j.val < 47 then
      (191687999622373756108800000:ℤ)
    else
      (116865111795381043200000:ℤ)))))))
def rowRow14 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (3:ℤ)
    else
      (if j.val < 2 then
      (27:ℤ)
    else
      (243:ℤ)))
    else
      (if j.val < 4 then
      (2187:ℤ)
    else
      (if j.val < 5 then
      (19683:ℤ)
    else
      (177147:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1594323:ℤ)
    else
      (if j.val < 8 then
      (12:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 10 then
      (972:ℤ)
    else
      (if j.val < 11 then
      (-552960:ℤ)
    else
      (-4976640:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-44789760:ℤ)
    else
      (if j.val < 14 then
      (-403107840:ℤ)
    else
      (-3627970560:ℤ)))
    else
      (if j.val < 16 then
      (-32651735040:ℤ)
    else
      (if j.val < 17 then
      (-293865615360:ℤ)
    else
      (-2211840:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-19906560:ℤ)
    else
      (if j.val < 20 then
      (-179159040:ℤ)
    else
      (917294284800:ℤ)))
    else
      (if j.val < 22 then
      (8255648563200:ℤ)
    else
      (if j.val < 23 then
      (74300837068800:ℤ)
    else
      (668707533619200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (6018367802572800:ℤ)
    else
      (if j.val < 26 then
      (54165310223155200:ℤ)
    else
      (3669177139200:ℤ)))
    else
      (if j.val < 28 then
      (33022594252800:ℤ)
    else
      (if j.val < 29 then
      (-169075682574336000:ℤ)
    else
      (-1521681143169024000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-13695130288521216000:ℤ)
    else
      (if j.val < 32 then
      (-123256172596690944000:ℤ)
    else
      (-1109305553370218496000:ℤ)))
    else
      (if j.val < 34 then
      (-9983749980331966464000:ℤ)
    else
      (if j.val < 35 then
      (-676302730297344000:ℤ)
    else
      (-6086724572676096000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (280476268308914503680000:ℤ)
    else
      (if j.val < 38 then
      (2524286414780230533120000:ℤ)
    else
      (22718577733022074798080000:ℤ)))
    else
      (if j.val < 40 then
      (204467199597198673182720000:ℤ)
    else
      (if j.val < 41 then
      (1840204796374788058644480000:ℤ)
    else
      (1121905073235658014720000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-51697385774699121318297600000:ℤ)
    else
      (if j.val < 44 then
      (-465276471972292091864678400000:ℤ)
    else
      (-4187488247750628826782105600000:ℤ)))
    else
      (if j.val < 46 then
      (-37687394229755659441038950400000:ℤ)
    else
      (if j.val < 47 then
      (-339186548067800934969350553600000:ℤ)
    else
      (-206789543098796485273190400000:ℤ)))))))
def rowRow15 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (12:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 10 then
      (972:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (-1105920:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-9953280:ℤ)
    else
      (if j.val < 20 then
      (-89579520:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (917294284800:ℤ)))
    else
      (if j.val < 28 then
      (8255648563200:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (-84537841287168000:ℤ)
    else
      (-760840571584512000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (70119067077228625920000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (-6462173221837390164787200000:ℤ)))))))
def rowRow16 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (27:ℤ)
    else
      (405:ℤ)))
    else
      (if j.val < 4 then
      (5103:ℤ)
    else
      (if j.val < 5 then
      (59049:ℤ)
    else
      (649539:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (6908733:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (3317760:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59719680:ℤ)
    else
      (if j.val < 14 then
      (806215680:ℤ)
    else
      (9674588160:ℤ)))
    else
      (if j.val < 16 then
      (108839116800:ℤ)
    else
      (if j.val < 17 then
      (1175462461440:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (305764761600:ℤ)))
    else
      (if j.val < 22 then
      (8255648563200:ℤ)
    else
      (if j.val < 23 then
      (123834728448000:ℤ)
    else
      (1560317578444800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (18055103407718400:ℤ)
    else
      (if j.val < 26 then
      (198606137484902400:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (1014454095446016000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (18260173718028288000:ℤ)
    else
      (if j.val < 32 then
      (246512345193381888000:ℤ)
    else
      (2958148142320582656000:ℤ)))
    else
      (if j.val < 34 then
      (33279166601106554880000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (93492089436304834560000:ℤ)
    else
      (if j.val < 38 then
      (2524286414780230533120000:ℤ)
    else
      (37864296221703457996800000:ℤ)))
    else
      (if j.val < 40 then
      (477090132393463570759680000:ℤ)
    else
      (if j.val < 41 then
      (5520614389124364175933440000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (310184314648194727909785600000:ℤ)
    else
      (5583317663667505102376140800000:ℤ)))
    else
      (if j.val < 46 then
      (75374788459511318882077900800000:ℤ)
    else
      (if j.val < 47 then
      (904497461514135826584934809600000:ℤ)
    else
      (0:ℤ)))))))
def rowRow17 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (27:ℤ)
    else
      (405:ℤ)))
    else
      (if j.val < 4 then
      (5103:ℤ)
    else
      (if j.val < 5 then
      (59049:ℤ)
    else
      (649539:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (6908733:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 10 then
      (1620:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (-1658880:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-29859840:ℤ)
    else
      (if j.val < 14 then
      (-403107840:ℤ)
    else
      (-4837294080:ℤ)))
    else
      (if j.val < 16 then
      (-54419558400:ℤ)
    else
      (if j.val < 17 then
      (-587731230720:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-6635520:ℤ)
    else
      (if j.val < 20 then
      (-119439360:ℤ)
    else
      (76441190400:ℤ)))
    else
      (if j.val < 22 then
      (2063912140800:ℤ)
    else
      (if j.val < 23 then
      (30958682112000:ℤ)
    else
      (390079394611200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (4513775851929600:ℤ)
    else
      (if j.val < 26 then
      (49651534371225600:ℤ)
    else
      (305764761600:ℤ)))
    else
      (if j.val < 28 then
      (8255648563200:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (-126806761930752000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-2282521714753536000:ℤ)
    else
      (if j.val < 32 then
      (-30814043149172736000:ℤ)
    else
      (-369768517790072832000:ℤ)))
    else
      (if j.val < 34 then
      (-4159895825138319360000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (-507227047723008000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (5843255589769052160000:ℤ)
    else
      (if j.val < 38 then
      (157767900923764408320000:ℤ)
    else
      (2366518513856466124800000:ℤ)))
    else
      (if j.val < 40 then
      (29818133274591473172480000:ℤ)
    else
      (if j.val < 41 then
      (345038399320272760995840000:ℤ)
    else
      (23373022359076208640000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (-9693259832756085247180800000:ℤ)
    else
      (-174478676989609534449254400000:ℤ)))
    else
      (if j.val < 46 then
      (-2355462139359728715064934400000:ℤ)
    else
      (if j.val < 47 then
      (-28265545672316744580779212800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow18 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (5:ℤ)
    else
      (if j.val < 2 then
      (125:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 4 then
      (78125:ℤ)
    else
      (if j.val < 5 then
      (1953125:ℤ)
    else
      (48828125:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1220703125:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (-1290240:ℤ)
    else
      (-32256000:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-806400000:ℤ)
    else
      (if j.val < 14 then
      (-20160000000:ℤ)
    else
      (-504000000000:ℤ)))
    else
      (if j.val < 16 then
      (-12600000000000:ℤ)
    else
      (if j.val < 17 then
      (-315000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (8323596288000:ℤ)))
    else
      (if j.val < 22 then
      (208089907200000:ℤ)
    else
      (if j.val < 23 then
      (5202247680000000:ℤ)
    else
      (130056192000000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (3251404800000000000:ℤ)
    else
      (if j.val < 26 then
      (81285120000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-2147887374925824000:ℤ)
    else
      (-53697184373145600000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-1342429609328640000000:ℤ)
    else
      (if j.val < 32 then
      (-33560740233216000000000:ℤ)
    else
      (-839018505830400000000000:ℤ)))
    else
      (if j.val < 34 then
      (-20975462645760000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (13856451033121475788800000:ℤ)
    else
      (if j.val < 38 then
      (346411275828036894720000000:ℤ)
    else
      (8660281895700922368000000000:ℤ)))
    else
      (if j.val < 40 then
      (216507047392523059200000000000:ℤ)
    else
      (if j.val < 41 then
      (5412676184813076480000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-3575629476194930584348262400000:ℤ)
    else
      (if j.val < 44 then
      (-89390736904873264608706560000000:ℤ)
    else
      (-2234768422621831615217664000000000:ℤ)))
    else
      (if j.val < 46 then
      (-55869210565545790380441600000000000:ℤ)
    else
      (if j.val < 47 then
      (-1396730264138644759511040000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow19 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (25:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (625:ℤ)
    else
      (if j.val < 14 then
      (15625:ℤ)
    else
      (390625:ℤ)))
    else
      (if j.val < 16 then
      (9765625:ℤ)
    else
      (if j.val < 17 then
      (244140625:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (-12902400:ℤ)))
    else
      (if j.val < 22 then
      (-322560000:ℤ)
    else
      (if j.val < 23 then
      (-8064000000:ℤ)
    else
      (-201600000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-5040000000000:ℤ)
    else
      (if j.val < 26 then
      (-126000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (4994157772800:ℤ)
    else
      (124853944320000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (3121348608000000:ℤ)
    else
      (if j.val < 32 then
      (78033715200000000:ℤ)
    else
      (1950842880000000000:ℤ)))
    else
      (if j.val < 34 then
      (48771072000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-42957747498516480000:ℤ)
    else
      (if j.val < 38 then
      (-1073943687462912000000:ℤ)
    else
      (-26848592186572800000000:ℤ)))
    else
      (if j.val < 40 then
      (-671214804664320000000000:ℤ)
    else
      (if j.val < 41 then
      (-16780370116608000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (13856451033121475788800000:ℤ)
    else
      (if j.val < 44 then
      (346411275828036894720000000:ℤ)
    else
      (8660281895700922368000000000:ℤ)))
    else
      (if j.val < 46 then
      (216507047392523059200000000000:ℤ)
    else
      (if j.val < 47 then
      (5412676184813076480000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow20 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (5:ℤ)
    else
      (if j.val < 2 then
      (125:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 4 then
      (78125:ℤ)
    else
      (if j.val < 5 then
      (1953125:ℤ)
    else
      (48828125:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1220703125:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (-2580480:ℤ)
    else
      (-64512000:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-1612800000:ℤ)
    else
      (if j.val < 14 then
      (-40320000000:ℤ)
    else
      (-1008000000000:ℤ)))
    else
      (if j.val < 16 then
      (-25200000000000:ℤ)
    else
      (if j.val < 17 then
      (-630000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (33294385152000:ℤ)))
    else
      (if j.val < 22 then
      (832359628800000:ℤ)
    else
      (if j.val < 23 then
      (20808990720000000:ℤ)
    else
      (520224768000000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (13005619200000000000:ℤ)
    else
      (if j.val < 26 then
      (325140480000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-17183098999406592000:ℤ)
    else
      (-429577474985164800000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-10739436874629120000000:ℤ)
    else
      (if j.val < 32 then
      (-268485921865728000000000:ℤ)
    else
      (-6712148046643200000000000:ℤ)))
    else
      (if j.val < 34 then
      (-167803701166080000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (221703216529943612620800000:ℤ)
    else
      (if j.val < 38 then
      (5542580413248590315520000000:ℤ)
    else
      (138564510331214757888000000000:ℤ)))
    else
      (if j.val < 40 then
      (3464112758280368947200000000000:ℤ)
    else
      (if j.val < 41 then
      (86602818957009223680000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-114420143238237778699144396800000:ℤ)
    else
      (if j.val < 44 then
      (-2860503580955944467478609920000000:ℤ)
    else
      (-71512589523898611686965248000000000:ℤ)))
    else
      (if j.val < 46 then
      (-1787814738097465292174131200000000000:ℤ)
    else
      (if j.val < 47 then
      (-44695368452436632304353280000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow21 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (5:ℤ)
    else
      (if j.val < 2 then
      (125:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 4 then
      (78125:ℤ)
    else
      (if j.val < 5 then
      (1953125:ℤ)
    else
      (48828125:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1220703125:ℤ)
    else
      (if j.val < 8 then
      (20:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 10 then
      (12500:ℤ)
    else
      (if j.val < 11 then
      (645120:ℤ)
    else
      (16128000:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (403200000:ℤ)
    else
      (if j.val < 14 then
      (10080000000:ℤ)
    else
      (252000000000:ℤ)))
    else
      (if j.val < 16 then
      (6300000000000:ℤ)
    else
      (if j.val < 17 then
      (157500000000000:ℤ)
    else
      (2580480:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (64512000:ℤ)
    else
      (if j.val < 20 then
      (1612800000:ℤ)
    else
      (2080899072000:ℤ)))
    else
      (if j.val < 22 then
      (52022476800000:ℤ)
    else
      (if j.val < 23 then
      (1300561920000000:ℤ)
    else
      (32514048000000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (812851200000000000:ℤ)
    else
      (if j.val < 26 then
      (20321280000000000000:ℤ)
    else
      (8323596288000:ℤ)))
    else
      (if j.val < 28 then
      (208089907200000:ℤ)
    else
      (if j.val < 29 then
      (268485921865728000:ℤ)
    else
      (6712148046643200000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (167803701166080000000:ℤ)
    else
      (if j.val < 32 then
      (4195092529152000000000:ℤ)
    else
      (104877313228800000000000:ℤ)))
    else
      (if j.val < 34 then
      (2621932830720000000000000:ℤ)
    else
      (if j.val < 35 then
      (1073943687462912000:ℤ)
    else
      (26848592186572800000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (866028189570092236800000:ℤ)
    else
      (if j.val < 38 then
      (21650704739252305920000000:ℤ)
    else
      (541267618481307648000000000:ℤ)))
    else
      (if j.val < 40 then
      (13531690462032691200000000000:ℤ)
    else
      (if j.val < 41 then
      (338292261550817280000000000000:ℤ)
    else
      (3464112758280368947200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (111738421131091580760883200000:ℤ)
    else
      (if j.val < 44 then
      (2793460528277289519022080000000:ℤ)
    else
      (69836513206932237975552000000000:ℤ)))
    else
      (if j.val < 46 then
      (1745912830173305949388800000000000:ℤ)
    else
      (if j.val < 47 then
      (43647820754332648734720000000000000:ℤ)
    else
      (446953684524366323043532800000:ℤ)))))))
def rowRow22 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (25:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (625:ℤ)
    else
      (if j.val < 14 then
      (15625:ℤ)
    else
      (390625:ℤ)))
    else
      (if j.val < 16 then
      (9765625:ℤ)
    else
      (if j.val < 17 then
      (244140625:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (100:ℤ)
    else
      (if j.val < 20 then
      (2500:ℤ)
    else
      (6451200:ℤ)))
    else
      (if j.val < 22 then
      (161280000:ℤ)
    else
      (if j.val < 23 then
      (4032000000:ℤ)
    else
      (100800000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (2520000000000:ℤ)
    else
      (if j.val < 26 then
      (63000000000000:ℤ)
    else
      (25804800:ℤ)))
    else
      (if j.val < 28 then
      (645120000:ℤ)
    else
      (if j.val < 29 then
      (1248539443200:ℤ)
    else
      (31213486080000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (780337152000000:ℤ)
    else
      (if j.val < 32 then
      (19508428800000000:ℤ)
    else
      (487710720000000000:ℤ)))
    else
      (if j.val < 34 then
      (12192768000000000000:ℤ)
    else
      (if j.val < 35 then
      (4994157772800:ℤ)
    else
      (124853944320000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (5369718437314560000:ℤ)
    else
      (if j.val < 38 then
      (134242960932864000000:ℤ)
    else
      (3356074023321600000000:ℤ)))
    else
      (if j.val < 40 then
      (83901850583040000000000:ℤ)
    else
      (if j.val < 41 then
      (2097546264576000000000000:ℤ)
    else
      (21478873749258240000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (866028189570092236800000:ℤ)
    else
      (if j.val < 44 then
      (21650704739252305920000000:ℤ)
    else
      (541267618481307648000000000:ℤ)))
    else
      (if j.val < 46 then
      (13531690462032691200000000000:ℤ)
    else
      (if j.val < 47 then
      (338292261550817280000000000000:ℤ)
    else
      (3464112758280368947200000:ℤ)))))))
def rowRow23 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (5:ℤ)
    else
      (if j.val < 2 then
      (125:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 4 then
      (78125:ℤ)
    else
      (if j.val < 5 then
      (1953125:ℤ)
    else
      (48828125:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1220703125:ℤ)
    else
      (if j.val < 8 then
      (20:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 10 then
      (12500:ℤ)
    else
      (if j.val < 11 then
      (1290240:ℤ)
    else
      (32256000:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (806400000:ℤ)
    else
      (if j.val < 14 then
      (20160000000:ℤ)
    else
      (504000000000:ℤ)))
    else
      (if j.val < 16 then
      (12600000000000:ℤ)
    else
      (if j.val < 17 then
      (315000000000000:ℤ)
    else
      (5160960:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (129024000:ℤ)
    else
      (if j.val < 20 then
      (3225600000:ℤ)
    else
      (8323596288000:ℤ)))
    else
      (if j.val < 22 then
      (208089907200000:ℤ)
    else
      (if j.val < 23 then
      (5202247680000000:ℤ)
    else
      (130056192000000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (3251404800000000000:ℤ)
    else
      (if j.val < 26 then
      (81285120000000000000:ℤ)
    else
      (33294385152000:ℤ)))
    else
      (if j.val < 28 then
      (832359628800000:ℤ)
    else
      (if j.val < 29 then
      (2147887374925824000:ℤ)
    else
      (53697184373145600000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (1342429609328640000000:ℤ)
    else
      (if j.val < 32 then
      (33560740233216000000000:ℤ)
    else
      (839018505830400000000000:ℤ)))
    else
      (if j.val < 34 then
      (20975462645760000000000000:ℤ)
    else
      (if j.val < 35 then
      (8591549499703296000:ℤ)
    else
      (214788737492582400000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (13856451033121475788800000:ℤ)
    else
      (if j.val < 38 then
      (346411275828036894720000000:ℤ)
    else
      (8660281895700922368000000000:ℤ)))
    else
      (if j.val < 40 then
      (216507047392523059200000000000:ℤ)
    else
      (if j.val < 41 then
      (5412676184813076480000000000000:ℤ)
    else
      (55425804132485903155200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (3575629476194930584348262400000:ℤ)
    else
      (if j.val < 44 then
      (89390736904873264608706560000000:ℤ)
    else
      (2234768422621831615217664000000000:ℤ)))
    else
      (if j.val < 46 then
      (55869210565545790380441600000000000:ℤ)
    else
      (if j.val < 47 then
      (1396730264138644759511040000000000000:ℤ)
    else
      (14302517904779722337393049600000:ℤ)))))))
def rowRow24 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (20:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 10 then
      (12500:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (2580480:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (64512000:ℤ)
    else
      (if j.val < 20 then
      (1612800000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (8323596288000:ℤ)))
    else
      (if j.val < 28 then
      (208089907200000:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (1073943687462912000:ℤ)
    else
      (26848592186572800000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (3464112758280368947200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (446953684524366323043532800000:ℤ)))))))
def rowRow25 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (75:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 4 then
      (109375:ℤ)
    else
      (if j.val < 5 then
      (3515625:ℤ)
    else
      (107421875:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (3173828125:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (-12902400:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-645120000:ℤ)
    else
      (if j.val < 14 then
      (-24192000000:ℤ)
    else
      (-806400000000:ℤ)))
    else
      (if j.val < 16 then
      (-25200000000000:ℤ)
    else
      (if j.val < 17 then
      (-756000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (1664719257600:ℤ)))
    else
      (if j.val < 22 then
      (124853944320000:ℤ)
    else
      (if j.val < 23 then
      (5202247680000000:ℤ)
    else
      (182078668800000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (5852528640000000000:ℤ)
    else
      (if j.val < 26 then
      (178827264000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (-21478873749258240000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-1073943687462912000000:ℤ)
    else
      (if j.val < 32 then
      (-40272888279859200000000:ℤ)
    else
      (-1342429609328640000000000:ℤ)))
    else
      (if j.val < 34 then
      (-41950925291520000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 38 then
      (207846765496822136832000000:ℤ)
    else
      (8660281895700922368000000000:ℤ)))
    else
      (if j.val < 40 then
      (303109866349532282880000000000:ℤ)
    else
      (if j.val < 41 then
      (9742817132663537664000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (-35756294761949305843482624000000:ℤ)
    else
      (-1787814738097465292174131200000000:ℤ)))
    else
      (if j.val < 46 then
      (-67043052678654948456529920000000000:ℤ)
    else
      (if j.val < 47 then
      (-2234768422621831615217664000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow26 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (75:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 4 then
      (109375:ℤ)
    else
      (if j.val < 5 then
      (3515625:ℤ)
    else
      (107421875:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (3173828125:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (300:ℤ)))
    else
      (if j.val < 10 then
      (12500:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (6451200:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (322560000:ℤ)
    else
      (if j.val < 14 then
      (12096000000:ℤ)
    else
      (403200000000:ℤ)))
    else
      (if j.val < 16 then
      (12600000000000:ℤ)
    else
      (if j.val < 17 then
      (378000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (25804800:ℤ)
    else
      (if j.val < 20 then
      (1290240000:ℤ)
    else
      (416179814400:ℤ)))
    else
      (if j.val < 22 then
      (31213486080000:ℤ)
    else
      (if j.val < 23 then
      (1300561920000000:ℤ)
    else
      (45519667200000000:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1463132160000000000:ℤ)
    else
      (if j.val < 26 then
      (44706816000000000000:ℤ)
    else
      (1664719257600:ℤ)))
    else
      (if j.val < 28 then
      (124853944320000:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (2684859218657280000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (134242960932864000000:ℤ)
    else
      (if j.val < 32 then
      (5034111034982400000000:ℤ)
    else
      (167803701166080000000000:ℤ)))
    else
      (if j.val < 34 then
      (5243865661440000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (10739436874629120000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 38 then
      (12990422843551383552000000:ℤ)
    else
      (541267618481307648000000000:ℤ)))
    else
      (if j.val < 40 then
      (18944366646845767680000000000:ℤ)
    else
      (if j.val < 41 then
      (608926070791471104000000000000:ℤ)
    else
      (692822551656073789440000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (1117384211310915807608832000000:ℤ)
    else
      (55869210565545790380441600000000:ℤ)))
    else
      (if j.val < 46 then
      (2095095396207967139266560000000000:ℤ)
    else
      (if j.val < 47 then
      (69836513206932237975552000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow27 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (7:ℤ)
    else
      (if j.val < 2 then
      (343:ℤ)
    else
      (16807:ℤ)))
    else
      (if j.val < 4 then
      (823543:ℤ)
    else
      (if j.val < 5 then
      (40353607:ℤ)
    else
      (1977326743:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (96889010407:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (5160960:ℤ)
    else
      (252887040:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (12391464960:ℤ)
    else
      (if j.val < 14 then
      (607181783040:ℤ)
    else
      (29751907368960:ℤ)))
    else
      (if j.val < 16 then
      (1457843461079040:ℤ)
    else
      (if j.val < 17 then
      (71434329592872960:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (186448556851200:ℤ)))
    else
      (if j.val < 22 then
      (9135979285708800:ℤ)
    else
      (if j.val < 23 then
      (447662984999731200:ℤ)
    else
      (21935486264986828800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1074838826984354611200:ℤ)
    else
      (if j.val < 26 then
      (52667102522233375948800:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (137464791995252736000:ℤ)
    else
      (6735774807767384064000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (330052965580601819136000:ℤ)
    else
      (if j.val < 32 then
      (16172595313449489137664000:ℤ)
    else
      (792457170359024967745536000:ℤ)))
    else
      (if j.val < 34 then
      (38830401347592223419531264000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4966152050270736922705920000:ℤ)
    else
      (if j.val < 38 then
      (243341450463266109212590080000:ℤ)
    else
      (11923731072700039351416913920000:ℤ)))
    else
      (if j.val < 40 then
      (584262822562301928219428782080000:ℤ)
    else
      (if j.val < 41 then
      (28628878305552794482752010321920000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (3661444583623608918372620697600000:ℤ)
    else
      (if j.val < 44 then
      (179410784597556837000258414182400000:ℤ)
    else
      (8791128445280285013012662294937600000:ℤ)))
    else
      (if j.val < 46 then
      (430765293818733965637620452451942400000:ℤ)
    else
      (if j.val < 47 then
      (21107499397117964316243402170145177600000:ℤ)
    else
      (0:ℤ)))))))
def rowRow28 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (49:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (2401:ℤ)
    else
      (if j.val < 14 then
      (117649:ℤ)
    else
      (5764801:ℤ)))
    else
      (if j.val < 16 then
      (282475249:ℤ)
    else
      (if j.val < 17 then
      (13841287201:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (72253440:ℤ)))
    else
      (if j.val < 22 then
      (3540418560:ℤ)
    else
      (if j.val < 23 then
      (173480509440:ℤ)
    else
      (8500544962560:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (416526703165440:ℤ)
    else
      (if j.val < 26 then
      (20409808455106560:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (79906524364800:ℤ)
    else
      (3915419693875200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (191855564999884800:ℤ)
    else
      (if j.val < 32 then
      (9400922684994355200:ℤ)
    else
      (460645211564723404800:ℤ)))
    else
      (if j.val < 34 then
      (22571615366671446835200:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (3849014175867076608000:ℤ)
    else
      (if j.val < 38 then
      (188601694617486753792000:ℤ)
    else
      (9241483036256850935808000:ℤ)))
    else
      (if j.val < 40 then
      (452832668776585695854592000:ℤ)
    else
      (if j.val < 41 then
      (22188800770052699096875008000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (3547251464479097801932800000:ℤ)
    else
      (if j.val < 44 then
      (173815321759475792294707200000:ℤ)
    else
      (8516950766214313822440652800000:ℤ)))
    else
      (if j.val < 46 then
      (417330587544501377299591987200000:ℤ)
    else
      (if j.val < 47 then
      (20449198789680567487680007372800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow29 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (7:ℤ)
    else
      (if j.val < 2 then
      (343:ℤ)
    else
      (16807:ℤ)))
    else
      (if j.val < 4 then
      (823543:ℤ)
    else
      (if j.val < 5 then
      (40353607:ℤ)
    else
      (1977326743:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (96889010407:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (10321920:ℤ)
    else
      (505774080:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (24782929920:ℤ)
    else
      (if j.val < 14 then
      (1214363566080:ℤ)
    else
      (59503814737920:ℤ)))
    else
      (if j.val < 16 then
      (2915686922158080:ℤ)
    else
      (if j.val < 17 then
      (142868659185745920:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (745794227404800:ℤ)))
    else
      (if j.val < 22 then
      (36543917142835200:ℤ)
    else
      (if j.val < 23 then
      (1790651939998924800:ℤ)
    else
      (87741945059947315200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (4299355307937418444800:ℤ)
    else
      (if j.val < 26 then
      (210668410088933503795200:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (1099718335962021888000:ℤ)
    else
      (53886198462139072512000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (2640423724644814553088000:ℤ)
    else
      (if j.val < 32 then
      (129380762507595913101312000:ℤ)
    else
      (6339657362872199741964288000:ℤ)))
    else
      (if j.val < 34 then
      (310643210780737787356250112000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (79458432804331790763294720000:ℤ)
    else
      (if j.val < 38 then
      (3893463207412257747401441280000:ℤ)
    else
      (190779697163200629622670622720000:ℤ)))
    else
      (if j.val < 40 then
      (9348205160996830851510860513280000:ℤ)
    else
      (if j.val < 41 then
      (458062052888844711724032165150720000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (117166226675955485387923862323200000:ℤ)
    else
      (if j.val < 44 then
      (5741145107121818784008269253836800000:ℤ)
    else
      (281316110248969120416405193438003200000:ℤ)))
    else
      (if j.val < 46 then
      (13784489402199486900403854478462156800000:ℤ)
    else
      (if j.val < 47 then
      (675439980707774858119788869444645683200000:ℤ)
    else
      (0:ℤ)))))))
def rowRow30 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (7:ℤ)
    else
      (if j.val < 2 then
      (343:ℤ)
    else
      (16807:ℤ)))
    else
      (if j.val < 4 then
      (823543:ℤ)
    else
      (if j.val < 5 then
      (40353607:ℤ)
    else
      (1977326743:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (96889010407:ℤ)
    else
      (if j.val < 8 then
      (28:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 10 then
      (67228:ℤ)
    else
      (if j.val < 11 then
      (-2580480:ℤ)
    else
      (-126443520:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-6195732480:ℤ)
    else
      (if j.val < 14 then
      (-303590891520:ℤ)
    else
      (-14875953684480:ℤ)))
    else
      (if j.val < 16 then
      (-728921730539520:ℤ)
    else
      (if j.val < 17 then
      (-35717164796436480:ℤ)
    else
      (-10321920:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-505774080:ℤ)
    else
      (if j.val < 20 then
      (-24782929920:ℤ)
    else
      (46612139212800:ℤ)))
    else
      (if j.val < 22 then
      (2283994821427200:ℤ)
    else
      (if j.val < 23 then
      (111915746249932800:ℤ)
    else
      (5483871566246707200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (268709706746088652800:ℤ)
    else
      (if j.val < 26 then
      (13166775630558343987200:ℤ)
    else
      (186448556851200:ℤ)))
    else
      (if j.val < 28 then
      (9135979285708800:ℤ)
    else
      (if j.val < 29 then
      (-17183098999406592000:ℤ)
    else
      (-841971850970923008000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-41256620697575227392000:ℤ)
    else
      (if j.val < 32 then
      (-2021574414181186142208000:ℤ)
    else
      (-99057146294878120968192000:ℤ)))
    else
      (if j.val < 34 then
      (-4853800168449027927441408000:ℤ)
    else
      (if j.val < 35 then
      (-68732395997626368000:ℤ)
    else
      (-3367887403883692032000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (310384503141921057669120000:ℤ)
    else
      (if j.val < 38 then
      (15208840653954131825786880000:ℤ)
    else
      (745233192043752459463557120000:ℤ)))
    else
      (if j.val < 40 then
      (36516426410143870513714298880000:ℤ)
    else
      (if j.val < 41 then
      (1789304894097049655172000645120000:ℤ)
    else
      (1241538012567684230676480000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-114420143238237778699144396800000:ℤ)
    else
      (if j.val < 44 then
      (-5606587018673651156258075443200000:ℤ)
    else
      (-274722763915008906656645696716800000:ℤ)))
    else
      (if j.val < 46 then
      (-13461415431835436426175639139123200000:ℤ)
    else
      (if j.val < 47 then
      (-659609356159936384882606317817036800000:ℤ)
    else
      (-457680572952951114796577587200000:ℤ)))))))
def rowRow31 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (49:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (2401:ℤ)
    else
      (if j.val < 14 then
      (117649:ℤ)
    else
      (5764801:ℤ)))
    else
      (if j.val < 16 then
      (282475249:ℤ)
    else
      (if j.val < 17 then
      (13841287201:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (196:ℤ)
    else
      (if j.val < 20 then
      (9604:ℤ)
    else
      (-36126720:ℤ)))
    else
      (if j.val < 22 then
      (-1770209280:ℤ)
    else
      (if j.val < 23 then
      (-86740254720:ℤ)
    else
      (-4250272481280:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-208263351582720:ℤ)
    else
      (if j.val < 26 then
      (-10204904227553280:ℤ)
    else
      (-144506880:ℤ)))
    else
      (if j.val < 28 then
      (-7080837120:ℤ)
    else
      (if j.val < 29 then
      (19976631091200:ℤ)
    else
      (978854923468800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (47963891249971200:ℤ)
    else
      (if j.val < 32 then
      (2350230671248588800:ℤ)
    else
      (115161302891180851200:ℤ)))
    else
      (if j.val < 34 then
      (5642903841667861708800:ℤ)
    else
      (if j.val < 35 then
      (79906524364800:ℤ)
    else
      (3915419693875200:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-481126771983384576000:ℤ)
    else
      (if j.val < 38 then
      (-23575211827185844224000:ℤ)
    else
      (-1155185379532106366976000:ℤ)))
    else
      (if j.val < 40 then
      (-56604083597073211981824000:ℤ)
    else
      (if j.val < 41 then
      (-2773600096256587387109376000:ℤ)
    else
      (-1924507087933538304000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (221703216529943612620800000:ℤ)
    else
      (if j.val < 44 then
      (10863457609967237018419200000:ℤ)
    else
      (532309422888394613902540800000:ℤ)))
    else
      (if j.val < 46 then
      (26083161721531336081224499200000:ℤ)
    else
      (if j.val < 47 then
      (1278074924355035467980000460800000:ℤ)
    else
      (886812866119774450483200000:ℤ)))))))
def rowRow32 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (7:ℤ)
    else
      (if j.val < 2 then
      (343:ℤ)
    else
      (16807:ℤ)))
    else
      (if j.val < 4 then
      (823543:ℤ)
    else
      (if j.val < 5 then
      (40353607:ℤ)
    else
      (1977326743:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (96889010407:ℤ)
    else
      (if j.val < 8 then
      (28:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 10 then
      (67228:ℤ)
    else
      (if j.val < 11 then
      (-5160960:ℤ)
    else
      (-252887040:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-12391464960:ℤ)
    else
      (if j.val < 14 then
      (-607181783040:ℤ)
    else
      (-29751907368960:ℤ)))
    else
      (if j.val < 16 then
      (-1457843461079040:ℤ)
    else
      (if j.val < 17 then
      (-71434329592872960:ℤ)
    else
      (-20643840:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-1011548160:ℤ)
    else
      (if j.val < 20 then
      (-49565859840:ℤ)
    else
      (186448556851200:ℤ)))
    else
      (if j.val < 22 then
      (9135979285708800:ℤ)
    else
      (if j.val < 23 then
      (447662984999731200:ℤ)
    else
      (21935486264986828800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1074838826984354611200:ℤ)
    else
      (if j.val < 26 then
      (52667102522233375948800:ℤ)
    else
      (745794227404800:ℤ)))
    else
      (if j.val < 28 then
      (36543917142835200:ℤ)
    else
      (if j.val < 29 then
      (-137464791995252736000:ℤ)
    else
      (-6735774807767384064000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-330052965580601819136000:ℤ)
    else
      (if j.val < 32 then
      (-16172595313449489137664000:ℤ)
    else
      (-792457170359024967745536000:ℤ)))
    else
      (if j.val < 34 then
      (-38830401347592223419531264000:ℤ)
    else
      (if j.val < 35 then
      (-549859167981010944000:ℤ)
    else
      (-26943099231069536256000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4966152050270736922705920000:ℤ)
    else
      (if j.val < 38 then
      (243341450463266109212590080000:ℤ)
    else
      (11923731072700039351416913920000:ℤ)))
    else
      (if j.val < 40 then
      (584262822562301928219428782080000:ℤ)
    else
      (if j.val < 41 then
      (28628878305552794482752010321920000:ℤ)
    else
      (19864608201082947690823680000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-3661444583623608918372620697600000:ℤ)
    else
      (if j.val < 44 then
      (-179410784597556837000258414182400000:ℤ)
    else
      (-8791128445280285013012662294937600000:ℤ)))
    else
      (if j.val < 46 then
      (-430765293818733965637620452451942400000:ℤ)
    else
      (if j.val < 47 then
      (-21107499397117964316243402170145177600000:ℤ)
    else
      (-14645778334494435673490482790400000:ℤ)))))))
def rowRow33 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (28:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 10 then
      (67228:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (-10321920:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-505774080:ℤ)
    else
      (if j.val < 20 then
      (-24782929920:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (186448556851200:ℤ)))
    else
      (if j.val < 28 then
      (9135979285708800:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (-68732395997626368000:ℤ)
    else
      (-3367887403883692032000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (1241538012567684230676480000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (-457680572952951114796577587200000:ℤ)))))))
def rowRow34 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (147:ℤ)
    else
      (12005:ℤ)))
    else
      (if j.val < 4 then
      (823543:ℤ)
    else
      (if j.val < 5 then
      (51883209:ℤ)
    else
      (3107227739:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (179936733613:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (72253440:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (7080837120:ℤ)
    else
      (if j.val < 14 then
      (520441528320:ℤ)
    else
      (34002179850240:ℤ)))
    else
      (if j.val < 16 then
      (2082633515827200:ℤ)
    else
      (if j.val < 17 then
      (122458850730639360:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (26635508121600:ℤ)))
    else
      (if j.val < 22 then
      (3915419693875200:ℤ)
    else
      (if j.val < 23 then
      (319759274999808000:ℤ)
    else
      (21935486264986828800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1381935634694170214400:ℤ)
    else
      (if j.val < 26 then
      (82762589677795305062400:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (1924507087933538304000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (188601694617486753792000:ℤ)
    else
      (if j.val < 32 then
      (13862224554385276403712000:ℤ)
    else
      (905665337553171391709184000:ℤ)))
    else
      (if j.val < 34 then
      (55472001925131747742187520000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (709450292895819560386560000:ℤ)
    else
      (if j.val < 38 then
      (104289193055685475376824320000:ℤ)
    else
      (8516950766214313822440652800000:ℤ)))
    else
      (if j.val < 40 then
      (584262822562301928219428782080000:ℤ)
    else
      (if j.val < 41 then
      (36808557821425021477824013271040000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (51260224170730524857216689766400000:ℤ)
    else
      (5023501968731591436007235597107200000:ℤ)))
    else
      (if j.val < 46 then
      (369227394701771970546531816387379200000:ℤ)
    else
      (if j.val < 47 then
      (24122856453849102075706745337308774400000:ℤ)
    else
      (0:ℤ)))))))
def rowRow35 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (147:ℤ)
    else
      (12005:ℤ)))
    else
      (if j.val < 4 then
      (823543:ℤ)
    else
      (if j.val < 5 then
      (51883209:ℤ)
    else
      (3107227739:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (179936733613:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (588:ℤ)))
    else
      (if j.val < 10 then
      (48020:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (-36126720:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-3540418560:ℤ)
    else
      (if j.val < 14 then
      (-260220764160:ℤ)
    else
      (-17001089925120:ℤ)))
    else
      (if j.val < 16 then
      (-1041316757913600:ℤ)
    else
      (if j.val < 17 then
      (-61229425365319680:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-144506880:ℤ)
    else
      (if j.val < 20 then
      (-14161674240:ℤ)
    else
      (6658877030400:ℤ)))
    else
      (if j.val < 22 then
      (978854923468800:ℤ)
    else
      (if j.val < 23 then
      (79939818749952000:ℤ)
    else
      (5483871566246707200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (345483908673542553600:ℤ)
    else
      (if j.val < 26 then
      (20690647419448826265600:ℤ)
    else
      (26635508121600:ℤ)))
    else
      (if j.val < 28 then
      (3915419693875200:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (-240563385991692288000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-23575211827185844224000:ℤ)
    else
      (if j.val < 32 then
      (-1732778069298159550464000:ℤ)
    else
      (-113208167194146423963648000:ℤ)))
    else
      (if j.val < 34 then
      (-6934000240641468467773440000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (-962253543966769152000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (44340643305988722524160000:ℤ)
    else
      (if j.val < 38 then
      (6518074565980342211051520000:ℤ)
    else
      (532309422888394613902540800000:ℤ)))
    else
      (if j.val < 40 then
      (36516426410143870513714298880000:ℤ)
    else
      (if j.val < 41 then
      (2300534863839063842364000829440000:ℤ)
    else
      (177362573223954890096640000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (-1601882005335328901788021555200000:ℤ)
    else
      (-156984436522862232375226112409600000:ℤ)))
    else
      (if j.val < 46 then
      (-11538356084430374079579119262105600000:ℤ)
    else
      (if j.val < 47 then
      (-753839264182784439865835791790899200000:ℤ)
    else
      (0:ℤ)))))))
def rowRow36 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (9:ℤ)
    else
      (if j.val < 2 then
      (729:ℤ)
    else
      (59049:ℤ)))
    else
      (if j.val < 4 then
      (4782969:ℤ)
    else
      (if j.val < 5 then
      (387420489:ℤ)
    else
      (31381059609:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2541865828329:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (-46448640:ℤ)
    else
      (-3762339840:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-304749527040:ℤ)
    else
      (if j.val < 14 then
      (-24684711690240:ℤ)
    else
      (-1999461646909440:ℤ)))
    else
      (if j.val < 16 then
      (-161956393399664640:ℤ)
    else
      (if j.val < 17 then
      (-13118467865372835840:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (19417285420646400:ℤ)))
    else
      (if j.val < 22 then
      (1572800119072358400:ℤ)
    else
      (if j.val < 23 then
      (127396809644861030400:ℤ)
    else
      (10319141581233743462400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (835850468079933220454400:ℤ)
    else
      (if j.val < 26 then
      (67703887914474590856806400:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-100211833364539244544000:ℤ)
    else
      (-8117158502527678808064000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-657489838704741983453184000:ℤ)
    else
      (if j.val < 32 then
      (-53256676935084100659707904000:ℤ)
    else
      (-4313790831741812153436340224000:ℤ)))
    else
      (if j.val < 34 then
      (-349417057371086784428343558144000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (41892330345205249221265981440000:ℤ)
    else
      (if j.val < 38 then
      (3393278757961625186922544496640000:ℤ)
    else
      (274855579394891640140726104227840000:ℤ)))
    else
      (if j.val < 40 then
      (22263301930986222851398814442455040000:ℤ)
    else
      (if j.val < 41 then
      (1803327456409884050963303969838858240000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-216204641218390483020984879572582400000:ℤ)
    else
      (if j.val < 44 then
      (-17512575938689629124699775245379174400000:ℤ)
    else
      (-1418518651033859959100681794875713126400000:ℤ)))
    else
      (if j.val < 46 then
      (-114900010733742656687155225384932763238400000:ℤ)
    else
      (if j.val < 47 then
      (-9306900869433155191659573256179553822310400000:ℤ)
    else
      (0:ℤ)))))))
def rowRow37 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (81:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (6561:ℤ)
    else
      (if j.val < 14 then
      (531441:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 16 then
      (3486784401:ℤ)
    else
      (if j.val < 17 then
      (282429536481:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (-836075520:ℤ)))
    else
      (if j.val < 22 then
      (-67722117120:ℤ)
    else
      (if j.val < 23 then
      (-5485491486720:ℤ)
    else
      (-444324810424320:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-35990309644369920:ℤ)
    else
      (if j.val < 26 then
      (-2915215081193963520:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (6472428473548800:ℤ)
    else
      (524266706357452800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (42465603214953676800:ℤ)
    else
      (if j.val < 32 then
      (3439713860411247820800:ℤ)
    else
      (278616822693311073484800:ℤ)))
    else
      (if j.val < 34 then
      (22567962638158196952268800:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-3607626001123412803584000:ℤ)
    else
      (if j.val < 38 then
      (-292217706090996437090304000:ℤ)
    else
      (-23669634193370711404314624000:ℤ)))
    else
      (if j.val < 40 then
      (-1917240369663027623749484544000:ℤ)
    else
      (if j.val < 41 then
      (-155296469942705237523708248064000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (23273516858447360678481100800000:ℤ)
    else
      (if j.val < 44 then
      (1885154865534236214956969164800000:ℤ)
    else
      (152697544108273133411514502348800000:ℤ)))
    else
      (if j.val < 46 then
      (12368501072770123806332674690252800000:ℤ)
    else
      (if j.val < 47 then
      (1001848586894380028312946649910476800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow38 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (9:ℤ)
    else
      (if j.val < 2 then
      (729:ℤ)
    else
      (59049:ℤ)))
    else
      (if j.val < 4 then
      (4782969:ℤ)
    else
      (if j.val < 5 then
      (387420489:ℤ)
    else
      (31381059609:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2541865828329:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (-92897280:ℤ)
    else
      (-7524679680:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-609499054080:ℤ)
    else
      (if j.val < 14 then
      (-49369423380480:ℤ)
    else
      (-3998923293818880:ℤ)))
    else
      (if j.val < 16 then
      (-323912786799329280:ℤ)
    else
      (if j.val < 17 then
      (-26236935730745671680:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (77669141682585600:ℤ)))
    else
      (if j.val < 22 then
      (6291200476289433600:ℤ)
    else
      (if j.val < 23 then
      (509587238579444121600:ℤ)
    else
      (41276566324934973849600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (3343401872319732881817600:ℤ)
    else
      (if j.val < 26 then
      (270815551657898363427225600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-801694666916313956352000:ℤ)
    else
      (-64937268020221430464512000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-5259918709637935867625472000:ℤ)
    else
      (if j.val < 32 then
      (-426053415480672805277663232000:ℤ)
    else
      (-34510326653934497227490721792000:ℤ)))
    else
      (if j.val < 34 then
      (-2795336458968694275426748465152000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (670277285523283987540255703040000:ℤ)
    else
      (if j.val < 38 then
      (54292460127386002990760711946240000:ℤ)
    else
      (4397689270318266242251617667645440000:ℤ)))
    else
      (if j.val < 40 then
      (356212830895779565622381031079280640000:ℤ)
    else
      (if j.val < 41 then
      (28853239302558144815412863517421731840000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-6918548518988495456671516146322636800000:ℤ)
    else
      (if j.val < 44 then
      (-560402430038068131990392807852133580800000:ℤ)
    else
      (-45392596833083518691221817436022820044800000:ℤ)))
    else
      (if j.val < 46 then
      (-3676800343479765013988967212317848423628800000:ℤ)
    else
      (if j.val < 47 then
      (-297820827821860966133106344197745722313932800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow39 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (9:ℤ)
    else
      (if j.val < 2 then
      (729:ℤ)
    else
      (59049:ℤ)))
    else
      (if j.val < 4 then
      (4782969:ℤ)
    else
      (if j.val < 5 then
      (387420489:ℤ)
    else
      (31381059609:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2541865828329:ℤ)
    else
      (if j.val < 8 then
      (36:ℤ)
    else
      (2916:ℤ)))
    else
      (if j.val < 10 then
      (236196:ℤ)
    else
      (if j.val < 11 then
      (23224320:ℤ)
    else
      (1881169920:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (152374763520:ℤ)
    else
      (if j.val < 14 then
      (12342355845120:ℤ)
    else
      (999730823454720:ℤ)))
    else
      (if j.val < 16 then
      (80978196699832320:ℤ)
    else
      (if j.val < 17 then
      (6559233932686417920:ℤ)
    else
      (92897280:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (7524679680:ℤ)
    else
      (if j.val < 20 then
      (609499054080:ℤ)
    else
      (4854321355161600:ℤ)))
    else
      (if j.val < 22 then
      (393200029768089600:ℤ)
    else
      (if j.val < 23 then
      (31849202411215257600:ℤ)
    else
      (2579785395308435865600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (208962617019983305113600:ℤ)
    else
      (if j.val < 26 then
      (16925971978618647714201600:ℤ)
    else
      (19417285420646400:ℤ)))
    else
      (if j.val < 28 then
      (1572800119072358400:ℤ)
    else
      (if j.val < 29 then
      (12526479170567405568000:ℤ)
    else
      (1014644812815959851008000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (82186229838092747931648000:ℤ)
    else
      (if j.val < 32 then
      (6657084616885512582463488000:ℤ)
    else
      (539223853967726519179542528000:ℤ)))
    else
      (if j.val < 34 then
      (43677132171385848053542944768000:ℤ)
    else
      (if j.val < 35 then
      (50105916682269622272000:ℤ)
    else
      (4058579251263839404032000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (2618270646575328076329123840000:ℤ)
    else
      (if j.val < 38 then
      (212079922372601574182659031040000:ℤ)
    else
      (17178473712180727508795381514240000:ℤ)))
    else
      (if j.val < 40 then
      (1391456370686638928212425902653440000:ℤ)
    else
      (if j.val < 41 then
      (112707966025617753185206498114928640000:ℤ)
    else
      (10473082586301312305316495360000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (6756395038074702594405777486643200000:ℤ)
    else
      (if j.val < 44 then
      (547267998084050910146867976418099200000:ℤ)
    else
      (44328707844808123721896306089866035200000:ℤ)))
    else
      (if j.val < 46 then
      (3590625335429458021473600793279148851200000:ℤ)
    else
      (if j.val < 47 then
      (290840652169786099739361664255611056947200000:ℤ)
    else
      (27025580152298810377623109946572800000:ℤ)))))))
def rowRow40 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (1:ℤ)
    else
      (81:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (6561:ℤ)
    else
      (if j.val < 14 then
      (531441:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 16 then
      (3486784401:ℤ)
    else
      (if j.val < 17 then
      (282429536481:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (324:ℤ)
    else
      (if j.val < 20 then
      (26244:ℤ)
    else
      (418037760:ℤ)))
    else
      (if j.val < 22 then
      (33861058560:ℤ)
    else
      (if j.val < 23 then
      (2742745743360:ℤ)
    else
      (222162405212160:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (17995154822184960:ℤ)
    else
      (if j.val < 26 then
      (1457607540596981760:ℤ)
    else
      (1672151040:ℤ)))
    else
      (if j.val < 28 then
      (135444234240:ℤ)
    else
      (if j.val < 29 then
      (1618107118387200:ℤ)
    else
      (131066676589363200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (10616400803738419200:ℤ)
    else
      (if j.val < 32 then
      (859928465102811955200:ℤ)
    else
      (69654205673327768371200:ℤ)))
    else
      (if j.val < 34 then
      (5641990659539549238067200:ℤ)
    else
      (if j.val < 35 then
      (6472428473548800:ℤ)
    else
      (524266706357452800:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (450953250140426600448000:ℤ)
    else
      (if j.val < 38 then
      (36527213261374554636288000:ℤ)
    else
      (2958704274171338925539328000:ℤ)))
    else
      (if j.val < 40 then
      (239655046207878452968685568000:ℤ)
    else
      (if j.val < 41 then
      (19412058742838154690463531008000:ℤ)
    else
      (1803813000561706401792000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (1454594803652960042405068800000:ℤ)
    else
      (if j.val < 44 then
      (117822179095889763434810572800000:ℤ)
    else
      (9543596506767070838219656396800000:ℤ)))
    else
      (if j.val < 46 then
      (773031317048132737895792168140800000:ℤ)
    else
      (if j.val < 47 then
      (62615536680898751769559165619404800000:ℤ)
    else
      (5818379214611840169620275200000:ℤ)))))))
def rowRow41 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (9:ℤ)
    else
      (if j.val < 2 then
      (729:ℤ)
    else
      (59049:ℤ)))
    else
      (if j.val < 4 then
      (4782969:ℤ)
    else
      (if j.val < 5 then
      (387420489:ℤ)
    else
      (31381059609:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2541865828329:ℤ)
    else
      (if j.val < 8 then
      (36:ℤ)
    else
      (2916:ℤ)))
    else
      (if j.val < 10 then
      (236196:ℤ)
    else
      (if j.val < 11 then
      (46448640:ℤ)
    else
      (3762339840:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (304749527040:ℤ)
    else
      (if j.val < 14 then
      (24684711690240:ℤ)
    else
      (1999461646909440:ℤ)))
    else
      (if j.val < 16 then
      (161956393399664640:ℤ)
    else
      (if j.val < 17 then
      (13118467865372835840:ℤ)
    else
      (185794560:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (15049359360:ℤ)
    else
      (if j.val < 20 then
      (1218998108160:ℤ)
    else
      (19417285420646400:ℤ)))
    else
      (if j.val < 22 then
      (1572800119072358400:ℤ)
    else
      (if j.val < 23 then
      (127396809644861030400:ℤ)
    else
      (10319141581233743462400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (835850468079933220454400:ℤ)
    else
      (if j.val < 26 then
      (67703887914474590856806400:ℤ)
    else
      (77669141682585600:ℤ)))
    else
      (if j.val < 28 then
      (6291200476289433600:ℤ)
    else
      (if j.val < 29 then
      (100211833364539244544000:ℤ)
    else
      (8117158502527678808064000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (657489838704741983453184000:ℤ)
    else
      (if j.val < 32 then
      (53256676935084100659707904000:ℤ)
    else
      (4313790831741812153436340224000:ℤ)))
    else
      (if j.val < 34 then
      (349417057371086784428343558144000:ℤ)
    else
      (if j.val < 35 then
      (400847333458156978176000:ℤ)
    else
      (32468634010110715232256000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (41892330345205249221265981440000:ℤ)
    else
      (if j.val < 38 then
      (3393278757961625186922544496640000:ℤ)
    else
      (274855579394891640140726104227840000:ℤ)))
    else
      (if j.val < 40 then
      (22263301930986222851398814442455040000:ℤ)
    else
      (if j.val < 41 then
      (1803327456409884050963303969838858240000:ℤ)
    else
      (167569321380820996885063925760000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (216204641218390483020984879572582400000:ℤ)
    else
      (if j.val < 44 then
      (17512575938689629124699775245379174400000:ℤ)
    else
      (1418518651033859959100681794875713126400000:ℤ)))
    else
      (if j.val < 46 then
      (114900010733742656687155225384932763238400000:ℤ)
    else
      (if j.val < 47 then
      (9306900869433155191659573256179553822310400000:ℤ)
    else
      (864818564873561932083939518290329600000:ℤ)))))))
def rowRow42 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (36:ℤ)
    else
      (2916:ℤ)))
    else
      (if j.val < 10 then
      (236196:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (92897280:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (7524679680:ℤ)
    else
      (if j.val < 20 then
      (609499054080:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (19417285420646400:ℤ)))
    else
      (if j.val < 28 then
      (1572800119072358400:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (50105916682269622272000:ℤ)
    else
      (4058579251263839404032000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (10473082586301312305316495360000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (27025580152298810377623109946572800000:ℤ)))))))
def rowRow43 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (243:ℤ)
    else
      (32805:ℤ)))
    else
      (if j.val < 4 then
      (3720087:ℤ)
    else
      (if j.val < 5 then
      (387420489:ℤ)
    else
      (38354628411:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (3671583974253:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (-836075520:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-135444234240:ℤ)
    else
      (if j.val < 14 then
      (-16456474460160:ℤ)
    else
      (-1777299241697280:ℤ)))
    else
      (if j.val < 16 then
      (-179951548221849600:ℤ)
    else
      (if j.val < 17 then
      (-17491290487163781120:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (2157476157849600:ℤ)))
    else
      (if j.val < 22 then
      (524266706357452800:ℤ)
    else
      (if j.val < 23 then
      (70776005358256128000:ℤ)
    else
      (8025999007626244915200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (835850468079933220454400:ℤ)
    else
      (if j.val < 26 then
      (82749196339913388824985600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (-1803813000561706401792000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-292217706090996437090304000:ℤ)
    else
      (if j.val < 32 then
      (-35504451290056067106471936000:ℤ)
    else
      (-3834480739326055247498969088000:ℤ)))
    else
      (if j.val < 34 then
      (-388241174856763093809270620160000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4654703371689472135696220160000:ℤ)
    else
      (if j.val < 38 then
      (1131092919320541728974181498880000:ℤ)
    else
      (152697544108273133411514502348800000:ℤ)))
    else
      (if j.val < 40 then
      (17315901501878173328865744566353920000:ℤ)
    else
      (if j.val < 41 then
      (1803327456409884050963303969838858240000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (-3891683541931028694377727832306483200000:ℤ)
    else
      (-630452733792826648489191908833650278400000:ℤ)))
    else
      (if j.val < 46 then
      (-76600007155828437791436816923288508825600000:ℤ)
    else
      (if j.val < 47 then
      (-8272800772829471281475176227715158953164800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow44 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (243:ℤ)
    else
      (32805:ℤ)))
    else
      (if j.val < 4 then
      (3720087:ℤ)
    else
      (if j.val < 5 then
      (387420489:ℤ)
    else
      (38354628411:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (3671583974253:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (972:ℤ)))
    else
      (if j.val < 10 then
      (131220:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (418037760:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (67722117120:ℤ)
    else
      (if j.val < 14 then
      (8228237230080:ℤ)
    else
      (888649620848640:ℤ)))
    else
      (if j.val < 16 then
      (89975774110924800:ℤ)
    else
      (if j.val < 17 then
      (8745645243581890560:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1672151040:ℤ)
    else
      (if j.val < 20 then
      (270888468480:ℤ)
    else
      (539369039462400:ℤ)))
    else
      (if j.val < 22 then
      (131066676589363200:ℤ)
    else
      (if j.val < 23 then
      (17694001339564032000:ℤ)
    else
      (2006499751906561228800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (208962617019983305113600:ℤ)
    else
      (if j.val < 26 then
      (20687299084978347206246400:ℤ)
    else
      (2157476157849600:ℤ)))
    else
      (if j.val < 28 then
      (524266706357452800:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (225476625070213300224000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (36527213261374554636288000:ℤ)
    else
      (if j.val < 32 then
      (4438056411257008388308992000:ℤ)
    else
      (479310092415756905937371136000:ℤ)))
    else
      (if j.val < 34 then
      (48530146857095386726158827520000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (901906500280853200896000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (290918960730592008481013760000:ℤ)
    else
      (if j.val < 38 then
      (70693307457533858060886343680000:ℤ)
    else
      (9543596506767070838219656396800000:ℤ)))
    else
      (if j.val < 40 then
      (1082243843867385833054109035397120000:ℤ)
    else
      (if j.val < 41 then
      (112707966025617753185206498114928640000:ℤ)
    else
      (1163675842922368033924055040000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (121615110685344646699303994759577600000:ℤ)
    else
      (19701647931025832765287247151051571200000:ℤ)))
    else
      (if j.val < 46 then
      (2393750223619638680982400528852765900800000:ℤ)
    else
      (if j.val < 47 then
      (258525024150920977546099257116098717286400000:ℤ)
    else
      (0:ℤ)))))))
def rowMatrix (i : Fin 45) (j : Fin 48) : ℤ :=
  (if i.val < 22 then
      (if i.val < 11 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (rowRow0 j)
    else
      (rowRow1 j))
    else
      (if i.val < 3 then
      (rowRow2 j)
    else
      (if i.val < 4 then
      (rowRow3 j)
    else
      (rowRow4 j))))
    else
      (if i.val < 8 then
      (if i.val < 6 then
      (rowRow5 j)
    else
      (if i.val < 7 then
      (rowRow6 j)
    else
      (rowRow7 j)))
    else
      (if i.val < 9 then
      (rowRow8 j)
    else
      (if i.val < 10 then
      (rowRow9 j)
    else
      (rowRow10 j)))))
    else
      (if i.val < 16 then
      (if i.val < 13 then
      (if i.val < 12 then
      (rowRow11 j)
    else
      (rowRow12 j))
    else
      (if i.val < 14 then
      (rowRow13 j)
    else
      (if i.val < 15 then
      (rowRow14 j)
    else
      (rowRow15 j))))
    else
      (if i.val < 19 then
      (if i.val < 17 then
      (rowRow16 j)
    else
      (if i.val < 18 then
      (rowRow17 j)
    else
      (rowRow18 j)))
    else
      (if i.val < 20 then
      (rowRow19 j)
    else
      (if i.val < 21 then
      (rowRow20 j)
    else
      (rowRow21 j))))))
    else
      (if i.val < 33 then
      (if i.val < 27 then
      (if i.val < 24 then
      (if i.val < 23 then
      (rowRow22 j)
    else
      (rowRow23 j))
    else
      (if i.val < 25 then
      (rowRow24 j)
    else
      (if i.val < 26 then
      (rowRow25 j)
    else
      (rowRow26 j))))
    else
      (if i.val < 30 then
      (if i.val < 28 then
      (rowRow27 j)
    else
      (if i.val < 29 then
      (rowRow28 j)
    else
      (rowRow29 j)))
    else
      (if i.val < 31 then
      (rowRow30 j)
    else
      (if i.val < 32 then
      (rowRow31 j)
    else
      (rowRow32 j)))))
    else
      (if i.val < 39 then
      (if i.val < 36 then
      (if i.val < 34 then
      (rowRow33 j)
    else
      (if i.val < 35 then
      (rowRow34 j)
    else
      (rowRow35 j)))
    else
      (if i.val < 37 then
      (rowRow36 j)
    else
      (if i.val < 38 then
      (rowRow37 j)
    else
      (rowRow38 j))))
    else
      (if i.val < 42 then
      (if i.val < 40 then
      (rowRow39 j)
    else
      (if i.val < 41 then
      (rowRow40 j)
    else
      (rowRow41 j)))
    else
      (if i.val < 43 then
      (rowRow42 j)
    else
      (if i.val < 44 then
      (rowRow43 j)
    else
      (rowRow44 j)))))))
def needIndex (a : Need) : ℕ :=
  if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=0 ∧ a.t=0 then 0
    else if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=0 ∧ a.t=1 then 1
    else if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=1 ∧ a.t=0 then 2
    else if a.x=1 ∧ a.y=1 ∧ a.r=1 ∧ a.d=0 ∧ a.t=0 then 3
    else if a.x=1 ∧ a.y=2 ∧ a.r=0 ∧ a.d=0 ∧ a.t=0 then 4
  else 0

def coverTables : Fin 5 → Fin 30 → List (Fin 45×ℚ) :=
  ![
    ![
      [(39,(-1:ℚ))],
    [(36,(-1:ℚ))],
    [(39,(-1:ℚ))],
    [(30,(-1:ℚ))],
    [(27,(-1:ℚ))],
    [(30,(-1:ℚ))],
    [(21,(-1:ℚ))],
    [(18,(-1:ℚ))],
    [(21,(-1:ℚ))],
    [(12,(-1:ℚ))],
    [(9,(-1:ℚ))],
    [(12,(-1:ℚ))],
    [(3,(-1:ℚ))],
    [(0,(-1:ℚ))],
    [(3,(-1:ℚ))],
    [(3,(1:ℚ))],
    [(0,(1:ℚ))],
    [(3,(1:ℚ))],
    [(12,(1:ℚ))],
    [(9,(1:ℚ))],
    [(12,(1:ℚ))],
    [(21,(1:ℚ))],
    [(18,(1:ℚ))],
    [(21,(1:ℚ))],
    [(30,(1:ℚ))],
    [(27,(1:ℚ))],
    [(30,(1:ℚ))],
    [(39,(1:ℚ))],
    [(36,(1:ℚ))],
    [(39,(1:ℚ))]
    ],
    ![
      [(40,(1:ℚ))],
    [(37,(1:ℚ))],
    [(40,(1:ℚ))],
    [(31,(1:ℚ))],
    [(28,(1:ℚ))],
    [(31,(1:ℚ))],
    [(22,(1:ℚ))],
    [(19,(1:ℚ))],
    [(22,(1:ℚ))],
    [(13,(1:ℚ))],
    [(10,(1:ℚ))],
    [(13,(1:ℚ))],
    [(4,(1:ℚ))],
    [(1,(1:ℚ))],
    [(4,(1:ℚ))],
    [(4,(1:ℚ))],
    [(1,(1:ℚ))],
    [(4,(1:ℚ))],
    [(13,(1:ℚ))],
    [(10,(1:ℚ))],
    [(13,(1:ℚ))],
    [(22,(1:ℚ))],
    [(19,(1:ℚ))],
    [(22,(1:ℚ))],
    [(31,(1:ℚ))],
    [(28,(1:ℚ))],
    [(31,(1:ℚ))],
    [(40,(1:ℚ))],
    [(37,(1:ℚ))],
    [(40,(1:ℚ))]
    ],
    ![
      [(42,(1:ℚ))],
    [],
    [(42,(-1:ℚ))],
    [(33,(1:ℚ))],
    [],
    [(33,(-1:ℚ))],
    [(24,(1:ℚ))],
    [],
    [(24,(-1:ℚ))],
    [(15,(1:ℚ))],
    [],
    [(15,(-1:ℚ))],
    [(6,(1:ℚ))],
    [],
    [(6,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [],
    [(6,(1:ℚ))],
    [(15,(-1:ℚ))],
    [],
    [(15,(1:ℚ))],
    [(24,(-1:ℚ))],
    [],
    [(24,(1:ℚ))],
    [(33,(-1:ℚ))],
    [],
    [(33,(1:ℚ))],
    [(42,(-1:ℚ))],
    [],
    [(42,(1:ℚ))]
    ],
    ![
      [(44,(1:ℚ))],
    [(43,(1:ℚ))],
    [(44,(1:ℚ))],
    [(35,(1:ℚ))],
    [(34,(1:ℚ))],
    [(35,(1:ℚ))],
    [(26,(1:ℚ))],
    [(25,(1:ℚ))],
    [(26,(1:ℚ))],
    [(17,(1:ℚ))],
    [(16,(1:ℚ))],
    [(17,(1:ℚ))],
    [(8,(1:ℚ))],
    [(7,(1:ℚ))],
    [(8,(1:ℚ))],
    [(8,(1:ℚ))],
    [(7,(1:ℚ))],
    [(8,(1:ℚ))],
    [(17,(1:ℚ))],
    [(16,(1:ℚ))],
    [(17,(1:ℚ))],
    [(26,(1:ℚ))],
    [(25,(1:ℚ))],
    [(26,(1:ℚ))],
    [(35,(1:ℚ))],
    [(34,(1:ℚ))],
    [(35,(1:ℚ))],
    [(44,(1:ℚ))],
    [(43,(1:ℚ))],
    [(44,(1:ℚ))]
    ],
    ![
      [(41,(-1:ℚ))],
    [(38,(-1:ℚ))],
    [(41,(-1:ℚ))],
    [(32,(-1:ℚ))],
    [(29,(-1:ℚ))],
    [(32,(-1:ℚ))],
    [(23,(-1:ℚ))],
    [(20,(-1:ℚ))],
    [(23,(-1:ℚ))],
    [(14,(-1:ℚ))],
    [(11,(-1:ℚ))],
    [(14,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [(2,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [(5,(1:ℚ))],
    [(2,(1:ℚ))],
    [(5,(1:ℚ))],
    [(14,(1:ℚ))],
    [(11,(1:ℚ))],
    [(14,(1:ℚ))],
    [(23,(1:ℚ))],
    [(20,(1:ℚ))],
    [(23,(1:ℚ))],
    [(32,(1:ℚ))],
    [(29,(1:ℚ))],
    [(32,(1:ℚ))],
    [(41,(1:ℚ))],
    [(38,(1:ℚ))],
    [(41,(1:ℚ))]
    ]
  ]
def comb (a : Need) : List (Fin 45×ℚ) :=
  coverTables ⟨(needIndex a)%5,Nat.mod_lt _ (by decide)⟩
    ⟨(a.i*3+a.j)%30,Nat.mod_lt _ (by decide)⟩

private def coverChunk0 : List Need := [
  ⟨0,0,1,1,0,0,0⟩,
  ⟨0,1,1,1,0,0,0⟩,
  ⟨0,2,1,1,0,0,0⟩,
  ⟨1,0,1,1,0,0,0⟩,
  ⟨1,1,1,1,0,0,0⟩,
  ⟨1,2,1,1,0,0,0⟩,
  ⟨2,0,1,1,0,0,0⟩,
  ⟨2,1,1,1,0,0,0⟩,
  ⟨2,2,1,1,0,0,0⟩,
  ⟨3,0,1,1,0,0,0⟩,
  ⟨3,1,1,1,0,0,0⟩,
  ⟨3,2,1,1,0,0,0⟩,
  ⟨4,0,1,1,0,0,0⟩,
  ⟨4,1,1,1,0,0,0⟩,
  ⟨4,2,1,1,0,0,0⟩,
  ⟨5,0,1,1,0,0,0⟩,
  ⟨5,1,1,1,0,0,0⟩,
  ⟨5,2,1,1,0,0,0⟩,
  ⟨6,0,1,1,0,0,0⟩,
  ⟨6,1,1,1,0,0,0⟩,
  ⟨6,2,1,1,0,0,0⟩,
  ⟨7,0,1,1,0,0,0⟩,
  ⟨7,1,1,1,0,0,0⟩,
  ⟨7,2,1,1,0,0,0⟩,
  ⟨8,0,1,1,0,0,0⟩,
  ⟨8,1,1,1,0,0,0⟩,
  ⟨8,2,1,1,0,0,0⟩,
  ⟨9,0,1,1,0,0,0⟩,
  ⟨9,1,1,1,0,0,0⟩,
  ⟨9,2,1,1,0,0,0⟩,
  ⟨0,0,1,1,0,0,1⟩,
  ⟨0,1,1,1,0,0,1⟩,
  ⟨0,2,1,1,0,0,1⟩,
  ⟨1,0,1,1,0,0,1⟩,
  ⟨1,1,1,1,0,0,1⟩,
  ⟨1,2,1,1,0,0,1⟩,
  ⟨2,0,1,1,0,0,1⟩,
  ⟨2,1,1,1,0,0,1⟩,
  ⟨2,2,1,1,0,0,1⟩,
  ⟨3,0,1,1,0,0,1⟩
]
private def coverChunk1 : List Need := [
  ⟨3,1,1,1,0,0,1⟩,
  ⟨3,2,1,1,0,0,1⟩,
  ⟨4,0,1,1,0,0,1⟩,
  ⟨4,1,1,1,0,0,1⟩,
  ⟨4,2,1,1,0,0,1⟩,
  ⟨5,0,1,1,0,0,1⟩,
  ⟨5,1,1,1,0,0,1⟩,
  ⟨5,2,1,1,0,0,1⟩,
  ⟨6,0,1,1,0,0,1⟩,
  ⟨6,1,1,1,0,0,1⟩,
  ⟨6,2,1,1,0,0,1⟩,
  ⟨7,0,1,1,0,0,1⟩,
  ⟨7,1,1,1,0,0,1⟩,
  ⟨7,2,1,1,0,0,1⟩,
  ⟨8,0,1,1,0,0,1⟩,
  ⟨8,1,1,1,0,0,1⟩,
  ⟨8,2,1,1,0,0,1⟩,
  ⟨9,0,1,1,0,0,1⟩,
  ⟨9,1,1,1,0,0,1⟩,
  ⟨9,2,1,1,0,0,1⟩,
  ⟨0,0,1,1,0,1,0⟩,
  ⟨0,1,1,1,0,1,0⟩,
  ⟨0,2,1,1,0,1,0⟩,
  ⟨1,0,1,1,0,1,0⟩,
  ⟨1,1,1,1,0,1,0⟩,
  ⟨1,2,1,1,0,1,0⟩,
  ⟨2,0,1,1,0,1,0⟩,
  ⟨2,1,1,1,0,1,0⟩,
  ⟨2,2,1,1,0,1,0⟩,
  ⟨3,0,1,1,0,1,0⟩,
  ⟨3,1,1,1,0,1,0⟩,
  ⟨3,2,1,1,0,1,0⟩,
  ⟨4,0,1,1,0,1,0⟩,
  ⟨4,1,1,1,0,1,0⟩,
  ⟨4,2,1,1,0,1,0⟩,
  ⟨5,0,1,1,0,1,0⟩,
  ⟨5,1,1,1,0,1,0⟩,
  ⟨5,2,1,1,0,1,0⟩,
  ⟨6,0,1,1,0,1,0⟩,
  ⟨6,1,1,1,0,1,0⟩
]
private def coverChunk2 : List Need := [
  ⟨6,2,1,1,0,1,0⟩,
  ⟨7,0,1,1,0,1,0⟩,
  ⟨7,1,1,1,0,1,0⟩,
  ⟨7,2,1,1,0,1,0⟩,
  ⟨8,0,1,1,0,1,0⟩,
  ⟨8,1,1,1,0,1,0⟩,
  ⟨8,2,1,1,0,1,0⟩,
  ⟨9,0,1,1,0,1,0⟩,
  ⟨9,1,1,1,0,1,0⟩,
  ⟨9,2,1,1,0,1,0⟩,
  ⟨0,0,1,1,1,0,0⟩,
  ⟨0,1,1,1,1,0,0⟩,
  ⟨0,2,1,1,1,0,0⟩,
  ⟨1,0,1,1,1,0,0⟩,
  ⟨1,1,1,1,1,0,0⟩,
  ⟨1,2,1,1,1,0,0⟩,
  ⟨2,0,1,1,1,0,0⟩,
  ⟨2,1,1,1,1,0,0⟩,
  ⟨2,2,1,1,1,0,0⟩,
  ⟨3,0,1,1,1,0,0⟩,
  ⟨3,1,1,1,1,0,0⟩,
  ⟨3,2,1,1,1,0,0⟩,
  ⟨4,0,1,1,1,0,0⟩,
  ⟨4,1,1,1,1,0,0⟩,
  ⟨4,2,1,1,1,0,0⟩,
  ⟨5,0,1,1,1,0,0⟩,
  ⟨5,1,1,1,1,0,0⟩,
  ⟨5,2,1,1,1,0,0⟩,
  ⟨6,0,1,1,1,0,0⟩,
  ⟨6,1,1,1,1,0,0⟩,
  ⟨6,2,1,1,1,0,0⟩,
  ⟨7,0,1,1,1,0,0⟩,
  ⟨7,1,1,1,1,0,0⟩,
  ⟨7,2,1,1,1,0,0⟩,
  ⟨8,0,1,1,1,0,0⟩,
  ⟨8,1,1,1,1,0,0⟩,
  ⟨8,2,1,1,1,0,0⟩,
  ⟨9,0,1,1,1,0,0⟩,
  ⟨9,1,1,1,1,0,0⟩,
  ⟨9,2,1,1,1,0,0⟩
]
private def coverChunk3 : List Need := [
  ⟨0,0,1,2,0,0,0⟩,
  ⟨0,1,1,2,0,0,0⟩,
  ⟨0,2,1,2,0,0,0⟩,
  ⟨1,0,1,2,0,0,0⟩,
  ⟨1,1,1,2,0,0,0⟩,
  ⟨1,2,1,2,0,0,0⟩,
  ⟨2,0,1,2,0,0,0⟩,
  ⟨2,1,1,2,0,0,0⟩,
  ⟨2,2,1,2,0,0,0⟩,
  ⟨3,0,1,2,0,0,0⟩,
  ⟨3,1,1,2,0,0,0⟩,
  ⟨3,2,1,2,0,0,0⟩,
  ⟨4,0,1,2,0,0,0⟩,
  ⟨4,1,1,2,0,0,0⟩,
  ⟨4,2,1,2,0,0,0⟩,
  ⟨5,0,1,2,0,0,0⟩,
  ⟨5,1,1,2,0,0,0⟩,
  ⟨5,2,1,2,0,0,0⟩,
  ⟨6,0,1,2,0,0,0⟩,
  ⟨6,1,1,2,0,0,0⟩,
  ⟨6,2,1,2,0,0,0⟩,
  ⟨7,0,1,2,0,0,0⟩,
  ⟨7,1,1,2,0,0,0⟩,
  ⟨7,2,1,2,0,0,0⟩,
  ⟨8,0,1,2,0,0,0⟩,
  ⟨8,1,1,2,0,0,0⟩,
  ⟨8,2,1,2,0,0,0⟩,
  ⟨9,0,1,2,0,0,0⟩,
  ⟨9,1,1,2,0,0,0⟩,
  ⟨9,2,1,2,0,0,0⟩
]
private theorem coverPart0 : coverChunk0.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 10 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart1 : coverChunk1.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 10 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart2 : coverChunk2.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 10 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart3 : coverChunk3.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 10 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
theorem exactCover_ok : homogeneousCoverCheck 10 3 2 1 cols rowMatrix comb=true := by
  unfold homogeneousCoverCheck
  rw [show needs 10 3 5 2 1 = coverChunk0 ++ (coverChunk1 ++ (coverChunk2 ++ (coverChunk3))) from by decide +kernel]
  simp only [List.all_append, coverPart0, coverPart1, coverPart2, coverPart3]; rfl


def pivot : Fin 45 ⊕ Fin 3 ≃ Fin 48 := finSumFinEquiv

def invRows : List (List ℕ) := [
  [414,336,724,537,869,127,300,56,492,895,668,80,552,629,828,152,851,634,353,982,224,621,145,34,293,294,788,714,647,614,810,129,750,420,743,39,509,607,868,129,577,231,789,853,879],
  [454,576,945,605,407,437,27,879,439,686,753,625,779,153,316,520,990,978,944,108,476,325,516,719,913,801,1008,707,736,255,479,421,394,277,554,392,164,428,64,283,461,260,435,681,956],
  [315,86,415,463,81,736,65,914,751,374,298,170,939,136,314,411,281,873,415,750,688,301,69,769,286,915,900,314,536,794,627,546,651,291,230,681,455,904,635,781,181,712,272,619,278],
  [870,983,341,601,856,123,325,427,968,146,114,581,521,116,826,79,291,474,753,45,246,572,841,827,521,211,449,964,555,825,293,995,983,17,584,168,292,237,519,709,320,1002,935,141,599],
  [879,245,398,582,328,809,434,295,510,411,279,115,586,772,973,290,739,204,352,779,509,540,572,366,274,840,479,596,133,481,233,888,269,427,184,569,933,573,700,999,289,170,341,485,188],
  [648,252,430,823,611,470,977,774,913,384,462,5,778,627,558,414,807,721,768,688,592,814,260,730,861,563,327,904,90,845,197,165,994,938,504,494,370,855,101,989,551,310,190,751,146],
  [448,869,214,572,222,96,786,130,226,654,836,69,686,934,551,732,917,655,755,767,703,136,305,957,92,967,484,918,726,868,38,810,48,167,38,538,471,975,354,304,526,344,316,580,598],
  [348,71,27,350,198,898,623,774,58,500,537,39,184,93,726,10,754,541,229,310,948,809,972,837,742,886,142,827,992,362,404,13,531,696,564,256,15,31,442,962,575,635,684,424,684],
  [169,463,837,60,65,508,197,196,930,751,910,821,448,703,92,154,349,296,684,146,374,483,219,468,221,836,496,296,758,529,238,172,639,55,667,526,88,420,500,526,753,960,218,164,482],
  [629,736,131,995,713,708,69,27,366,587,683,595,590,677,389,934,561,269,466,698,400,467,779,4,89,580,12,117,817,1007,132,665,71,111,476,511,146,838,806,975,140,776,81,304,115],
  [925,81,998,418,650,655,258,556,455,646,1008,823,788,856,504,34,582,995,541,130,425,930,133,962,250,170,181,878,288,413,311,576,12,611,322,971,99,253,53,372,782,580,285,392,32],
  [674,868,442,341,427,812,909,547,244,819,683,975,167,826,191,172,446,749,923,451,629,960,824,407,500,846,363,30,478,192,64,413,878,870,994,45,646,20,83,677,495,730,575,74,495],
  [351,703,53,74,833,738,504,284,469,187,406,332,119,173,436,967,109,235,794,399,850,184,580,286,560,943,789,277,743,447,26,629,816,283,892,436,307,992,719,136,102,160,587,884,478],
  [881,719,534,630,755,47,1008,429,655,472,249,311,361,727,134,180,187,575,153,381,738,427,532,820,573,940,817,307,458,260,347,1000,358,151,978,973,951,22,538,283,800,303,840,42,659],
  [835,93,360,809,754,105,111,615,814,968,226,599,466,18,537,342,896,291,795,555,452,105,200,786,165,833,615,420,974,30,56,625,340,939,412,787,696,388,621,600,620,961,872,619,307],
  [181,613,802,795,871,207,389,3,240,652,270,31,88,289,698,625,125,755,163,357,138,193,271,921,67,410,40,395,635,427,45,53,155,713,971,45,143,46,185,287,196,412,702,165,679],
  [698,394,653,380,327,291,737,763,71,172,824,139,571,596,569,967,545,24,857,282,174,685,979,707,368,408,234,997,965,365,43,703,753,798,838,652,541,553,938,248,174,841,34,730,576],
  [836,569,772,498,672,482,73,910,454,728,749,27,468,214,521,103,650,637,563,873,319,651,310,574,541,547,134,271,844,806,294,136,969,817,261,649,379,437,387,385,374,531,428,691,689],
  [523,875,380,403,829,351,727,669,588,194,788,498,117,127,372,934,859,138,887,675,919,784,684,658,364,620,146,722,816,287,152,331,895,265,753,418,626,947,525,65,621,381,245,284,815],
  [120,880,459,795,930,799,972,696,1,172,99,917,401,898,739,911,956,615,350,330,445,763,580,870,202,550,389,824,544,462,655,70,367,916,737,946,756,575,932,437,223,116,196,135,208],
  [420,318,81,810,665,830,542,98,69,932,9,391,521,277,714,501,912,347,695,513,973,546,344,938,602,565,310,800,120,349,10,4,126,282,563,398,784,412,454,366,444,706,707,448,461],
  [13,405,647,797,629,216,835,176,168,186,740,251,250,962,78,544,407,930,198,560,543,309,668,746,235,804,553,464,894,855,239,17,112,684,541,773,352,860,262,449,42,1006,929,482,339],
  [344,866,486,333,302,967,884,169,41,159,301,763,291,571,903,107,806,762,110,336,267,751,247,217,277,569,431,329,495,341,547,999,941,903,534,775,812,193,154,691,259,172,197,840,771],
  [738,849,50,721,58,26,570,551,1004,531,494,639,621,553,111,32,96,363,837,330,672,280,256,937,260,873,278,920,265,368,394,331,730,49,977,595,634,639,639,999,623,117,468,969,623],
  [888,802,845,398,188,33,897,965,108,741,457,282,904,673,470,367,566,627,918,461,655,692,427,304,653,66,816,601,868,985,350,434,168,261,66,375,715,819,207,414,76,893,785,605,366],
  [278,285,363,350,445,428,560,690,522,428,608,190,1005,299,107,882,233,617,880,883,476,545,108,421,961,580,724,246,455,494,977,407,519,349,227,816,670,144,371,447,656,664,207,889,994],
  [661,448,817,981,195,716,508,595,730,845,534,829,915,818,832,836,299,38,681,463,387,516,315,401,444,492,491,537,7,1005,967,162,689,934,21,401,426,235,579,672,746,909,332,847,720],
  [321,614,384,461,168,956,289,894,807,585,154,697,641,33,1002,857,828,611,559,683,901,308,916,908,114,396,780,1007,830,667,712,229,914,376,22,450,1002,350,374,489,582,491,496,685,612],
  [582,236,124,688,813,827,99,720,129,868,933,36,650,468,604,71,831,550,785,810,192,160,106,880,141,257,148,963,276,253,958,228,45,338,696,926,942,480,783,435,887,501,896,819,229],
  [503,879,876,95,620,561,264,446,494,256,528,286,401,752,119,708,883,767,641,260,296,451,898,672,461,181,625,844,154,871,90,372,16,255,833,616,286,288,177,912,685,744,215,370,923],
  [403,268,179,587,286,584,440,420,97,243,60,540,790,67,843,810,317,870,367,186,39,539,796,693,167,101,617,806,1002,707,353,485,991,1006,422,487,247,817,177,229,411,686,823,553,352],
  [869,158,396,403,668,290,924,292,999,913,749,637,153,3,535,199,164,64,27,318,63,1,92,37,165,791,286,174,583,824,5,636,48,700,805,178,493,907,844,145,488,158,680,56,251],
  [316,98,352,794,94,265,620,377,338,856,674,10,858,125,267,342,344,113,119,624,220,32,474,696,228,420,838,281,231,808,187,179,360,247,131,515,423,824,528,978,978,303,834,705,76],
  [145,3,397,679,562,500,514,152,169,493,526,544,795,189,768,682,172,511,947,927,160,191,92,93,650,915,930,949,540,686,184,155,923,788,13,25,991,787,270,185,945,702,908,390,243],
  [287,587,120,603,919,495,595,591,924,951,557,246,87,756,669,713,215,119,14,714,191,858,182,241,652,72,314,911,386,983,194,954,264,521,933,870,301,266,1003,712,717,495,540,835,702],
  [720,471,419,925,831,766,955,724,972,76,676,86,359,620,814,368,556,451,141,635,988,532,704,793,501,606,492,682,425,855,198,275,972,228,231,274,364,444,894,765,865,290,838,396,1003],
  [13,647,488,229,218,306,236,301,385,182,818,937,18,608,908,434,301,419,678,181,126,852,578,110,495,71,819,345,45,345,932,566,907,699,455,680,635,751,142,65,685,708,732,719,664],
  [76,607,158,828,520,748,910,132,158,524,901,975,600,943,758,50,6,803,770,948,822,808,366,30,116,40,434,575,872,305,119,486,505,725,624,85,692,410,314,208,196,598,855,838,990],
  [569,144,952,474,720,121,181,602,789,467,754,797,18,17,573,773,1002,869,878,129,689,975,928,334,918,164,538,253,173,413,129,241,965,185,562,237,278,109,488,339,723,41,449,527,465],
  [684,610,862,651,939,950,761,188,52,352,487,934,909,36,527,248,76,299,448,310,826,336,176,978,647,81,609,647,190,455,1003,353,293,558,610,434,52,23,78,455,337,585,158,563,5],
  [282,183,370,412,237,595,687,100,581,68,452,173,984,568,754,454,108,273,934,102,263,320,114,545,601,247,41,249,537,420,577,187,314,249,534,534,647,726,265,214,822,710,978,413,251],
  [768,588,857,381,990,850,755,770,186,593,714,618,70,973,379,794,774,220,828,328,375,809,433,371,342,904,380,86,303,539,290,104,409,621,938,309,276,629,589,917,818,832,67,131,356],
  [475,240,957,304,427,977,50,977,812,160,585,399,845,500,965,831,511,465,5,336,554,254,947,233,198,891,399,900,325,267,421,80,166,936,803,52,244,341,204,852,453,848,791,962,945],
  [30,531,819,523,868,433,340,904,284,680,798,622,219,467,973,627,563,605,227,729,361,410,518,109,45,736,832,659,757,642,930,124,300,562,800,691,916,747,384,483,139,343,898,110,315],
  [316,466,670,359,273,145,321,789,574,560,757,349,271,463,314,849,107,971,960,513,513,558,900,506,566,552,66,607,242,609,258,993,293,926,945,232,856,950,464,636,808,771,470,709,26]
]
def bCols : List (List ℕ) := [
  [1,0,1,1,0,1,0,1,1,3,0,3,3,0,3,0,1,1,5,0,5,5,0,5,0,1,1,7,0,7,7,0,7,0,1,1,9,0,9,9,0,9,0,1,1],
  [1,0,1,1,0,1,0,3,3,27,0,27,27,0,27,0,27,27,125,0,125,125,0,125,0,75,75,343,0,343,343,0,343,0,147,147,729,0,729,729,0,729,0,243,243],
  [1,0,1,1,0,1,0,5,5,243,0,243,243,0,243,0,405,405,98,0,98,98,0,98,0,98,98,663,0,663,663,0,663,0,906,906,527,0,527,527,0,527,0,517,517],
  [1,0,1,1,0,1,0,7,7,169,0,169,169,0,169,0,58,58,432,0,432,432,0,432,0,403,403,199,0,199,199,0,199,0,199,199,309,0,309,309,0,309,0,913,913],
  [1,0,1,1,0,1,0,9,9,512,0,512,512,0,512,0,527,527,710,0,710,710,0,710,0,269,269,670,0,670,670,0,670,0,429,429,813,0,813,813,0,813,0,813,813],
  [1,0,1,1,0,1,0,11,11,572,0,572,572,0,572,0,752,752,597,0,597,597,0,597,0,708,708,542,0,542,542,0,542,0,131,131,268,0,268,268,0,268,0,776,776],
  [1,0,1,1,0,1,0,13,13,103,0,103,103,0,103,0,110,110,799,0,799,799,0,799,0,463,463,324,0,324,324,0,324,0,890,890,519,0,519,519,0,519,0,77,77],
  [0,0,0,4,0,4,4,0,4,0,0,0,12,0,12,12,0,4,0,0,0,20,0,20,20,0,4,0,0,0,28,0,28,28,0,4,0,0,0,36,0,36,36,0,4],
  [0,0,0,4,0,4,4,0,12,0,0,0,108,0,108,108,0,108,0,0,0,500,0,500,500,0,300,0,0,0,363,0,363,363,0,588,0,0,0,898,0,898,898,0,972],
  [0,0,0,4,0,4,4,0,20,0,0,0,972,0,972,972,0,611,0,0,0,392,0,392,392,0,392,0,0,0,634,0,634,634,0,597,0,0,0,90,0,90,90,0,50],
  [654,1,299,682,1,355,0,0,0,28,1,56,995,1,981,0,0,0,271,1,542,369,1,738,0,0,0,934,1,859,542,1,75,0,0,0,675,1,341,167,1,334,0,0,0],
  [654,1,299,682,1,355,0,299,355,252,9,504,883,9,757,0,168,925,721,25,433,144,25,288,0,692,663,361,49,722,324,49,648,0,968,525,189,81,378,410,81,820,0,42,988],
  [654,1,299,682,1,355,0,598,710,250,81,500,884,81,759,0,1006,506,872,625,735,573,625,137,0,294,862,536,383,63,741,383,473,0,18,1000,174,507,348,922,507,835,0,750,634],
  [654,1,299,682,1,355,0,897,56,232,729,464,893,729,777,0,464,777,611,490,213,199,490,398,0,935,37,30,605,60,994,605,979,0,314,852,977,707,945,16,707,32,0,315,347],
  [654,1,299,682,1,355,0,187,411,70,507,140,974,507,939,0,523,243,140,142,280,939,142,869,0,224,897,461,384,922,274,384,548,0,671,169,435,763,870,287,763,574,0,723,143],
  [654,1,299,682,1,355,0,486,766,630,527,251,694,527,379,0,82,968,473,523,946,268,523,536,0,946,536,391,654,782,309,654,618,0,991,9,929,254,849,40,254,80,0,808,605],
  [654,1,299,682,1,355,0,785,112,625,707,241,192,707,384,0,482,768,726,967,443,646,967,283,0,128,945,997,767,985,6,767,12,0,556,731,583,394,157,213,394,426,0,441,284],
  [0,0,0,710,4,411,710,0,0,0,0,0,953,4,897,953,0,0,0,0,0,467,4,934,467,0,0,0,0,0,150,4,300,150,0,0,0,0,0,668,4,327,668,0,0],
  [0,0,0,710,4,411,710,0,411,0,0,0,505,36,1,505,0,673,0,0,0,576,100,143,576,0,634,0,0,0,287,196,574,287,0,82,0,0,0,631,324,253,631,0,925],
  [0,0,0,710,4,411,710,0,822,0,0,0,509,324,9,509,0,6,0,0,0,274,482,548,274,0,421,0,0,0,946,523,883,946,0,973,0,0,0,661,10,313,661,0,518],
  [909,299,609,984,355,909,0,909,984,334,168,327,588,925,334,0,784,196,938,692,725,739,663,938,0,793,955,24,968,96,6,525,24,0,580,145,49,42,196,769,988,49,0,566,646],
  [909,299,609,984,355,909,0,709,934,988,503,925,247,253,988,0,988,247,243,147,972,313,431,243,0,953,995,167,9,668,294,500,167,0,504,126,942,375,741,740,317,942,0,314,583],
  [909,299,609,984,355,909,0,509,884,820,491,253,205,259,820,0,694,678,21,648,84,762,685,21,0,21,762,111,441,444,280,284,111,0,800,200,627,105,490,409,452,627,0,12,3],
  [909,299,609,984,355,909,0,309,834,317,383,259,836,313,317,0,67,269,525,56,82,888,981,525,0,735,436,394,420,567,603,799,394,0,394,603,337,433,339,841,288,337,0,150,542],
  [909,299,609,984,355,909,0,109,784,835,420,313,461,799,835,0,487,374,8,391,32,2,309,8,0,418,609,135,400,540,286,809,135,0,606,656,54,767,216,518,121,54,0,54,518],
  [909,299,609,984,355,909,0,918,734,452,753,799,113,128,452,0,312,78,200,694,800,50,662,200,0,440,110,561,429,226,897,290,561,0,305,833,338,578,343,589,720,338,0,301,832],
  [0,0,0,909,411,609,909,0,909,0,0,0,334,673,327,334,0,784,0,0,0,938,634,725,938,0,793,0,0,0,24,82,96,24,0,580,0,0,0,49,925,196,49,0,566],
  [0,0,0,909,411,609,909,0,709,0,0,0,988,3,925,988,0,988,0,0,0,243,715,972,243,0,953,0,0,0,167,991,668,167,0,504,0,0,0,942,259,741,942,0,314],
  [185,709,471,103,934,824,0,0,0,763,334,50,283,588,246,0,0,0,995,361,897,254,847,14,0,0,0,896,731,105,897,435,113,0,0,0,648,689,139,928,929,361,0,0,0],
  [185,709,471,103,934,824,0,370,206,813,988,450,529,247,196,0,542,689,659,953,227,296,995,350,0,869,522,517,504,100,566,126,492,0,436,450,20,314,160,502,583,989,0,565,560],
  [185,709,471,103,934,824,0,740,412,254,820,14,725,205,755,0,675,294,331,618,630,337,659,678,0,63,875,108,480,864,491,120,901,0,350,713,611,209,852,302,809,398,0,720,919],
  [185,709,471,103,934,824,0,101,618,268,317,126,471,836,741,0,536,942,203,315,615,353,331,806,0,849,20,247,313,967,852,835,762,0,500,442,50,785,400,246,953,959,0,706,164],
  [185,709,471,103,934,824,0,471,824,394,835,125,203,461,615,0,378,205,30,812,240,753,203,979,0,48,1003,1004,202,969,379,555,5,0,715,289,14,18,112,755,509,995,0,573,559],
  [185,709,471,103,934,824,0,841,21,519,452,116,818,113,490,0,721,36,750,120,955,663,30,259,0,491,317,764,817,58,409,961,245,0,659,296,125,449,1000,615,869,884,0,251,347],
  [0,0,0,412,709,269,412,0,0,0,0,0,123,334,984,123,0,0,0,0,0,7,361,56,7,0,0,0,0,0,561,731,452,561,0,0,0,0,0,685,689,435,685,0,0],
  [0,0,0,412,709,269,412,0,824,0,0,0,98,988,784,98,0,738,0,0,0,175,953,391,175,0,70,0,0,0,246,504,959,246,0,791,0,0,0,999,314,929,999,0,222],
  [919,740,578,625,412,919,0,919,625,525,75,328,222,369,525,0,175,74,201,729,189,454,35,201,0,242,898,803,872,740,870,900,803,0,403,845,491,121,793,346,111,491,0,503,599],
  [919,740,578,625,412,919,0,739,866,689,675,934,989,294,689,0,689,989,989,63,689,251,875,989,0,997,756,1005,350,945,252,713,1005,0,719,108,420,720,666,783,919,420,0,140,261],
  [919,740,578,625,412,919,0,559,98,147,21,334,829,628,147,0,245,709,509,566,72,221,686,509,0,509,221,813,1006,900,240,631,813,0,869,748,723,807,469,865,782,723,0,738,929],
  [919,740,578,625,412,919,0,379,339,314,189,988,398,607,314,0,60,256,617,24,791,480,1006,617,0,662,672,486,862,713,661,649,486,0,486,661,41,791,656,444,784,41,0,144,9],
  [919,740,578,625,412,919,0,199,580,808,692,820,555,418,808,0,406,656,290,600,604,901,934,290,0,522,411,607,869,631,101,522,607,0,348,274,294,504,668,649,946,294,0,294,649],
  [0,0,0,482,639,649,482,0,482,0,0,0,888,467,82,888,0,296,0,0,0,807,140,804,807,0,565,0,0,0,453,573,185,453,0,353,0,0,0,375,444,955,375,0,378],
  [671,559,283,452,98,338,0,0,0,864,875,405,982,370,145,0,0,0,1006,201,913,410,454,3,0,0,0,45,1006,431,913,189,964,0,0,0,501,497,897,142,977,508,0,0,0],
  [671,559,283,452,98,338,0,333,904,713,812,618,766,303,296,0,139,847,934,989,627,160,251,75,0,979,64,187,862,939,341,180,822,0,630,674,221,906,9,403,435,788,0,946,538],
  [671,559,283,452,98,338,0,666,799,363,245,517,840,709,646,0,484,111,143,509,540,973,221,866,0,518,173,82,869,606,565,748,927,0,191,467,748,738,729,355,929,261,0,893,382]
]
def inverse : Matrix (Fin 45) (Fin 45) (ZMod 1009) :=
  matrixOfRows invRows
private theorem invRows_ok : rowsOK 1009 45 45 invRows = true := by decide +kernel
private theorem bCols_ok : rowsOK 1009 45 45 bCols = true := by decide +kernel
private theorem invRowCheck0 : checkCols 1009 0 (invRows.getD 0 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck1 : checkCols 1009 1 (invRows.getD 1 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck2 : checkCols 1009 2 (invRows.getD 2 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck3 : checkCols 1009 3 (invRows.getD 3 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck4 : checkCols 1009 4 (invRows.getD 4 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck5 : checkCols 1009 5 (invRows.getD 5 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck6 : checkCols 1009 6 (invRows.getD 6 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck7 : checkCols 1009 7 (invRows.getD 7 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck8 : checkCols 1009 8 (invRows.getD 8 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck9 : checkCols 1009 9 (invRows.getD 9 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck10 : checkCols 1009 10 (invRows.getD 10 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck11 : checkCols 1009 11 (invRows.getD 11 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck12 : checkCols 1009 12 (invRows.getD 12 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck13 : checkCols 1009 13 (invRows.getD 13 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck14 : checkCols 1009 14 (invRows.getD 14 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck15 : checkCols 1009 15 (invRows.getD 15 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck16 : checkCols 1009 16 (invRows.getD 16 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck17 : checkCols 1009 17 (invRows.getD 17 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck18 : checkCols 1009 18 (invRows.getD 18 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck19 : checkCols 1009 19 (invRows.getD 19 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck20 : checkCols 1009 20 (invRows.getD 20 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck21 : checkCols 1009 21 (invRows.getD 21 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck22 : checkCols 1009 22 (invRows.getD 22 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck23 : checkCols 1009 23 (invRows.getD 23 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck24 : checkCols 1009 24 (invRows.getD 24 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck25 : checkCols 1009 25 (invRows.getD 25 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck26 : checkCols 1009 26 (invRows.getD 26 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck27 : checkCols 1009 27 (invRows.getD 27 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck28 : checkCols 1009 28 (invRows.getD 28 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck29 : checkCols 1009 29 (invRows.getD 29 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck30 : checkCols 1009 30 (invRows.getD 30 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck31 : checkCols 1009 31 (invRows.getD 31 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck32 : checkCols 1009 32 (invRows.getD 32 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck33 : checkCols 1009 33 (invRows.getD 33 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck34 : checkCols 1009 34 (invRows.getD 34 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck35 : checkCols 1009 35 (invRows.getD 35 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck36 : checkCols 1009 36 (invRows.getD 36 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck37 : checkCols 1009 37 (invRows.getD 37 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck38 : checkCols 1009 38 (invRows.getD 38 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck39 : checkCols 1009 39 (invRows.getD 39 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck40 : checkCols 1009 40 (invRows.getD 40 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck41 : checkCols 1009 41 (invRows.getD 41 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck42 : checkCols 1009 42 (invRows.getD 42 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck43 : checkCols 1009 43 (invRows.getD 43 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck44 : checkCols 1009 44 (invRows.getD 44 []) 0 bCols = true := by decide +kernel
private theorem bCol0_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨0, by decide⟩ = bCols.getD 0 [] := by decide +kernel
private theorem bCol1_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨1, by decide⟩ = bCols.getD 1 [] := by decide +kernel
private theorem bCol2_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨2, by decide⟩ = bCols.getD 2 [] := by decide +kernel
private theorem bCol3_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨3, by decide⟩ = bCols.getD 3 [] := by decide +kernel
private theorem bCol4_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨4, by decide⟩ = bCols.getD 4 [] := by decide +kernel
private theorem bCol5_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨5, by decide⟩ = bCols.getD 5 [] := by decide +kernel
private theorem bCol6_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨6, by decide⟩ = bCols.getD 6 [] := by decide +kernel
private theorem bCol7_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨7, by decide⟩ = bCols.getD 7 [] := by decide +kernel
private theorem bCol8_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨8, by decide⟩ = bCols.getD 8 [] := by decide +kernel
private theorem bCol9_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨9, by decide⟩ = bCols.getD 9 [] := by decide +kernel
private theorem bCol10_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨10, by decide⟩ = bCols.getD 10 [] := by decide +kernel
private theorem bCol11_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨11, by decide⟩ = bCols.getD 11 [] := by decide +kernel
private theorem bCol12_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨12, by decide⟩ = bCols.getD 12 [] := by decide +kernel
private theorem bCol13_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨13, by decide⟩ = bCols.getD 13 [] := by decide +kernel
private theorem bCol14_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨14, by decide⟩ = bCols.getD 14 [] := by decide +kernel
private theorem bCol15_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨15, by decide⟩ = bCols.getD 15 [] := by decide +kernel
private theorem bCol16_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨16, by decide⟩ = bCols.getD 16 [] := by decide +kernel
private theorem bCol17_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨17, by decide⟩ = bCols.getD 17 [] := by decide +kernel
private theorem bCol18_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨18, by decide⟩ = bCols.getD 18 [] := by decide +kernel
private theorem bCol19_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨19, by decide⟩ = bCols.getD 19 [] := by decide +kernel
private theorem bCol20_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨20, by decide⟩ = bCols.getD 20 [] := by decide +kernel
private theorem bCol21_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨21, by decide⟩ = bCols.getD 21 [] := by decide +kernel
private theorem bCol22_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨22, by decide⟩ = bCols.getD 22 [] := by decide +kernel
private theorem bCol23_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨23, by decide⟩ = bCols.getD 23 [] := by decide +kernel
private theorem bCol24_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨24, by decide⟩ = bCols.getD 24 [] := by decide +kernel
private theorem bCol25_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨25, by decide⟩ = bCols.getD 25 [] := by decide +kernel
private theorem bCol26_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨26, by decide⟩ = bCols.getD 26 [] := by decide +kernel
private theorem bCol27_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨27, by decide⟩ = bCols.getD 27 [] := by decide +kernel
private theorem bCol28_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨28, by decide⟩ = bCols.getD 28 [] := by decide +kernel
private theorem bCol29_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨29, by decide⟩ = bCols.getD 29 [] := by decide +kernel
private theorem bCol30_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨30, by decide⟩ = bCols.getD 30 [] := by decide +kernel
private theorem bCol31_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨31, by decide⟩ = bCols.getD 31 [] := by decide +kernel
private theorem bCol32_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨32, by decide⟩ = bCols.getD 32 [] := by decide +kernel
private theorem bCol33_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨33, by decide⟩ = bCols.getD 33 [] := by decide +kernel
private theorem bCol34_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨34, by decide⟩ = bCols.getD 34 [] := by decide +kernel
private theorem bCol35_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨35, by decide⟩ = bCols.getD 35 [] := by decide +kernel
private theorem bCol36_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨36, by decide⟩ = bCols.getD 36 [] := by decide +kernel
private theorem bCol37_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨37, by decide⟩ = bCols.getD 37 [] := by decide +kernel
private theorem bCol38_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨38, by decide⟩ = bCols.getD 38 [] := by decide +kernel
private theorem bCol39_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨39, by decide⟩ = bCols.getD 39 [] := by decide +kernel
private theorem bCol40_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨40, by decide⟩ = bCols.getD 40 [] := by decide +kernel
private theorem bCol41_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨41, by decide⟩ = bCols.getD 41 [] := by decide +kernel
private theorem bCol42_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨42, by decide⟩ = bCols.getD 42 [] := by decide +kernel
private theorem bCol43_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨43, by decide⟩ = bCols.getD 43 [] := by decide +kernel
private theorem bCol44_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨44, by decide⟩ = bCols.getD 44 [] := by decide +kernel
theorem inverse_ok : inverse * reduceMat 1009 (pivotBlock rowMatrix pivot) = 1 := by
  change matrixOfRows (p := 1009) (R := 45) invRows * reduceMat 1009 (pivotBlock rowMatrix pivot) = 1
  have hbOK := rowsOK_spec (p := 1009) (rowsLen := 45) (colsLen := 45) bCols_ok
  have hb : reduceMat 1009 (pivotBlock rowMatrix pivot) = matrixOfCols (p := 1009) (R := 45) bCols := by
    apply eq_matrixOfCols (p := 1009) (R := 45) _ bCols hbOK.1 hbOK.2.1 hbOK.2.2
    intro j
    fin_cases j
    · exact bCol0_ok
    · exact bCol1_ok
    · exact bCol2_ok
    · exact bCol3_ok
    · exact bCol4_ok
    · exact bCol5_ok
    · exact bCol6_ok
    · exact bCol7_ok
    · exact bCol8_ok
    · exact bCol9_ok
    · exact bCol10_ok
    · exact bCol11_ok
    · exact bCol12_ok
    · exact bCol13_ok
    · exact bCol14_ok
    · exact bCol15_ok
    · exact bCol16_ok
    · exact bCol17_ok
    · exact bCol18_ok
    · exact bCol19_ok
    · exact bCol20_ok
    · exact bCol21_ok
    · exact bCol22_ok
    · exact bCol23_ok
    · exact bCol24_ok
    · exact bCol25_ok
    · exact bCol26_ok
    · exact bCol27_ok
    · exact bCol28_ok
    · exact bCol29_ok
    · exact bCol30_ok
    · exact bCol31_ok
    · exact bCol32_ok
    · exact bCol33_ok
    · exact bCol34_ok
    · exact bCol35_ok
    · exact bCol36_ok
    · exact bCol37_ok
    · exact bCol38_ok
    · exact bCol39_ok
    · exact bCol40_ok
    · exact bCol41_ok
    · exact bCol42_ok
    · exact bCol43_ok
    · exact bCol44_ok
  rw [hb]
  have hinOK := rowsOK_spec (p := 1009) (rowsLen := 45) (colsLen := 45) invRows_ok
  have hchk : ∀ i : Fin 45, checkCols 1009 i.val (invRows.getD i.val []) 0 bCols = true := by
    intro i
    fin_cases i
    · exact invRowCheck0
    · exact invRowCheck1
    · exact invRowCheck2
    · exact invRowCheck3
    · exact invRowCheck4
    · exact invRowCheck5
    · exact invRowCheck6
    · exact invRowCheck7
    · exact invRowCheck8
    · exact invRowCheck9
    · exact invRowCheck10
    · exact invRowCheck11
    · exact invRowCheck12
    · exact invRowCheck13
    · exact invRowCheck14
    · exact invRowCheck15
    · exact invRowCheck16
    · exact invRowCheck17
    · exact invRowCheck18
    · exact invRowCheck19
    · exact invRowCheck20
    · exact invRowCheck21
    · exact invRowCheck22
    · exact invRowCheck23
    · exact invRowCheck24
    · exact invRowCheck25
    · exact invRowCheck26
    · exact invRowCheck27
    · exact invRowCheck28
    · exact invRowCheck29
    · exact invRowCheck30
    · exact invRowCheck31
    · exact invRowCheck32
    · exact invRowCheck33
    · exact invRowCheck34
    · exact invRowCheck35
    · exact invRowCheck36
    · exact invRowCheck37
    · exact invRowCheck38
    · exact invRowCheck39
    · exact invRowCheck40
    · exact invRowCheck41
    · exact invRowCheck42
    · exact invRowCheck43
    · exact invRowCheck44
  exact inverse_of_checks (p := 1009) (R := 45) (by decide) invRows bCols
    hinOK.1 hinOK.2.1 hinOK.2.2 hbOK.1 hbOK.2.1 hbOK.2.2 hchk


def uRowsMod : List (List ℕ) := [
  [1,1,1,1,1,1,1,0,0,0,654,654,654,654,654,654,654,0,0,0,909,909,909,909,909,909,0,0,185,185,185,185,185,185,0,0,919,919,919,919,919,0,671,671,671,671,671,0],
  [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,299,299,299,299,299,299,0,0,709,709,709,709,709,709,0,0,740,740,740,740,740,0,559,559,559,559,559,0],
  [1,1,1,1,1,1,1,0,0,0,299,299,299,299,299,299,299,0,0,0,609,609,609,609,609,609,0,0,471,471,471,471,471,471,0,0,578,578,578,578,578,0,283,283,283,283,283,0],
  [1,1,1,1,1,1,1,4,4,4,682,682,682,682,682,682,682,710,710,710,984,984,984,984,984,984,909,909,103,103,103,103,103,103,412,412,625,625,625,625,625,482,452,452,452,452,452,799],
  [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,4,4,4,355,355,355,355,355,355,411,411,934,934,934,934,934,934,709,709,412,412,412,412,412,639,98,98,98,98,98,392],
  [1,1,1,1,1,1,1,4,4,4,355,355,355,355,355,355,355,411,411,411,909,909,909,909,909,909,609,609,824,824,824,824,824,824,269,269,919,919,919,919,919,649,338,338,338,338,338,343],
  [0,0,0,0,0,0,0,4,4,4,0,0,0,0,0,0,0,710,710,710,0,0,0,0,0,0,909,909,0,0,0,0,0,0,412,412,0,0,0,0,0,482,0,0,0,0,0,799],
  [1,3,5,7,9,11,13,0,0,0,0,299,598,897,187,486,785,0,0,0,909,709,509,309,109,918,0,0,0,370,740,101,471,841,0,0,919,739,559,379,199,0,0,333,666,999,323,0],
  [1,3,5,7,9,11,13,4,12,20,0,355,710,56,411,766,112,0,411,822,984,934,884,834,784,734,909,709,0,206,412,618,824,21,0,824,625,866,98,339,580,482,0,904,799,694,589,0],
  [3,27,243,169,512,572,103,0,0,0,28,252,250,232,70,630,625,0,0,0,334,988,820,317,835,452,0,0,763,813,254,268,394,519,0,0,525,689,147,314,808,0,864,713,363,240,142,0],
  [0,0,0,0,0,0,0,0,0,0,1,9,81,729,507,527,707,0,0,0,168,503,491,383,420,753,0,0,334,988,820,317,835,452,0,0,75,675,21,189,692,0,875,812,245,187,674,0],
  [3,27,243,169,512,572,103,0,0,0,56,504,500,464,140,251,241,0,0,0,327,925,253,259,313,799,0,0,50,450,14,126,125,116,0,0,328,934,334,988,820,0,405,618,517,617,508,0],
  [3,27,243,169,512,572,103,12,108,972,995,883,884,893,974,694,192,953,505,509,588,247,205,836,461,113,334,988,283,529,725,471,203,818,123,98,222,989,829,398,555,888,982,766,840,497,437,901],
  [0,0,0,0,0,0,0,0,0,0,1,9,81,729,507,527,707,4,36,324,925,253,259,313,799,128,673,3,588,247,205,836,461,113,334,988,369,294,628,607,418,467,370,303,709,327,925,471],
  [3,27,243,169,512,572,103,12,108,972,981,757,759,777,939,379,384,897,1,9,334,988,820,317,835,452,327,925,246,196,755,741,615,490,984,784,525,689,147,314,808,82,145,296,646,769,867,580],
  [0,0,0,0,0,0,0,12,108,972,0,0,0,0,0,0,0,953,505,509,0,0,0,0,0,0,334,988,0,0,0,0,0,0,123,98,0,0,0,0,0,888,0,0,0,0,0,901],
  [1,27,405,58,527,752,110,0,0,0,0,168,1006,464,523,82,482,0,0,0,784,988,694,67,487,312,0,0,0,542,675,536,378,721,0,0,175,689,245,60,406,0,0,139,484,480,715,0],
  [1,27,405,58,527,752,110,4,108,611,0,925,506,777,243,968,768,0,673,6,196,247,678,269,374,78,784,988,0,689,294,942,205,36,0,738,74,989,709,256,656,296,0,847,111,994,829,0],
  [5,125,98,432,710,597,799,0,0,0,271,721,872,611,140,473,726,0,0,0,938,243,21,525,8,200,0,0,995,659,331,203,30,750,0,0,201,989,509,617,290,0,1006,934,143,548,583,0],
  [0,0,0,0,0,0,0,0,0,0,1,25,625,490,142,523,967,0,0,0,692,147,648,56,391,694,0,0,361,953,618,315,812,120,0,0,729,63,566,24,600,0,201,989,509,617,290,0],
  [5,125,98,432,710,597,799,0,0,0,542,433,735,213,280,946,443,0,0,0,725,972,84,82,32,800,0,0,897,227,630,615,240,955,0,0,189,689,72,791,604,0,913,627,540,383,494,0],
  [5,125,98,432,710,597,799,20,500,392,369,144,573,199,939,268,646,467,576,274,739,313,762,888,2,50,938,243,254,296,337,353,753,663,7,175,454,251,221,480,901,807,410,160,973,109,707,631],
  [0,0,0,0,0,0,0,0,0,0,1,25,625,490,142,523,967,4,100,482,663,431,685,981,309,662,634,715,847,995,659,331,203,30,361,953,35,875,686,1006,934,140,454,251,221,480,901,807],
  [5,125,98,432,710,597,799,20,500,392,738,288,137,398,869,536,283,934,143,548,938,243,21,525,8,200,725,972,14,350,678,806,979,259,56,391,201,989,509,617,290,804,3,75,866,461,426,12],
  [0,0,0,0,0,0,0,20,500,392,0,0,0,0,0,0,0,467,576,274,0,0,0,0,0,0,938,243,0,0,0,0,0,0,7,175,0,0,0,0,0,807,0,0,0,0,0,631],
  [1,75,98,403,269,708,463,0,0,0,0,692,294,935,224,946,128,0,0,0,793,953,21,735,418,440,0,0,0,869,63,849,48,491,0,0,242,997,509,662,522,0,0,979,518,254,731,0],
  [1,75,98,403,269,708,463,4,300,392,0,663,862,37,897,536,945,0,634,421,955,995,762,436,609,110,793,953,0,522,875,20,1003,317,0,70,898,756,221,672,411,565,0,64,173,938,324,0],
  [7,343,663,199,670,542,324,0,0,0,934,361,536,30,461,391,997,0,0,0,24,167,111,394,135,561,0,0,896,517,108,247,1004,764,0,0,803,1005,813,486,607,0,45,187,82,991,127,0],
  [0,0,0,0,0,0,0,0,0,0,1,49,383,605,384,654,767,0,0,0,968,9,441,420,400,429,0,0,731,504,480,313,202,817,0,0,872,350,1006,862,869,0,1006,862,869,203,866,0],
  [7,343,663,199,670,542,324,0,0,0,859,722,63,60,922,782,985,0,0,0,96,668,444,567,540,226,0,0,105,100,864,967,969,58,0,0,740,945,900,713,631,0,431,939,606,433,28,0],
  [7,343,663,199,670,542,324,28,363,634,542,324,741,994,274,309,6,150,287,946,6,294,280,603,286,897,24,167,897,566,491,852,379,409,561,246,870,252,240,661,101,453,913,341,565,442,469,625],
  [0,0,0,0,0,0,0,0,0,0,1,49,383,605,384,654,767,4,196,523,525,500,284,799,809,290,82,991,435,126,120,835,555,961,731,504,900,713,631,649,522,573,189,180,748,328,937,756],
  [7,343,663,199,670,542,324,28,363,634,75,648,473,979,548,618,12,300,574,883,24,167,111,394,135,561,96,668,113,492,901,762,5,245,452,959,803,1005,813,486,607,185,964,822,927,18,882,829],
  [0,0,0,0,0,0,0,28,363,634,0,0,0,0,0,0,0,150,287,946,0,0,0,0,0,0,24,167,0,0,0,0,0,0,561,246,0,0,0,0,0,453,0,0,0,0,0,625],
  [1,147,906,199,429,131,890,0,0,0,0,968,18,314,671,991,556,0,0,0,580,504,800,394,606,305,0,0,0,436,350,500,715,659,0,0,403,719,869,486,348,0,0,630,191,417,1,0],
  [1,147,906,199,429,131,890,4,588,597,0,525,1000,852,169,9,731,0,82,973,145,126,200,603,656,833,580,504,0,450,713,442,289,296,0,791,845,108,748,661,274,353,0,674,467,523,536,0],
  [9,729,527,309,813,268,519,0,0,0,675,189,174,977,435,929,583,0,0,0,49,942,627,337,54,338,0,0,648,20,611,50,14,125,0,0,491,420,723,41,294,0,501,221,748,48,861,0],
  [0,0,0,0,0,0,0,0,0,0,1,81,507,707,763,254,394,0,0,0,42,375,105,433,767,578,0,0,689,314,209,785,18,449,0,0,121,720,807,791,504,0,497,906,738,247,836,0],
  [9,729,527,309,813,268,519,0,0,0,341,378,348,945,870,849,157,0,0,0,196,741,490,339,216,343,0,0,139,160,852,400,112,1000,0,0,793,666,469,656,668,0,897,9,729,527,309,0],
  [9,729,527,309,813,268,519,36,898,90,167,410,922,16,287,40,213,668,631,661,769,740,409,841,518,589,49,942,928,502,302,246,755,615,685,999,346,783,865,444,649,375,142,403,355,503,383,568],
  [0,0,0,0,0,0,0,0,0,0,1,81,507,707,763,254,394,4,324,10,988,317,452,288,121,720,925,259,929,583,809,953,509,869,689,314,111,919,782,784,946,444,977,435,929,583,809,881],
  [9,729,527,309,813,268,519,36,898,90,334,820,835,32,574,80,426,327,253,313,49,942,627,337,54,338,196,741,361,989,398,959,995,884,435,929,491,420,723,41,294,955,508,788,261,961,148,14],
  [0,0,0,0,0,0,0,36,898,90,0,0,0,0,0,0,0,668,631,661,0,0,0,0,0,0,49,942,0,0,0,0,0,0,685,999,0,0,0,0,0,375,0,0,0,0,0,568],
  [1,243,517,913,813,776,77,0,0,0,0,42,750,315,723,808,441,0,0,0,566,314,12,150,54,301,0,0,0,565,720,706,573,251,0,0,503,140,738,144,294,0,0,946,893,32,429,0],
  [1,243,517,913,813,776,77,4,972,50,0,988,634,347,143,605,284,0,925,518,646,583,3,542,518,832,566,314,0,560,919,164,559,347,0,222,599,261,929,9,649,378,0,538,382,1008,901,0]
]
private theorem uRowsOK : rowsOK 1009 45 48 uRowsMod = true := by decide +kernel
private theorem uRow0_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨0, by decide⟩ = uRowsMod.getD 0 [] := by decide +kernel
private theorem uRow1_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨1, by decide⟩ = uRowsMod.getD 1 [] := by decide +kernel
private theorem uRow2_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨2, by decide⟩ = uRowsMod.getD 2 [] := by decide +kernel
private theorem uRow3_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨3, by decide⟩ = uRowsMod.getD 3 [] := by decide +kernel
private theorem uRow4_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨4, by decide⟩ = uRowsMod.getD 4 [] := by decide +kernel
private theorem uRow5_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨5, by decide⟩ = uRowsMod.getD 5 [] := by decide +kernel
private theorem uRow6_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨6, by decide⟩ = uRowsMod.getD 6 [] := by decide +kernel
private theorem uRow7_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨7, by decide⟩ = uRowsMod.getD 7 [] := by decide +kernel
private theorem uRow8_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨8, by decide⟩ = uRowsMod.getD 8 [] := by decide +kernel
private theorem uRow9_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨9, by decide⟩ = uRowsMod.getD 9 [] := by decide +kernel
private theorem uRow10_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨10, by decide⟩ = uRowsMod.getD 10 [] := by decide +kernel
private theorem uRow11_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨11, by decide⟩ = uRowsMod.getD 11 [] := by decide +kernel
private theorem uRow12_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨12, by decide⟩ = uRowsMod.getD 12 [] := by decide +kernel
private theorem uRow13_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨13, by decide⟩ = uRowsMod.getD 13 [] := by decide +kernel
private theorem uRow14_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨14, by decide⟩ = uRowsMod.getD 14 [] := by decide +kernel
private theorem uRow15_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨15, by decide⟩ = uRowsMod.getD 15 [] := by decide +kernel
private theorem uRow16_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨16, by decide⟩ = uRowsMod.getD 16 [] := by decide +kernel
private theorem uRow17_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨17, by decide⟩ = uRowsMod.getD 17 [] := by decide +kernel
private theorem uRow18_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨18, by decide⟩ = uRowsMod.getD 18 [] := by decide +kernel
private theorem uRow19_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨19, by decide⟩ = uRowsMod.getD 19 [] := by decide +kernel
private theorem uRow20_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨20, by decide⟩ = uRowsMod.getD 20 [] := by decide +kernel
private theorem uRow21_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨21, by decide⟩ = uRowsMod.getD 21 [] := by decide +kernel
private theorem uRow22_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨22, by decide⟩ = uRowsMod.getD 22 [] := by decide +kernel
private theorem uRow23_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨23, by decide⟩ = uRowsMod.getD 23 [] := by decide +kernel
private theorem uRow24_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨24, by decide⟩ = uRowsMod.getD 24 [] := by decide +kernel
private theorem uRow25_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨25, by decide⟩ = uRowsMod.getD 25 [] := by decide +kernel
private theorem uRow26_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨26, by decide⟩ = uRowsMod.getD 26 [] := by decide +kernel
private theorem uRow27_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨27, by decide⟩ = uRowsMod.getD 27 [] := by decide +kernel
private theorem uRow28_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨28, by decide⟩ = uRowsMod.getD 28 [] := by decide +kernel
private theorem uRow29_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨29, by decide⟩ = uRowsMod.getD 29 [] := by decide +kernel
private theorem uRow30_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨30, by decide⟩ = uRowsMod.getD 30 [] := by decide +kernel
private theorem uRow31_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨31, by decide⟩ = uRowsMod.getD 31 [] := by decide +kernel
private theorem uRow32_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨32, by decide⟩ = uRowsMod.getD 32 [] := by decide +kernel
private theorem uRow33_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨33, by decide⟩ = uRowsMod.getD 33 [] := by decide +kernel
private theorem uRow34_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨34, by decide⟩ = uRowsMod.getD 34 [] := by decide +kernel
private theorem uRow35_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨35, by decide⟩ = uRowsMod.getD 35 [] := by decide +kernel
private theorem uRow36_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨36, by decide⟩ = uRowsMod.getD 36 [] := by decide +kernel
private theorem uRow37_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨37, by decide⟩ = uRowsMod.getD 37 [] := by decide +kernel
private theorem uRow38_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨38, by decide⟩ = uRowsMod.getD 38 [] := by decide +kernel
private theorem uRow39_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨39, by decide⟩ = uRowsMod.getD 39 [] := by decide +kernel
private theorem uRow40_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨40, by decide⟩ = uRowsMod.getD 40 [] := by decide +kernel
private theorem uRow41_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨41, by decide⟩ = uRowsMod.getD 41 [] := by decide +kernel
private theorem uRow42_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨42, by decide⟩ = uRowsMod.getD 42 [] := by decide +kernel
private theorem uRow43_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨43, by decide⟩ = uRowsMod.getD 43 [] := by decide +kernel
private theorem uRow44_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨44, by decide⟩ = uRowsMod.getD 44 [] := by decide +kernel
theorem rowMatrix_eq : reduceMat 1009 rowMatrix = matrixOfRowsRect (p := 1009) (R := 45) (N := 48) uRowsMod := by
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 45) (colsLen := 48) uRowsOK
  apply eq_matrixOfRowsRect (p := 1009) (R := 45) (N := 48) _ uRowsMod hOK.1 hOK.2.1 hOK.2.2
  intro i
  fin_cases i
  · exact uRow0_ok
  · exact uRow1_ok
  · exact uRow2_ok
  · exact uRow3_ok
  · exact uRow4_ok
  · exact uRow5_ok
  · exact uRow6_ok
  · exact uRow7_ok
  · exact uRow8_ok
  · exact uRow9_ok
  · exact uRow10_ok
  · exact uRow11_ok
  · exact uRow12_ok
  · exact uRow13_ok
  · exact uRow14_ok
  · exact uRow15_ok
  · exact uRow16_ok
  · exact uRow17_ok
  · exact uRow18_ok
  · exact uRow19_ok
  · exact uRow20_ok
  · exact uRow21_ok
  · exact uRow22_ok
  · exact uRow23_ok
  · exact uRow24_ok
  · exact uRow25_ok
  · exact uRow26_ok
  · exact uRow27_ok
  · exact uRow28_ok
  · exact uRow29_ok
  · exact uRow30_ok
  · exact uRow31_ok
  · exact uRow32_ok
  · exact uRow33_ok
  · exact uRow34_ok
  · exact uRow35_ok
  · exact uRow36_ok
  · exact uRow37_ok
  · exact uRow38_ok
  · exact uRow39_ok
  · exact uRow40_ok
  · exact uRow41_ok
  · exact uRow42_ok
  · exact uRow43_ok
  · exact uRow44_ok
def kernel0 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (516:ZMod 1009)
    else
      (if i.val < 2 then
      (592:ZMod 1009)
    else
      (776:ZMod 1009)))
    else
      (if i.val < 4 then
      (891:ZMod 1009)
    else
      (if i.val < 5 then
      (366:ZMod 1009)
    else
      (198:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (20:ZMod 1009)
    else
      (if i.val < 8 then
      (384:ZMod 1009)
    else
      (625:ZMod 1009)))
    else
      (if i.val < 10 then
      (513:ZMod 1009)
    else
      (if i.val < 11 then
      (379:ZMod 1009)
    else
      (503:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (852:ZMod 1009)
    else
      (if i.val < 14 then
      (246:ZMod 1009)
    else
      (200:ZMod 1009)))
    else
      (if i.val < 16 then
      (241:ZMod 1009)
    else
      (if i.val < 17 then
      (278:ZMod 1009)
    else
      (486:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (394:ZMod 1009)
    else
      (if i.val < 20 then
      (970:ZMod 1009)
    else
      (32:ZMod 1009)))
    else
      (if i.val < 22 then
      (354:ZMod 1009)
    else
      (if i.val < 23 then
      (336:ZMod 1009)
    else
      (951:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (904:ZMod 1009)
    else
      (if i.val < 26 then
      (932:ZMod 1009)
    else
      (834:ZMod 1009)))
    else
      (if i.val < 28 then
      (898:ZMod 1009)
    else
      (if i.val < 29 then
      (682:ZMod 1009)
    else
      (220:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (878:ZMod 1009)
    else
      (if i.val < 32 then
      (144:ZMod 1009)
    else
      (941:ZMod 1009)))
    else
      (if i.val < 34 then
      (399:ZMod 1009)
    else
      (if i.val < 35 then
      (810:ZMod 1009)
    else
      (172:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (166:ZMod 1009)
    else
      (if i.val < 38 then
      (845:ZMod 1009)
    else
      (658:ZMod 1009)))
    else
      (if i.val < 40 then
      (996:ZMod 1009)
    else
      (if i.val < 41 then
      (663:ZMod 1009)
    else
      (634:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (71:ZMod 1009)
    else
      (if i.val < 44 then
      (335:ZMod 1009)
    else
      (541:ZMod 1009)))
    else
      (if i.val < 46 then
      (1:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals0 : List ℕ := [516,592,776,891,366,198,20,384,625,513,379,503,852,246,200,241,278,486,394,970,32,354,336,951,904,932,834,898,682,220,878,144,941,399,810,172,166,845,658,996,663,634,71,335,541,1,0,0]
private theorem kerVals0_eq : List.ofFn (fun k : Fin 48 => (kernel0 k).val) = kerVals0 := by decide +kernel
private theorem k0row0 : dotZ (uRowsMod.getD 0 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row1 : dotZ (uRowsMod.getD 1 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row2 : dotZ (uRowsMod.getD 2 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row3 : dotZ (uRowsMod.getD 3 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row4 : dotZ (uRowsMod.getD 4 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row5 : dotZ (uRowsMod.getD 5 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row6 : dotZ (uRowsMod.getD 6 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row7 : dotZ (uRowsMod.getD 7 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row8 : dotZ (uRowsMod.getD 8 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row9 : dotZ (uRowsMod.getD 9 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row10 : dotZ (uRowsMod.getD 10 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row11 : dotZ (uRowsMod.getD 11 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row12 : dotZ (uRowsMod.getD 12 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row13 : dotZ (uRowsMod.getD 13 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row14 : dotZ (uRowsMod.getD 14 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row15 : dotZ (uRowsMod.getD 15 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row16 : dotZ (uRowsMod.getD 16 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row17 : dotZ (uRowsMod.getD 17 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row18 : dotZ (uRowsMod.getD 18 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row19 : dotZ (uRowsMod.getD 19 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row20 : dotZ (uRowsMod.getD 20 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row21 : dotZ (uRowsMod.getD 21 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row22 : dotZ (uRowsMod.getD 22 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row23 : dotZ (uRowsMod.getD 23 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row24 : dotZ (uRowsMod.getD 24 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row25 : dotZ (uRowsMod.getD 25 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row26 : dotZ (uRowsMod.getD 26 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row27 : dotZ (uRowsMod.getD 27 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row28 : dotZ (uRowsMod.getD 28 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row29 : dotZ (uRowsMod.getD 29 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row30 : dotZ (uRowsMod.getD 30 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row31 : dotZ (uRowsMod.getD 31 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row32 : dotZ (uRowsMod.getD 32 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row33 : dotZ (uRowsMod.getD 33 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row34 : dotZ (uRowsMod.getD 34 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row35 : dotZ (uRowsMod.getD 35 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row36 : dotZ (uRowsMod.getD 36 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row37 : dotZ (uRowsMod.getD 37 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row38 : dotZ (uRowsMod.getD 38 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row39 : dotZ (uRowsMod.getD 39 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row40 : dotZ (uRowsMod.getD 40 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row41 : dotZ (uRowsMod.getD 41 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row42 : dotZ (uRowsMod.getD 42 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row43 : dotZ (uRowsMod.getD 43 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row44 : dotZ (uRowsMod.getD 44 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 45) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 45) (N := 48) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
def kernel1 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (694:ZMod 1009)
    else
      (if i.val < 2 then
      (197:ZMod 1009)
    else
      (265:ZMod 1009)))
    else
      (if i.val < 4 then
      (996:ZMod 1009)
    else
      (if i.val < 5 then
      (600:ZMod 1009)
    else
      (589:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (853:ZMod 1009)
    else
      (if i.val < 8 then
      (335:ZMod 1009)
    else
      (514:ZMod 1009)))
    else
      (if i.val < 10 then
      (477:ZMod 1009)
    else
      (if i.val < 11 then
      (114:ZMod 1009)
    else
      (332:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (177:ZMod 1009)
    else
      (if i.val < 14 then
      (988:ZMod 1009)
    else
      (203:ZMod 1009)))
    else
      (if i.val < 16 then
      (355:ZMod 1009)
    else
      (if i.val < 17 then
      (367:ZMod 1009)
    else
      (418:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (201:ZMod 1009)
    else
      (if i.val < 20 then
      (855:ZMod 1009)
    else
      (265:ZMod 1009)))
    else
      (if i.val < 22 then
      (978:ZMod 1009)
    else
      (if i.val < 23 then
      (347:ZMod 1009)
    else
      (994:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (484:ZMod 1009)
    else
      (if i.val < 26 then
      (89:ZMod 1009)
    else
      (898:ZMod 1009)))
    else
      (if i.val < 28 then
      (882:ZMod 1009)
    else
      (if i.val < 29 then
      (355:ZMod 1009)
    else
      (771:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (64:ZMod 1009)
    else
      (if i.val < 32 then
      (581:ZMod 1009)
    else
      (179:ZMod 1009)))
    else
      (if i.val < 34 then
      (821:ZMod 1009)
    else
      (if i.val < 35 then
      (535:ZMod 1009)
    else
      (625:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (596:ZMod 1009)
    else
      (if i.val < 38 then
      (805:ZMod 1009)
    else
      (980:ZMod 1009)))
    else
      (if i.val < 40 then
      (276:ZMod 1009)
    else
      (if i.val < 41 then
      (698:ZMod 1009)
    else
      (951:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (656:ZMod 1009)
    else
      (if i.val < 44 then
      (383:ZMod 1009)
    else
      (67:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals1 : List ℕ := [694,197,265,996,600,589,853,335,514,477,114,332,177,988,203,355,367,418,201,855,265,978,347,994,484,89,898,882,355,771,64,581,179,821,535,625,596,805,980,276,698,951,656,383,67,0,1,0]
private theorem kerVals1_eq : List.ofFn (fun k : Fin 48 => (kernel1 k).val) = kerVals1 := by decide +kernel
private theorem k1row0 : dotZ (uRowsMod.getD 0 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row1 : dotZ (uRowsMod.getD 1 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row2 : dotZ (uRowsMod.getD 2 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row3 : dotZ (uRowsMod.getD 3 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row4 : dotZ (uRowsMod.getD 4 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row5 : dotZ (uRowsMod.getD 5 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row6 : dotZ (uRowsMod.getD 6 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row7 : dotZ (uRowsMod.getD 7 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row8 : dotZ (uRowsMod.getD 8 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row9 : dotZ (uRowsMod.getD 9 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row10 : dotZ (uRowsMod.getD 10 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row11 : dotZ (uRowsMod.getD 11 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row12 : dotZ (uRowsMod.getD 12 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row13 : dotZ (uRowsMod.getD 13 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row14 : dotZ (uRowsMod.getD 14 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row15 : dotZ (uRowsMod.getD 15 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row16 : dotZ (uRowsMod.getD 16 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row17 : dotZ (uRowsMod.getD 17 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row18 : dotZ (uRowsMod.getD 18 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row19 : dotZ (uRowsMod.getD 19 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row20 : dotZ (uRowsMod.getD 20 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row21 : dotZ (uRowsMod.getD 21 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row22 : dotZ (uRowsMod.getD 22 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row23 : dotZ (uRowsMod.getD 23 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row24 : dotZ (uRowsMod.getD 24 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row25 : dotZ (uRowsMod.getD 25 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row26 : dotZ (uRowsMod.getD 26 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row27 : dotZ (uRowsMod.getD 27 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row28 : dotZ (uRowsMod.getD 28 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row29 : dotZ (uRowsMod.getD 29 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row30 : dotZ (uRowsMod.getD 30 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row31 : dotZ (uRowsMod.getD 31 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row32 : dotZ (uRowsMod.getD 32 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row33 : dotZ (uRowsMod.getD 33 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row34 : dotZ (uRowsMod.getD 34 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row35 : dotZ (uRowsMod.getD 35 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row36 : dotZ (uRowsMod.getD 36 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row37 : dotZ (uRowsMod.getD 37 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row38 : dotZ (uRowsMod.getD 38 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row39 : dotZ (uRowsMod.getD 39 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row40 : dotZ (uRowsMod.getD 40 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row41 : dotZ (uRowsMod.getD 41 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row42 : dotZ (uRowsMod.getD 42 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row43 : dotZ (uRowsMod.getD 43 []) kerVals1 % 1009 = 0 := by decide +kernel
private theorem k1row44 : dotZ (uRowsMod.getD 44 []) kerVals1 % 1009 = 0 := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 45) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 45) (N := 48) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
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
def kernel2 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (710:ZMod 1009)
    else
      (if i.val < 2 then
      (636:ZMod 1009)
    else
      (42:ZMod 1009)))
    else
      (if i.val < 4 then
      (685:ZMod 1009)
    else
      (if i.val < 5 then
      (13:ZMod 1009)
    else
      (53:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (530:ZMod 1009)
    else
      (if i.val < 8 then
      (198:ZMod 1009)
    else
      (975:ZMod 1009)))
    else
      (if i.val < 10 then
      (893:ZMod 1009)
    else
      (if i.val < 11 then
      (213:ZMod 1009)
    else
      (758:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (706:ZMod 1009)
    else
      (if i.val < 14 then
      (763:ZMod 1009)
    else
      (822:ZMod 1009)))
    else
      (if i.val < 16 then
      (381:ZMod 1009)
    else
      (if i.val < 17 then
      (244:ZMod 1009)
    else
      (647:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (703:ZMod 1009)
    else
      (if i.val < 20 then
      (830:ZMod 1009)
    else
      (444:ZMod 1009)))
    else
      (if i.val < 22 then
      (783:ZMod 1009)
    else
      (if i.val < 23 then
      (1005:ZMod 1009)
    else
      (81:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (352:ZMod 1009)
    else
      (if i.val < 26 then
      (857:ZMod 1009)
    else
      (859:ZMod 1009)))
    else
      (if i.val < 28 then
      (552:ZMod 1009)
    else
      (if i.val < 29 then
      (581:ZMod 1009)
    else
      (434:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (133:ZMod 1009)
    else
      (if i.val < 32 then
      (633:ZMod 1009)
    else
      (429:ZMod 1009)))
    else
      (if i.val < 34 then
      (59:ZMod 1009)
    else
      (if i.val < 35 then
      (174:ZMod 1009)
    else
      (841:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (582:ZMod 1009)
    else
      (if i.val < 38 then
      (492:ZMod 1009)
    else
      (448:ZMod 1009)))
    else
      (if i.val < 40 then
      (513:ZMod 1009)
    else
      (if i.val < 41 then
      (799:ZMod 1009)
    else
      (811:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (13:ZMod 1009)
    else
      (if i.val < 44 then
      (205:ZMod 1009)
    else
      (738:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))))))
def kerVals2 : List ℕ := [710,636,42,685,13,53,530,198,975,893,213,758,706,763,822,381,244,647,703,830,444,783,1005,81,352,857,859,552,581,434,133,633,429,59,174,841,582,492,448,513,799,811,13,205,738,0,0,1]
private theorem kerVals2_eq : List.ofFn (fun k : Fin 48 => (kernel2 k).val) = kerVals2 := by decide +kernel
private theorem k2row0 : dotZ (uRowsMod.getD 0 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row1 : dotZ (uRowsMod.getD 1 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row2 : dotZ (uRowsMod.getD 2 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row3 : dotZ (uRowsMod.getD 3 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row4 : dotZ (uRowsMod.getD 4 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row5 : dotZ (uRowsMod.getD 5 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row6 : dotZ (uRowsMod.getD 6 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row7 : dotZ (uRowsMod.getD 7 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row8 : dotZ (uRowsMod.getD 8 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row9 : dotZ (uRowsMod.getD 9 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row10 : dotZ (uRowsMod.getD 10 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row11 : dotZ (uRowsMod.getD 11 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row12 : dotZ (uRowsMod.getD 12 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row13 : dotZ (uRowsMod.getD 13 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row14 : dotZ (uRowsMod.getD 14 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row15 : dotZ (uRowsMod.getD 15 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row16 : dotZ (uRowsMod.getD 16 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row17 : dotZ (uRowsMod.getD 17 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row18 : dotZ (uRowsMod.getD 18 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row19 : dotZ (uRowsMod.getD 19 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row20 : dotZ (uRowsMod.getD 20 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row21 : dotZ (uRowsMod.getD 21 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row22 : dotZ (uRowsMod.getD 22 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row23 : dotZ (uRowsMod.getD 23 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row24 : dotZ (uRowsMod.getD 24 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row25 : dotZ (uRowsMod.getD 25 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row26 : dotZ (uRowsMod.getD 26 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row27 : dotZ (uRowsMod.getD 27 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row28 : dotZ (uRowsMod.getD 28 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row29 : dotZ (uRowsMod.getD 29 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row30 : dotZ (uRowsMod.getD 30 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row31 : dotZ (uRowsMod.getD 31 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row32 : dotZ (uRowsMod.getD 32 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row33 : dotZ (uRowsMod.getD 33 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row34 : dotZ (uRowsMod.getD 34 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row35 : dotZ (uRowsMod.getD 35 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row36 : dotZ (uRowsMod.getD 36 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row37 : dotZ (uRowsMod.getD 37 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row38 : dotZ (uRowsMod.getD 38 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row39 : dotZ (uRowsMod.getD 39 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row40 : dotZ (uRowsMod.getD 40 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row41 : dotZ (uRowsMod.getD 41 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row42 : dotZ (uRowsMod.getD 42 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row43 : dotZ (uRowsMod.getD 43 []) kerVals2 % 1009 = 0 := by decide +kernel
private theorem k2row44 : dotZ (uRowsMod.getD 44 []) kerVals2 % 1009 = 0 := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 45) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 45) (N := 48) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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


def system : MonomialSystem 10 3 4 1009 where
  n := 5
  N := 48
  R := 45
  free := 3
  A := 2
  B := 1
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := det_nonzero_of_mod_inverse 1009 (pivotBlock rowMatrix pivot) inverse inverse_ok
  W := 13
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 48) :=
  topIndices Finset.univ 10 3 4 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 13
theorem top_ok : topColumns=({6,9,16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48)) := by decide +kernel

def termVec0 (a b : ZMod 1009) : Fin 48 → ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (if i.val < 5 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (20:ZMod 1009)*a^10*b^2
    else
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (513:ZMod 1009)*a^12*b^0
    else
      (if i.val < 11 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (0:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (103:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (853:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (786:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (242:ZMod 1009)*a^8*b^4
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (311:ZMod 1009)*a^4*b^8
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (918:ZMod 1009)*a^6*b^6))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (if i.val < 41 then
      (216:ZMod 1009)*a^2*b^10
    else
      (864:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (0:ZMod 1009)
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  20*a^10*b^2+513*a^12*b^0+103*a^8*b^4+853*a^10*b^2+786*a^6*b^6+242*a^8*b^4+311*a^4*b^8+918*a^6*b^6+216*a^2*b^10+864*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({6,9,16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (20:ZMod 1009)*4^0*a^10*b^2=(20:ZMod 1009)*a^10*b^2
      rw [show (20:ZMod 1009)*4^0=20 by decide]
    · change (513:ZMod 1009)*4^0*a^12*b^0=(513:ZMod 1009)*a^12*b^0
      rw [show (513:ZMod 1009)*4^0=513 by decide]
    · change (278:ZMod 1009)*4^1*a^8*b^4=(103:ZMod 1009)*a^8*b^4
      rw [show (278:ZMod 1009)*4^1=103 by decide]
    · change (970:ZMod 1009)*4^1*a^10*b^2=(853:ZMod 1009)*a^10*b^2
      rw [show (970:ZMod 1009)*4^1=853 by decide]
    · change (932:ZMod 1009)*4^2*a^6*b^6=(786:ZMod 1009)*a^6*b^6
      rw [show (932:ZMod 1009)*4^2=786 by decide]
    · change (898:ZMod 1009)*4^2*a^8*b^4=(242:ZMod 1009)*a^8*b^4
      rw [show (898:ZMod 1009)*4^2=242 by decide]
    · change (399:ZMod 1009)*4^3*a^4*b^8=(311:ZMod 1009)*a^4*b^8
      rw [show (399:ZMod 1009)*4^3=311 by decide]
    · change (172:ZMod 1009)*4^3*a^6*b^6=(918:ZMod 1009)*a^6*b^6
      rw [show (172:ZMod 1009)*4^3=918 by decide]
    · change (663:ZMod 1009)*4^4*a^2*b^10=(216:ZMod 1009)*a^2*b^10
      rw [show (663:ZMod 1009)*4^4=216 by decide]
    · change (634:ZMod 1009)*4^4*a^4*b^8=(864:ZMod 1009)*a^4*b^8
      rw [show (634:ZMod 1009)*4^4=864 by decide]
    · change (0:ZMod 1009)*4^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*4^5=0 by decide]
    · change (0:ZMod 1009)*4^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*4^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (6:Fin 48)∉({9,16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (9:Fin 48)∉({16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (16:Fin 48)∉({19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (19:Fin 48)∉({25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (25:Fin 48)∉({27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (27:Fin 48)∉({33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (33:Fin 48)∉({35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (35:Fin 48)∉({40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (40:Fin 48)∉({41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (41:Fin 48)∉({46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (46:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec0 a b 6=(20:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 9=(513:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 16=(103:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 19=(853:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 25=(786:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 27=(242:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 33=(311:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 35=(918:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 40=(216:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 41=(864:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 46=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 47=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

def termVec1 (a b : ZMod 1009) : Fin 48 → ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (if i.val < 5 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (853:ZMod 1009)*a^10*b^2
    else
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (477:ZMod 1009)*a^12*b^0
    else
      (if i.val < 11 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (0:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (459:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (393:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (415:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (995:ZMod 1009)*a^8*b^4
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (76:ZMod 1009)*a^4*b^8
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (649:ZMod 1009)*a^6*b^6))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (if i.val < 41 then
      (95:ZMod 1009)*a^2*b^10
    else
      (287:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (0:ZMod 1009)
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (15:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  853*a^10*b^2+477*a^12*b^0+459*a^8*b^4+393*a^10*b^2+415*a^6*b^6+995*a^8*b^4+76*a^4*b^8+649*a^6*b^6+95*a^2*b^10+287*a^4*b^8+15*a^0*b^12
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({6,9,16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (853:ZMod 1009)*4^0*a^10*b^2=(853:ZMod 1009)*a^10*b^2
      rw [show (853:ZMod 1009)*4^0=853 by decide]
    · change (477:ZMod 1009)*4^0*a^12*b^0=(477:ZMod 1009)*a^12*b^0
      rw [show (477:ZMod 1009)*4^0=477 by decide]
    · change (367:ZMod 1009)*4^1*a^8*b^4=(459:ZMod 1009)*a^8*b^4
      rw [show (367:ZMod 1009)*4^1=459 by decide]
    · change (855:ZMod 1009)*4^1*a^10*b^2=(393:ZMod 1009)*a^10*b^2
      rw [show (855:ZMod 1009)*4^1=393 by decide]
    · change (89:ZMod 1009)*4^2*a^6*b^6=(415:ZMod 1009)*a^6*b^6
      rw [show (89:ZMod 1009)*4^2=415 by decide]
    · change (882:ZMod 1009)*4^2*a^8*b^4=(995:ZMod 1009)*a^8*b^4
      rw [show (882:ZMod 1009)*4^2=995 by decide]
    · change (821:ZMod 1009)*4^3*a^4*b^8=(76:ZMod 1009)*a^4*b^8
      rw [show (821:ZMod 1009)*4^3=76 by decide]
    · change (625:ZMod 1009)*4^3*a^6*b^6=(649:ZMod 1009)*a^6*b^6
      rw [show (625:ZMod 1009)*4^3=649 by decide]
    · change (698:ZMod 1009)*4^4*a^2*b^10=(95:ZMod 1009)*a^2*b^10
      rw [show (698:ZMod 1009)*4^4=95 by decide]
    · change (951:ZMod 1009)*4^4*a^4*b^8=(287:ZMod 1009)*a^4*b^8
      rw [show (951:ZMod 1009)*4^4=287 by decide]
    · change (1:ZMod 1009)*4^5*a^0*b^12=(15:ZMod 1009)*a^0*b^12
      rw [show (1:ZMod 1009)*4^5=15 by decide]
    · change (0:ZMod 1009)*4^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*4^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (6:Fin 48)∉({9,16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (9:Fin 48)∉({16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (16:Fin 48)∉({19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (19:Fin 48)∉({25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (25:Fin 48)∉({27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (27:Fin 48)∉({33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (33:Fin 48)∉({35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (35:Fin 48)∉({40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (40:Fin 48)∉({41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (41:Fin 48)∉({46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (46:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec1 a b 6=(853:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 9=(477:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 16=(459:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 19=(393:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 25=(415:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 27=(995:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 33=(76:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 35=(649:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 40=(95:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 41=(287:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 46=(15:ZMod 1009)*a^0*b^12 from rfl,
      show termVec1 a b 47=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly1
    ring

def termVec2 (a b : ZMod 1009) : Fin 48 → ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (if i.val < 5 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (530:ZMod 1009)*a^10*b^2
    else
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (893:ZMod 1009)*a^12*b^0
    else
      (if i.val < 11 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (0:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (976:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (293:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (595:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (760:ZMod 1009)*a^8*b^4
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (749:ZMod 1009)*a^4*b^8
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (347:ZMod 1009)*a^6*b^6))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (if i.val < 41 then
      (726:ZMod 1009)*a^2*b^10
    else
      (771:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (0:ZMod 1009)
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)*a^0*b^12
    else
      (15:ZMod 1009)*a^2*b^10))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  530*a^10*b^2+893*a^12*b^0+976*a^8*b^4+293*a^10*b^2+595*a^6*b^6+760*a^8*b^4+749*a^4*b^8+347*a^6*b^6+726*a^2*b^10+771*a^4*b^8+15*a^2*b^10
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({6,9,16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (530:ZMod 1009)*4^0*a^10*b^2=(530:ZMod 1009)*a^10*b^2
      rw [show (530:ZMod 1009)*4^0=530 by decide]
    · change (893:ZMod 1009)*4^0*a^12*b^0=(893:ZMod 1009)*a^12*b^0
      rw [show (893:ZMod 1009)*4^0=893 by decide]
    · change (244:ZMod 1009)*4^1*a^8*b^4=(976:ZMod 1009)*a^8*b^4
      rw [show (244:ZMod 1009)*4^1=976 by decide]
    · change (830:ZMod 1009)*4^1*a^10*b^2=(293:ZMod 1009)*a^10*b^2
      rw [show (830:ZMod 1009)*4^1=293 by decide]
    · change (857:ZMod 1009)*4^2*a^6*b^6=(595:ZMod 1009)*a^6*b^6
      rw [show (857:ZMod 1009)*4^2=595 by decide]
    · change (552:ZMod 1009)*4^2*a^8*b^4=(760:ZMod 1009)*a^8*b^4
      rw [show (552:ZMod 1009)*4^2=760 by decide]
    · change (59:ZMod 1009)*4^3*a^4*b^8=(749:ZMod 1009)*a^4*b^8
      rw [show (59:ZMod 1009)*4^3=749 by decide]
    · change (841:ZMod 1009)*4^3*a^6*b^6=(347:ZMod 1009)*a^6*b^6
      rw [show (841:ZMod 1009)*4^3=347 by decide]
    · change (799:ZMod 1009)*4^4*a^2*b^10=(726:ZMod 1009)*a^2*b^10
      rw [show (799:ZMod 1009)*4^4=726 by decide]
    · change (811:ZMod 1009)*4^4*a^4*b^8=(771:ZMod 1009)*a^4*b^8
      rw [show (811:ZMod 1009)*4^4=771 by decide]
    · change (0:ZMod 1009)*4^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*4^5=0 by decide]
    · change (1:ZMod 1009)*4^5*a^2*b^10=(15:ZMod 1009)*a^2*b^10
      rw [show (1:ZMod 1009)*4^5=15 by decide]
  · rw [Finset.sum_insert (by decide : (6:Fin 48)∉({9,16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (9:Fin 48)∉({16,19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (16:Fin 48)∉({19,25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (19:Fin 48)∉({25,27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (25:Fin 48)∉({27,33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (27:Fin 48)∉({33,35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (33:Fin 48)∉({35,40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (35:Fin 48)∉({40,41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (40:Fin 48)∉({41,46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (41:Fin 48)∉({46,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (46:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec2 a b 6=(530:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 9=(893:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 16=(976:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 19=(293:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 25=(595:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 27=(760:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 33=(749:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 35=(347:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 40=(726:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 41=(771:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 46=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 47=(15:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly2
    ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 10 3 4 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1|h2
    · refine ⟨system,kernel0,kernel0_ok,?_⟩
      rw [value0_formula]
      exact h0
    · refine ⟨system,kernel1,kernel1_ok,?_⟩
      rw [value1_formula]
      exact h1
    · refine ⟨system,kernel2,kernel2_ok,?_⟩
      rw [value2_formula]
      exact h2
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 10) (centeredLabels 3) F G).card≤1)
    (hD : G.M=4*F.M) : False :=
  no_centered_of_projective_exclusion 10 3 4 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK10L3D4

#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK10L3D4.no_centered
