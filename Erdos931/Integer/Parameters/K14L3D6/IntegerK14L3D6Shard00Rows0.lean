module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 14+3, integer slope 6: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK14L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 66→Col 5 := fun i =>
  (if i.val < 33 then
      (if i.val < 16 then
      (if i.val < 8 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      ⟨0,0,0,by decide⟩
    else
      ⟨2,0,0,by decide⟩)
    else
      (if i.val < 3 then
      ⟨4,0,0,by decide⟩
    else
      ⟨6,0,0,by decide⟩))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      ⟨8,0,0,by decide⟩
    else
      ⟨10,0,0,by decide⟩)
    else
      (if i.val < 7 then
      ⟨12,0,0,by decide⟩
    else
      ⟨14,0,0,by decide⟩)))
    else
      (if i.val < 12 then
      (if i.val < 10 then
      (if i.val < 9 then
      ⟨16,0,0,by decide⟩
    else
      ⟨18,0,0,by decide⟩)
    else
      (if i.val < 11 then
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩))
    else
      (if i.val < 14 then
      (if i.val < 13 then
      ⟨4,2,0,by decide⟩
    else
      ⟨6,2,0,by decide⟩)
    else
      (if i.val < 15 then
      ⟨1,0,1,by decide⟩
    else
      ⟨3,0,1,by decide⟩))))
    else
      (if i.val < 24 then
      (if i.val < 20 then
      (if i.val < 18 then
      (if i.val < 17 then
      ⟨5,0,1,by decide⟩
    else
      ⟨7,0,1,by decide⟩)
    else
      (if i.val < 19 then
      ⟨9,0,1,by decide⟩
    else
      ⟨11,0,1,by decide⟩))
    else
      (if i.val < 22 then
      (if i.val < 21 then
      ⟨13,0,1,by decide⟩
    else
      ⟨15,0,1,by decide⟩)
    else
      (if i.val < 23 then
      ⟨17,0,1,by decide⟩
    else
      ⟨1,2,1,by decide⟩)))
    else
      (if i.val < 28 then
      (if i.val < 26 then
      (if i.val < 25 then
      ⟨3,2,1,by decide⟩
    else
      ⟨5,2,1,by decide⟩)
    else
      (if i.val < 27 then
      ⟨0,0,2,by decide⟩
    else
      ⟨2,0,2,by decide⟩))
    else
      (if i.val < 30 then
      (if i.val < 29 then
      ⟨4,0,2,by decide⟩
    else
      ⟨6,0,2,by decide⟩)
    else
      (if i.val < 31 then
      ⟨8,0,2,by decide⟩
    else
      (if i.val < 32 then
      ⟨10,0,2,by decide⟩
    else
      ⟨12,0,2,by decide⟩))))))
    else
      (if i.val < 49 then
      (if i.val < 41 then
      (if i.val < 37 then
      (if i.val < 35 then
      (if i.val < 34 then
      ⟨14,0,2,by decide⟩
    else
      ⟨16,0,2,by decide⟩)
    else
      (if i.val < 36 then
      ⟨0,2,2,by decide⟩
    else
      ⟨2,2,2,by decide⟩))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      ⟨4,2,2,by decide⟩
    else
      ⟨1,0,3,by decide⟩)
    else
      (if i.val < 40 then
      ⟨3,0,3,by decide⟩
    else
      ⟨5,0,3,by decide⟩)))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (if i.val < 42 then
      ⟨7,0,3,by decide⟩
    else
      ⟨9,0,3,by decide⟩)
    else
      (if i.val < 44 then
      ⟨11,0,3,by decide⟩
    else
      ⟨13,0,3,by decide⟩))
    else
      (if i.val < 47 then
      (if i.val < 46 then
      ⟨15,0,3,by decide⟩
    else
      ⟨1,2,3,by decide⟩)
    else
      (if i.val < 48 then
      ⟨3,2,3,by decide⟩
    else
      ⟨0,0,4,by decide⟩))))
    else
      (if i.val < 57 then
      (if i.val < 53 then
      (if i.val < 51 then
      (if i.val < 50 then
      ⟨2,0,4,by decide⟩
    else
      ⟨4,0,4,by decide⟩)
    else
      (if i.val < 52 then
      ⟨6,0,4,by decide⟩
    else
      ⟨8,0,4,by decide⟩))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      ⟨10,0,4,by decide⟩
    else
      ⟨12,0,4,by decide⟩)
    else
      (if i.val < 56 then
      ⟨14,0,4,by decide⟩
    else
      ⟨0,2,4,by decide⟩)))
    else
      (if i.val < 61 then
      (if i.val < 59 then
      (if i.val < 58 then
      ⟨2,2,4,by decide⟩
    else
      ⟨1,0,5,by decide⟩)
    else
      (if i.val < 60 then
      ⟨3,0,5,by decide⟩
    else
      ⟨5,0,5,by decide⟩))
    else
      (if i.val < 63 then
      (if i.val < 62 then
      ⟨7,0,5,by decide⟩
    else
      ⟨9,0,5,by decide⟩)
    else
      (if i.val < 64 then
      ⟨11,0,5,by decide⟩
    else
      (if i.val < 65 then
      ⟨13,0,5,by decide⟩
    else
      ⟨1,2,5,by decide⟩)))))))
def rowRow0 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 7 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-7431782400:ℤ)
    else
      (-7431782400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-7431782400:ℤ)
    else
      (-7431782400:ℤ))
    else
      (if j.val < 19 then
      (-7431782400:ℤ)
    else
      (-7431782400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-7431782400:ℤ)
    else
      (-7431782400:ℤ))
    else
      (if j.val < 23 then
      (-7431782400:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ))
    else
      (if j.val < 31 then
      (55231389640949760000:ℤ)
    else
      (if j.val < 32 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-410467669461152745652224000000:ℤ))
    else
      (if j.val < 40 then
      (-410467669461152745652224000000:ℤ)
    else
      (-410467669461152745652224000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-410467669461152745652224000000:ℤ)
    else
      (-410467669461152745652224000000:ℤ))
    else
      (if j.val < 44 then
      (-410467669461152745652224000000:ℤ)
    else
      (-410467669461152745652224000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-410467669461152745652224000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ))
    else
      (if j.val < 52 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ))
    else
      (if j.val < 56 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-22670699787021501912421224108270016266240000000000:ℤ))
    else
      (if j.val < 60 then
      (-22670699787021501912421224108270016266240000000000:ℤ)
    else
      (-22670699787021501912421224108270016266240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-22670699787021501912421224108270016266240000000000:ℤ)
    else
      (-22670699787021501912421224108270016266240000000000:ℤ))
    else
      (if j.val < 64 then
      (-22670699787021501912421224108270016266240000000000:ℤ)
    else
      (if j.val < 65 then
      (-22670699787021501912421224108270016266240000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow1 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 19 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 23 then
      (1:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ))
    else
      (if j.val < 31 then
      (-14863564800:ℤ)
    else
      (if j.val < 32 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (165694168922849280000:ℤ))
    else
      (if j.val < 40 then
      (165694168922849280000:ℤ)
    else
      (165694168922849280000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (165694168922849280000:ℤ)
    else
      (165694168922849280000:ℤ))
    else
      (if j.val < 44 then
      (165694168922849280000:ℤ)
    else
      (165694168922849280000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (165694168922849280000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (-1641870677844610982608896000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (-1641870677844610982608896000000:ℤ)
    else
      (-1641870677844610982608896000000:ℤ))
    else
      (if j.val < 52 then
      (-1641870677844610982608896000000:ℤ)
    else
      (-1641870677844610982608896000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1641870677844610982608896000000:ℤ)
    else
      (-1641870677844610982608896000000:ℤ))
    else
      (if j.val < 56 then
      (-1641870677844610982608896000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (15252532008352062294249374220288000000000:ℤ))
    else
      (if j.val < 60 then
      (15252532008352062294249374220288000000000:ℤ)
    else
      (15252532008352062294249374220288000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (15252532008352062294249374220288000000000:ℤ)
    else
      (15252532008352062294249374220288000000000:ℤ))
    else
      (if j.val < 64 then
      (15252532008352062294249374220288000000000:ℤ)
    else
      (if j.val < 65 then
      (15252532008352062294249374220288000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow2 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 7 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ))
    else
      (if j.val < 19 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-14863564800:ℤ)
    else
      (-14863564800:ℤ))
    else
      (if j.val < 23 then
      (-14863564800:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (220925558563799040000:ℤ)
    else
      (220925558563799040000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (220925558563799040000:ℤ)
    else
      (220925558563799040000:ℤ))
    else
      (if j.val < 31 then
      (220925558563799040000:ℤ)
    else
      (if j.val < 32 then
      (220925558563799040000:ℤ)
    else
      (220925558563799040000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (220925558563799040000:ℤ)
    else
      (220925558563799040000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-3283741355689221965217792000000:ℤ))
    else
      (if j.val < 40 then
      (-3283741355689221965217792000000:ℤ)
    else
      (-3283741355689221965217792000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-3283741355689221965217792000000:ℤ)
    else
      (-3283741355689221965217792000000:ℤ))
    else
      (if j.val < 44 then
      (-3283741355689221965217792000000:ℤ)
    else
      (-3283741355689221965217792000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-3283741355689221965217792000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (48808102426726599341597997504921600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (48808102426726599341597997504921600000000:ℤ)
    else
      (48808102426726599341597997504921600000000:ℤ))
    else
      (if j.val < 52 then
      (48808102426726599341597997504921600000000:ℤ)
    else
      (48808102426726599341597997504921600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (48808102426726599341597997504921600000000:ℤ)
    else
      (48808102426726599341597997504921600000000:ℤ))
    else
      (if j.val < 56 then
      (48808102426726599341597997504921600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-725462393184688061197479171464640520519680000000000:ℤ))
    else
      (if j.val < 60 then
      (-725462393184688061197479171464640520519680000000000:ℤ)
    else
      (-725462393184688061197479171464640520519680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-725462393184688061197479171464640520519680000000000:ℤ)
    else
      (-725462393184688061197479171464640520519680000000000:ℤ))
    else
      (if j.val < 64 then
      (-725462393184688061197479171464640520519680000000000:ℤ)
    else
      (if j.val < 65 then
      (-725462393184688061197479171464640520519680000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow3 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 7 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 15 then
      (3715891200:ℤ)
    else
      (3715891200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (3715891200:ℤ)
    else
      (3715891200:ℤ))
    else
      (if j.val < 19 then
      (3715891200:ℤ)
    else
      (3715891200:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (3715891200:ℤ)
    else
      (3715891200:ℤ))
    else
      (if j.val < 23 then
      (3715891200:ℤ)
    else
      (14863564800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (14863564800:ℤ)
    else
      (14863564800:ℤ))
    else
      (if j.val < 27 then
      (13807847410237440000:ℤ)
    else
      (13807847410237440000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (13807847410237440000:ℤ)
    else
      (13807847410237440000:ℤ))
    else
      (if j.val < 31 then
      (13807847410237440000:ℤ)
    else
      (if j.val < 32 then
      (13807847410237440000:ℤ)
    else
      (13807847410237440000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (13807847410237440000:ℤ)
    else
      (13807847410237440000:ℤ))
    else
      (if j.val < 36 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (55231389640949760000:ℤ)
    else
      (51308458682644093206528000000:ℤ))
    else
      (if j.val < 40 then
      (51308458682644093206528000000:ℤ)
    else
      (51308458682644093206528000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (51308458682644093206528000000:ℤ)
    else
      (51308458682644093206528000000:ℤ))
    else
      (if j.val < 44 then
      (51308458682644093206528000000:ℤ)
    else
      (51308458682644093206528000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (51308458682644093206528000000:ℤ)
    else
      (205233834730576372826112000000:ℤ))
    else
      (if j.val < 48 then
      (205233834730576372826112000000:ℤ)
    else
      (190656650104400778678117177753600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (190656650104400778678117177753600000000:ℤ)
    else
      (190656650104400778678117177753600000000:ℤ))
    else
      (if j.val < 52 then
      (190656650104400778678117177753600000000:ℤ)
    else
      (190656650104400778678117177753600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (190656650104400778678117177753600000000:ℤ)
    else
      (190656650104400778678117177753600000000:ℤ))
    else
      (if j.val < 56 then
      (190656650104400778678117177753600000000:ℤ)
    else
      (762626600417603114712468711014400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (762626600417603114712468711014400000000:ℤ)
    else
      (708459368344421934763163253383438008320000000000:ℤ))
    else
      (if j.val < 60 then
      (708459368344421934763163253383438008320000000000:ℤ)
    else
      (708459368344421934763163253383438008320000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (708459368344421934763163253383438008320000000000:ℤ)
    else
      (708459368344421934763163253383438008320000000000:ℤ))
    else
      (if j.val < 64 then
      (708459368344421934763163253383438008320000000000:ℤ)
    else
      (if j.val < 65 then
      (708459368344421934763163253383438008320000000000:ℤ)
    else
      (2833837473377687739052653013533752033280000000000:ℤ))))))))
def rowRow4 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 19 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 23 then
      (1:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 27 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ))
    else
      (if j.val < 31 then
      (7431782400:ℤ)
    else
      (if j.val < 32 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ))
    else
      (if j.val < 36 then
      (29727129600:ℤ)
    else
      (29727129600:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (29727129600:ℤ)
    else
      (41423542230712320000:ℤ))
    else
      (if j.val < 40 then
      (41423542230712320000:ℤ)
    else
      (41423542230712320000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (41423542230712320000:ℤ)
    else
      (41423542230712320000:ℤ))
    else
      (if j.val < 44 then
      (41423542230712320000:ℤ)
    else
      (41423542230712320000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (41423542230712320000:ℤ)
    else
      (165694168922849280000:ℤ))
    else
      (if j.val < 48 then
      (165694168922849280000:ℤ)
    else
      (205233834730576372826112000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (205233834730576372826112000000:ℤ)
    else
      (205233834730576372826112000000:ℤ))
    else
      (if j.val < 52 then
      (205233834730576372826112000000:ℤ)
    else
      (205233834730576372826112000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (205233834730576372826112000000:ℤ)
    else
      (205233834730576372826112000000:ℤ))
    else
      (if j.val < 56 then
      (205233834730576372826112000000:ℤ)
    else
      (820935338922305491304448000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (820935338922305491304448000000:ℤ)
    else
      (953283250522003893390585888768000000000:ℤ))
    else
      (if j.val < 60 then
      (953283250522003893390585888768000000000:ℤ)
    else
      (953283250522003893390585888768000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (953283250522003893390585888768000000000:ℤ)
    else
      (953283250522003893390585888768000000000:ℤ))
    else
      (if j.val < 64 then
      (953283250522003893390585888768000000000:ℤ)
    else
      (if j.val < 65 then
      (953283250522003893390585888768000000000:ℤ)
    else
      (3813133002088015573562343555072000000000:ℤ))))))))
def rowRow5 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 7 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 15 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ))
    else
      (if j.val < 19 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (7431782400:ℤ)
    else
      (7431782400:ℤ))
    else
      (if j.val < 23 then
      (7431782400:ℤ)
    else
      (29727129600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (29727129600:ℤ)
    else
      (29727129600:ℤ))
    else
      (if j.val < 27 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ))
    else
      (if j.val < 31 then
      (55231389640949760000:ℤ)
    else
      (if j.val < 32 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ))
    else
      (if j.val < 36 then
      (220925558563799040000:ℤ)
    else
      (220925558563799040000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (220925558563799040000:ℤ)
    else
      (410467669461152745652224000000:ℤ))
    else
      (if j.val < 40 then
      (410467669461152745652224000000:ℤ)
    else
      (410467669461152745652224000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (410467669461152745652224000000:ℤ)
    else
      (410467669461152745652224000000:ℤ))
    else
      (if j.val < 44 then
      (410467669461152745652224000000:ℤ)
    else
      (410467669461152745652224000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (410467669461152745652224000000:ℤ)
    else
      (1641870677844610982608896000000:ℤ))
    else
      (if j.val < 48 then
      (1641870677844610982608896000000:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ))
    else
      (if j.val < 52 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (3050506401670412458849874844057600000000:ℤ))
    else
      (if j.val < 56 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (12202025606681649835399499376230400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (12202025606681649835399499376230400000000:ℤ)
    else
      (22670699787021501912421224108270016266240000000000:ℤ))
    else
      (if j.val < 60 then
      (22670699787021501912421224108270016266240000000000:ℤ)
    else
      (22670699787021501912421224108270016266240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (22670699787021501912421224108270016266240000000000:ℤ)
    else
      (22670699787021501912421224108270016266240000000000:ℤ))
    else
      (if j.val < 64 then
      (22670699787021501912421224108270016266240000000000:ℤ)
    else
      (if j.val < 65 then
      (22670699787021501912421224108270016266240000000000:ℤ)
    else
      (90682799148086007649684896433080065064960000000000:ℤ))))))))
def rowRow6 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (14863564800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (14863564800:ℤ)
    else
      (14863564800:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (55231389640949760000:ℤ)
    else
      (55231389640949760000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (55231389640949760000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (205233834730576372826112000000:ℤ))
    else
      (if j.val < 48 then
      (205233834730576372826112000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (762626600417603114712468711014400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (762626600417603114712468711014400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 60 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (2833837473377687739052653013533752033280000000000:ℤ))))))))
def rowRow7 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 3 then
      (4:ℤ)
    else
      (6:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (8:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 7 then
      (12:ℤ)
    else
      (14:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (16:ℤ)
    else
      (18:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-7431782400:ℤ)
    else
      (-22295347200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-37158912000:ℤ)
    else
      (-52022476800:ℤ))
    else
      (if j.val < 19 then
      (-66886041600:ℤ)
    else
      (-81749606400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-96613171200:ℤ)
    else
      (-111476736000:ℤ))
    else
      (if j.val < 23 then
      (-126340300800:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (110462779281899520000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (220925558563799040000:ℤ)
    else
      (331388337845698560000:ℤ))
    else
      (if j.val < 31 then
      (441851117127598080000:ℤ)
    else
      (if j.val < 32 then
      (552313896409497600000:ℤ)
    else
      (662776675691397120000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (773239454973296640000:ℤ)
    else
      (883702234255196160000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-410467669461152745652224000000:ℤ))
    else
      (if j.val < 40 then
      (-1231403008383458236956672000000:ℤ)
    else
      (-2052338347305763728261120000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-2873273686228069219565568000000:ℤ)
    else
      (-3694209025150374710870016000000:ℤ))
    else
      (if j.val < 44 then
      (-4515144364072680202174464000000:ℤ)
    else
      (-5336079702994985693478912000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-6157015041917291184783360000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (6101012803340824917699749688115200000000:ℤ)
    else
      (12202025606681649835399499376230400000000:ℤ))
    else
      (if j.val < 52 then
      (18303038410022474753099249064345600000000:ℤ)
    else
      (24404051213363299670798998752460800000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (30505064016704124588498748440576000000000:ℤ)
    else
      (36606076820044949506198498128691200000000:ℤ))
    else
      (if j.val < 56 then
      (42707089623385774423898247816806400000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-22670699787021501912421224108270016266240000000000:ℤ))
    else
      (if j.val < 60 then
      (-68012099361064505737263672324810048798720000000000:ℤ)
    else
      (-113353498935107509562106120541350081331200000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-158694898509150513386948568757890113863680000000000:ℤ)
    else
      (-204036298083193517211791016974430146396160000000000:ℤ))
    else
      (if j.val < 64 then
      (-249377697657236521036633465190970178928640000000000:ℤ)
    else
      (if j.val < 65 then
      (-294719097231279524861475913407510211461120000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow8 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 3 then
      (4:ℤ)
    else
      (6:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (8:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 7 then
      (12:ℤ)
    else
      (14:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (16:ℤ)
    else
      (18:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (8:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (16:ℤ)
    else
      (24:ℤ))
    else
      (if j.val < 15 then
      (3715891200:ℤ)
    else
      (11147673600:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (18579456000:ℤ)
    else
      (26011238400:ℤ))
    else
      (if j.val < 19 then
      (33443020800:ℤ)
    else
      (40874803200:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (48306585600:ℤ)
    else
      (55738368000:ℤ))
    else
      (if j.val < 23 then
      (63170150400:ℤ)
    else
      (14863564800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (44590694400:ℤ)
    else
      (74317824000:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (27615694820474880000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (55231389640949760000:ℤ)
    else
      (82847084461424640000:ℤ))
    else
      (if j.val < 31 then
      (110462779281899520000:ℤ)
    else
      (if j.val < 32 then
      (138078474102374400000:ℤ)
    else
      (165694168922849280000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (193309863743324160000:ℤ)
    else
      (220925558563799040000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (110462779281899520000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (220925558563799040000:ℤ)
    else
      (51308458682644093206528000000:ℤ))
    else
      (if j.val < 40 then
      (153925376047932279619584000000:ℤ)
    else
      (256542293413220466032640000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (359159210778508652445696000000:ℤ)
    else
      (461776128143796838858752000000:ℤ))
    else
      (if j.val < 44 then
      (564393045509085025271808000000:ℤ)
    else
      (667009962874373211684864000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (769626880239661398097920000000:ℤ)
    else
      (205233834730576372826112000000:ℤ))
    else
      (if j.val < 48 then
      (615701504191729118478336000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (381313300208801557356234355507200000000:ℤ)
    else
      (762626600417603114712468711014400000000:ℤ))
    else
      (if j.val < 52 then
      (1143939900626404672068703066521600000000:ℤ)
    else
      (1525253200835206229424937422028800000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1906566501044007786781171777536000000000:ℤ)
    else
      (2287879801252809344137406133043200000000:ℤ))
    else
      (if j.val < 56 then
      (2669193101461610901493640488550400000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (1525253200835206229424937422028800000000:ℤ)
    else
      (708459368344421934763163253383438008320000000000:ℤ))
    else
      (if j.val < 60 then
      (2125378105033265804289489760150314024960000000000:ℤ)
    else
      (3542296841722109673815816266917190041600000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (4959215578410953543342142773684066058240000000000:ℤ)
    else
      (6376134315099797412868469280450942074880000000000:ℤ))
    else
      (if j.val < 64 then
      (7793053051788641282394795787217818091520000000000:ℤ)
    else
      (if j.val < 65 then
      (9209971788477485151921122293984694108160000000000:ℤ)
    else
      (2833837473377687739052653013533752033280000000000:ℤ))))))))
def rowRow9 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (729:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))
    else
      (if j.val < 7 then
      (531441:ℤ)
    else
      (4782969:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (29727129600:ℤ)
    else
      (267544166400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (2407897497600:ℤ)
    else
      (21671077478400:ℤ))
    else
      (if j.val < 19 then
      (195039697305600:ℤ)
    else
      (1755357275750400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (15798215481753600:ℤ)
    else
      (142183939335782400:ℤ))
    else
      (if j.val < 23 then
      (1279655454022041600:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (98189137139466240000:ℤ)
    else
      (883702234255196160000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (7953320108296765440000:ℤ)
    else
      (71579880974670888960000:ℤ))
    else
      (if j.val < 31 then
      (644218928772038000640000:ℤ)
    else
      (if j.val < 32 then
      (5797970358948342005760000:ℤ)
    else
      (52181733230535078051840000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (469635599074815702466560000:ℤ)
    else
      (4226720391673341322199040000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (2918881205057086191304704000000:ℤ))
    else
      (if j.val < 40 then
      (26269930845513775721742336000000:ℤ)
    else
      (236429377609623981495681024000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (2127864398486615833461129216000000:ℤ)
    else
      (19150779586379542501150162944000000:ℤ))
    else
      (if j.val < 44 then
      (172357016277415882510351466496000000:ℤ)
    else
      (1551213146496742942593163198464000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (13960918318470686483338468786176000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (9641106652192908511920592099737600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (86769959869736176607285328897638400000000:ℤ)
    else
      (780929638827625589465567960078745600000000:ℤ))
    else
      (if j.val < 52 then
      (7028366749448630305190111640708710400000000:ℤ)
    else
      (63255300745037672746711004766378393600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (569297706705339054720399042897405542400000000:ℤ)
    else
      (5123679360348051492483591386076649881600000000:ℤ))
    else
      (if j.val < 56 then
      (46113114243132463432352322474689848934400000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (286602426937160715534806586257635761192960000000000:ℤ))
    else
      (if j.val < 60 then
      (2579421842434446439813259276318721850736640000000000:ℤ)
    else
      (23214796581910017958319333486868496656629760000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (208933169237190161624874001381816469909667840000000000:ℤ)
    else
      (1880398523134711454623866012436348229187010560000000000:ℤ))
    else
      (if j.val < 64 then
      (16923586708212403091614794111927134062683095040000000000:ℤ)
    else
      (if j.val < 65 then
      (152312280373911627824533147007344206564147855360000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow10 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (3:ℤ)
    else
      (27:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (243:ℤ)
    else
      (2187:ℤ))
    else
      (if j.val < 19 then
      (19683:ℤ)
    else
      (177147:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (1594323:ℤ)
    else
      (14348907:ℤ))
    else
      (if j.val < 23 then
      (129140163:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (19818086400:ℤ)
    else
      (178362777600:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (1605264998400:ℤ)
    else
      (14447384985600:ℤ))
    else
      (if j.val < 31 then
      (130026464870400:ℤ)
    else
      (if j.val < 32 then
      (1170238183833600:ℤ)
    else
      (10532143654502400:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (94789292890521600:ℤ)
    else
      (853103636014694400:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (883702234255196160000:ℤ))
    else
      (if j.val < 40 then
      (7953320108296765440000:ℤ)
    else
      (71579880974670888960000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (644218928772038000640000:ℤ)
    else
      (5797970358948342005760000:ℤ))
    else
      (if j.val < 44 then
      (52181733230535078051840000:ℤ)
    else
      (469635599074815702466560000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (4226720391673341322199040000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (3891841606742781588406272000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (35026574460685034295656448000000:ℤ)
    else
      (315239170146165308660908032000000:ℤ))
    else
      (if j.val < 52 then
      (2837152531315487777948172288000000:ℤ)
    else
      (25534372781839390001533550592000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (229809355036554510013801955328000000:ℤ)
    else
      (2068284195328990590124217597952000000:ℤ))
    else
      (if j.val < 56 then
      (18614557757960915311117958381568000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (144616599782893627678808881496064000000000:ℤ))
    else
      (if j.val < 60 then
      (1301549398046042649109279933464576000000000:ℤ)
    else
      (11713944582414383841983519401181184000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (105425501241729454577851674610630656000000000:ℤ)
    else
      (948829511175565091200665071495675904000000000:ℤ))
    else
      (if j.val < 64 then
      (8539465600580085820805985643461083136000000000:ℤ)
    else
      (if j.val < 65 then
      (76855190405220772387253870791149748224000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow11 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (729:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))
    else
      (if j.val < 7 then
      (531441:ℤ)
    else
      (4782969:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (59454259200:ℤ)
    else
      (535088332800:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (4815794995200:ℤ)
    else
      (43342154956800:ℤ))
    else
      (if j.val < 19 then
      (390079394611200:ℤ)
    else
      (3510714551500800:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (31596430963507200:ℤ)
    else
      (284367878671564800:ℤ))
    else
      (if j.val < 23 then
      (2559310908044083200:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (392756548557864960000:ℤ)
    else
      (3534808937020784640000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (31813280433187061760000:ℤ)
    else
      (286319523898683555840000:ℤ))
    else
      (if j.val < 31 then
      (2576875715088152002560000:ℤ)
    else
      (if j.val < 32 then
      (23191881435793368023040000:ℤ)
    else
      (208726932922140312207360000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (1878542396299262809866240000:ℤ)
    else
      (16906881566693365288796160000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (23351049640456689530437632000000:ℤ))
    else
      (if j.val < 40 then
      (210159446764110205773938688000000:ℤ)
    else
      (1891435020876991851965448192000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (17022915187892926667689033728000000:ℤ)
    else
      (153206236691036340009201303552000000:ℤ))
    else
      (if j.val < 44 then
      (1378856130219327060082811731968000000:ℤ)
    else
      (12409705171973943540745305587712000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (111687346547765491866707750289408000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (154257706435086536190729473595801600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (1388319357915778825716565262362214400000000:ℤ)
    else
      (12494874221242009431449087361259929600000000:ℤ))
    else
      (if j.val < 52 then
      (112453867991178084883041786251339366400000000:ℤ)
    else
      (1012084811920602763947376076262054297600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (9108763307285424875526384686358488678400000000:ℤ)
    else
      (81978869765568823879737462177226398105600000000:ℤ))
    else
      (if j.val < 56 then
      (737809827890119414917637159595037582950400000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (9171277661989142897113810760244344358174720000000000:ℤ))
    else
      (if j.val < 60 then
      (82541498957902286074024296842199099223572480000000000:ℤ)
    else
      (742873490621120574666218671579791893012152320000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (6685861415590085171995968044218127037109370880000000000:ℤ)
    else
      (60172752740310766547963712397963143333984337920000000000:ℤ))
    else
      (if j.val < 64 then
      (541554774662796898931673411581668290005859041280000000000:ℤ)
    else
      (if j.val < 65 then
      (4873992971965172090385060704235014610052731371520000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow12 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (729:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))
    else
      (if j.val < 7 then
      (531441:ℤ)
    else
      (4782969:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (36:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (324:ℤ)
    else
      (2916:ℤ))
    else
      (if j.val < 15 then
      (-14863564800:ℤ)
    else
      (-133772083200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-1203948748800:ℤ)
    else
      (-10835538739200:ℤ))
    else
      (if j.val < 19 then
      (-97519848652800:ℤ)
    else
      (-877678637875200:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-7899107740876800:ℤ)
    else
      (-71091969667891200:ℤ))
    else
      (if j.val < 23 then
      (-639827727011020800:ℤ)
    else
      (-59454259200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-535088332800:ℤ)
    else
      (-4815794995200:ℤ))
    else
      (if j.val < 27 then
      (24547284284866560000:ℤ)
    else
      (220925558563799040000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (1988330027074191360000:ℤ)
    else
      (17894970243667722240000:ℤ))
    else
      (if j.val < 31 then
      (161054732193009500160000:ℤ)
    else
      (if j.val < 32 then
      (1449492589737085501440000:ℤ)
    else
      (13045433307633769512960000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (117408899768703925616640000:ℤ)
    else
      (1056680097918335330549760000:ℤ))
    else
      (if j.val < 36 then
      (98189137139466240000:ℤ)
    else
      (883702234255196160000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (7953320108296765440000:ℤ)
    else
      (-364860150632135773913088000000:ℤ))
    else
      (if j.val < 40 then
      (-3283741355689221965217792000000:ℤ)
    else
      (-29553672201202997686960128000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-265983049810826979182641152000000:ℤ)
    else
      (-2393847448297442812643770368000000:ℤ))
    else
      (if j.val < 44 then
      (-21544627034676985313793933312000000:ℤ)
    else
      (-193901643312092867824145399808000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-1745114789808835810417308598272000000:ℤ)
    else
      (-1459440602528543095652352000000:ℤ))
    else
      (if j.val < 48 then
      (-13134965422756887860871168000000:ℤ)
    else
      (602569165762056781995037006233600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (5423122491858511037955333056102400000000:ℤ)
    else
      (48808102426726599341597997504921600000000:ℤ))
    else
      (if j.val < 52 then
      (439272921840539394074381977544294400000000:ℤ)
    else
      (3953456296564854546669437797898649600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (35581106669083690920024940181087846400000000:ℤ)
    else
      (320229960021753218280224461629790617600000000:ℤ))
    else
      (if j.val < 56 then
      (2882069640195778964522020154668115558400000000:ℤ)
    else
      (2410276663048227127980148024934400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (21692489967434044151821332224409600000000:ℤ)
    else
      (-8956325841786272360462705820551117537280000000000:ℤ))
    else
      (if j.val < 60 then
      (-80606932576076451244164352384960057835520000000000:ℤ)
    else
      (-725462393184688061197479171464640520519680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-6529161538662192550777312543181764684677120000000000:ℤ)
    else
      (-58762453847959732956995812888635882162094080000000000:ℤ))
    else
      (if j.val < 64 then
      (-528862084631637596612962315997722939458846720000000000:ℤ)
    else
      (if j.val < 65 then
      (-4759758761684738369516660843979506455129620480000000000:ℤ)
    else
      (-35825303367145089441850823282204470149120000000000:ℤ))))))))
def rowRow13 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (3:ℤ)
    else
      (27:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (243:ℤ)
    else
      (2187:ℤ))
    else
      (if j.val < 19 then
      (19683:ℤ)
    else
      (177147:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (1594323:ℤ)
    else
      (14348907:ℤ))
    else
      (if j.val < 23 then
      (129140163:ℤ)
    else
      (12:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (108:ℤ)
    else
      (972:ℤ))
    else
      (if j.val < 27 then
      (-9909043200:ℤ)
    else
      (-89181388800:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (-802632499200:ℤ)
    else
      (-7223692492800:ℤ))
    else
      (if j.val < 31 then
      (-65013232435200:ℤ)
    else
      (if j.val < 32 then
      (-585119091916800:ℤ)
    else
      (-5266071827251200:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (-47394646445260800:ℤ)
    else
      (-426551818007347200:ℤ))
    else
      (if j.val < 36 then
      (-39636172800:ℤ)
    else
      (-356725555200:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (-3210529996800:ℤ)
    else
      (220925558563799040000:ℤ))
    else
      (if j.val < 40 then
      (1988330027074191360000:ℤ)
    else
      (17894970243667722240000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (161054732193009500160000:ℤ)
    else
      (1449492589737085501440000:ℤ))
    else
      (if j.val < 44 then
      (13045433307633769512960000:ℤ)
    else
      (117408899768703925616640000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (1056680097918335330549760000:ℤ)
    else
      (883702234255196160000:ℤ))
    else
      (if j.val < 48 then
      (7953320108296765440000:ℤ)
    else
      (-486480200842847698550784000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (-4378321807585629286957056000000:ℤ)
    else
      (-39404896268270663582613504000000:ℤ))
    else
      (if j.val < 52 then
      (-354644066414435972243521536000000:ℤ)
    else
      (-3191796597729923750191693824000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-28726169379569313751725244416000000:ℤ)
    else
      (-258535524416123823765527199744000000:ℤ))
    else
      (if j.val < 56 then
      (-2326819719745114413889744797696000000:ℤ)
    else
      (-1945920803371390794203136000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (-17513287230342517147828224000000:ℤ)
    else
      (9038537486430851729925555093504000000000:ℤ))
    else
      (if j.val < 60 then
      (81346837377877665569329995841536000000000:ℤ)
    else
      (732121536400898990123969962573824000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (6589093827608090911115729663164416000000000:ℤ)
    else
      (59301844448472818200041566968479744000000000:ℤ))
    else
      (if j.val < 64 then
      (533716600036255363800374102716317696000000000:ℤ)
    else
      (if j.val < 65 then
      (4803449400326298274203366924446859264000000000:ℤ)
    else
      (36154149945723406919702220374016000000000:ℤ))))))))
def rowRow14 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (729:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))
    else
      (if j.val < 7 then
      (531441:ℤ)
    else
      (4782969:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (36:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (324:ℤ)
    else
      (2916:ℤ))
    else
      (if j.val < 15 then
      (-29727129600:ℤ)
    else
      (-267544166400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-2407897497600:ℤ)
    else
      (-21671077478400:ℤ))
    else
      (if j.val < 19 then
      (-195039697305600:ℤ)
    else
      (-1755357275750400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-15798215481753600:ℤ)
    else
      (-142183939335782400:ℤ))
    else
      (if j.val < 23 then
      (-1279655454022041600:ℤ)
    else
      (-118908518400:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-1070176665600:ℤ)
    else
      (-9631589990400:ℤ))
    else
      (if j.val < 27 then
      (98189137139466240000:ℤ)
    else
      (883702234255196160000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (7953320108296765440000:ℤ)
    else
      (71579880974670888960000:ℤ))
    else
      (if j.val < 31 then
      (644218928772038000640000:ℤ)
    else
      (if j.val < 32 then
      (5797970358948342005760000:ℤ)
    else
      (52181733230535078051840000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (469635599074815702466560000:ℤ)
    else
      (4226720391673341322199040000:ℤ))
    else
      (if j.val < 36 then
      (392756548557864960000:ℤ)
    else
      (3534808937020784640000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (31813280433187061760000:ℤ)
    else
      (-2918881205057086191304704000000:ℤ))
    else
      (if j.val < 40 then
      (-26269930845513775721742336000000:ℤ)
    else
      (-236429377609623981495681024000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-2127864398486615833461129216000000:ℤ)
    else
      (-19150779586379542501150162944000000:ℤ))
    else
      (if j.val < 44 then
      (-172357016277415882510351466496000000:ℤ)
    else
      (-1551213146496742942593163198464000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-13960918318470686483338468786176000000:ℤ)
    else
      (-11675524820228344765218816000000:ℤ))
    else
      (if j.val < 48 then
      (-105079723382055102886969344000000:ℤ)
    else
      (9641106652192908511920592099737600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (86769959869736176607285328897638400000000:ℤ)
    else
      (780929638827625589465567960078745600000000:ℤ))
    else
      (if j.val < 52 then
      (7028366749448630305190111640708710400000000:ℤ)
    else
      (63255300745037672746711004766378393600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (569297706705339054720399042897405542400000000:ℤ)
    else
      (5123679360348051492483591386076649881600000000:ℤ))
    else
      (if j.val < 56 then
      (46113114243132463432352322474689848934400000000:ℤ)
    else
      (38564426608771634047682368398950400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (347079839478944706429141315590553600000000:ℤ)
    else
      (-286602426937160715534806586257635761192960000000000:ℤ))
    else
      (if j.val < 60 then
      (-2579421842434446439813259276318721850736640000000000:ℤ)
    else
      (-23214796581910017958319333486868496656629760000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-208933169237190161624874001381816469909667840000000000:ℤ)
    else
      (-1880398523134711454623866012436348229187010560000000000:ℤ))
    else
      (if j.val < 64 then
      (-16923586708212403091614794111927134062683095040000000000:ℤ)
    else
      (if j.val < 65 then
      (-152312280373911627824533147007344206564147855360000000000:ℤ)
    else
      (-1146409707748642862139226345030543044771840000000000:ℤ))))))))
def rowRow15 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (36:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (324:ℤ)
    else
      (2916:ℤ))
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (-59454259200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-535088332800:ℤ)
    else
      (-4815794995200:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (98189137139466240000:ℤ)
    else
      (883702234255196160000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (7953320108296765440000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (-1459440602528543095652352000000:ℤ))
    else
      (if j.val < 48 then
      (-13134965422756887860871168000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (2410276663048227127980148024934400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (21692489967434044151821332224409600000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 60 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (-35825303367145089441850823282204470149120000000000:ℤ))))))))
def rowRow16 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 3 then
      (108:ℤ)
    else
      (1458:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (17496:ℤ)
    else
      (196830:ℤ))
    else
      (if j.val < 7 then
      (2125764:ℤ)
    else
      (22320522:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (229582512:ℤ)
    else
      (2324522934:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (9909043200:ℤ)
    else
      (267544166400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (4013162496000:ℤ)
    else
      (50565847449600:ℤ))
    else
      (if j.val < 19 then
      (585119091916800:ℤ)
    else
      (6436310011084800:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (68458933754265600:ℤ)
    else
      (710919696678912000:ℤ))
    else
      (if j.val < 23 then
      (7251380906124902400:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (589134822836797440000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (10604426811062353920000:ℤ)
    else
      (143159761949341777920000:ℤ))
    else
      (if j.val < 31 then
      (1717917143392101335040000:ℤ)
    else
      (if j.val < 32 then
      (19326567863161140019200000:ℤ)
    else
      (208726932922140312207360000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (2191632795682473278177280000:ℤ)
    else
      (22542508755591153718394880000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (972960401685695397101568000000:ℤ))
    else
      (if j.val < 40 then
      (26269930845513775721742336000000:ℤ)
    else
      (394048962682706635826135040000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (4965016929802103611409301504000000:ℤ)
    else
      (57452338759138627503450488832000000:ℤ))
    else
      (if j.val < 44 then
      (631975726350524902537955377152000000:ℤ)
    else
      (6721923634819219417903707193344000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (69804591592353432416692343930880000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (57846639913157451071523552598425600000000:ℤ)
    else
      (1041239518436834119287423946771660800000000:ℤ))
    else
      (if j.val < 52 then
      (14056733498897260610380223281417420800000000:ℤ)
    else
      (168680801986767127324562679377009049600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1897659022351130182401330142991351808000000000:ℤ)
    else
      (20494717441392205969934365544306599526400000000:ℤ))
    else
      (if j.val < 56 then
      (215194533134618162684310838215219295027200000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (95534142312386905178268862085878587064320000000000:ℤ))
    else
      (if j.val < 60 then
      (2579421842434446439813259276318721850736640000000000:ℤ)
    else
      (38691327636516696597198889144780827761049600000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (487510728220110377124706003224238429789224960000000000:ℤ)
    else
      (5641195569404134363871598037309044687561031680000000000:ℤ))
    else
      (if j.val < 64 then
      (62053151263445478002587578410399491563171348480000000000:ℤ)
    else
      (if j.val < 65 then
      (660019881620283720572976970365158228444640706560000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow17 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 3 then
      (108:ℤ)
    else
      (1458:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (17496:ℤ)
    else
      (196830:ℤ))
    else
      (if j.val < 7 then
      (2125764:ℤ)
    else
      (22320522:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (229582512:ℤ)
    else
      (2324522934:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (24:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (432:ℤ)
    else
      (5832:ℤ))
    else
      (if j.val < 15 then
      (-4954521600:ℤ)
    else
      (-133772083200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-2006581248000:ℤ)
    else
      (-25282923724800:ℤ))
    else
      (if j.val < 19 then
      (-292559545958400:ℤ)
    else
      (-3218155005542400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-34229466877132800:ℤ)
    else
      (-355459848339456000:ℤ))
    else
      (if j.val < 23 then
      (-3625690453062451200:ℤ)
    else
      (-19818086400:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-535088332800:ℤ)
    else
      (-8026324992000:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (147283705709199360000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (2651106702765588480000:ℤ)
    else
      (35789940487335444480000:ℤ))
    else
      (if j.val < 31 then
      (429479285848025333760000:ℤ)
    else
      (if j.val < 32 then
      (4831641965790285004800000:ℤ)
    else
      (52181733230535078051840000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (547908198920618319544320000:ℤ)
    else
      (5635627188897788429598720000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (589134822836797440000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (10604426811062353920000:ℤ)
    else
      (-121620050210711924637696000000:ℤ))
    else
      (if j.val < 40 then
      (-3283741355689221965217792000000:ℤ)
    else
      (-49256120335338329478266880000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-620627116225262951426162688000000:ℤ)
    else
      (-7181542344892328437931311104000000:ℤ))
    else
      (if j.val < 44 then
      (-78996965793815612817244422144000000:ℤ)
    else
      (-840240454352402427237963399168000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-8725573949044179052086542991360000000:ℤ)
    else
      (-486480200842847698550784000000:ℤ))
    else
      (if j.val < 48 then
      (-13134965422756887860871168000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (3615414994572340691970222037401600000000:ℤ)
    else
      (65077469902302132455463996673228800000000:ℤ))
    else
      (if j.val < 52 then
      (878545843681078788148763955088588800000000:ℤ)
    else
      (10542550124172945457785167461063065600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (118603688896945636400083133936959488000000000:ℤ)
    else
      (1280919840087012873120897846519162470400000000:ℤ))
    else
      (if j.val < 56 then
      (13449658320913635167769427388451205939200000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (14461659978289362767880888149606400000000:ℤ)
    else
      (-2985441947262090786820901940183705845760000000000:ℤ))
    else
      (if j.val < 60 then
      (-80606932576076451244164352384960057835520000000000:ℤ)
    else
      (-1209103988641146768662465285774400867532800000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-15234710256878449285147062600757450930913280000000000:ℤ)
    else
      (-176287361543879198870987438665907646486282240000000000:ℤ))
    else
      (if j.val < 64 then
      (-1939160976982671187580861825324984111349104640000000000:ℤ)
    else
      (if j.val < 65 then
      (-20625621300633866267905530323911194638895022080000000000:ℤ)
    else
      (-11941767789048363147283607760734823383040000000000:ℤ))))))))
def rowRow18 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (15625:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))
    else
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (6103515625:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-89181388800:ℤ)
    else
      (-2229534720000:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-55738368000000:ℤ)
    else
      (-1393459200000000:ℤ))
    else
      (if j.val < 19 then
      (-34836480000000000:ℤ)
    else
      (-870912000000000000:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-21772800000000000000:ℤ)
    else
      (-544320000000000000000:ℤ))
    else
      (if j.val < 23 then
      (-13608000000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (318132804331870617600:ℤ)
    else
      (7953320108296765440000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (198833002707419136000000:ℤ)
    else
      (4970825067685478400000000:ℤ))
    else
      (if j.val < 31 then
      (124270626692136960000000000:ℤ)
    else
      (if j.val < 32 then
      (3106765667303424000000000000:ℤ)
    else
      (77669141682585600000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (1941728542064640000000000000000:ℤ)
    else
      (48543213551616000000000000000000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-28371525313154877779481722880000:ℤ))
    else
      (if j.val < 40 then
      (-709288132828871944487043072000000:ℤ)
    else
      (-17732203320721798612176076800000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-443305083018044965304401920000000000:ℤ)
    else
      (-11082627075451124132610048000000000000:ℤ))
    else
      (if j.val < 44 then
      (-277065676886278103315251200000000000000:ℤ)
    else
      (-6926641922156952582881280000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-173166048053923814572032000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (101208481192060276394737607626205429760000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (2530212029801506909868440190655135744000000:ℤ)
    else
      (63255300745037672746711004766378393600000000:ℤ))
    else
      (if j.val < 52 then
      (1581382518625941818667775119159459840000000000:ℤ)
    else
      (39534562965648545466694377978986496000000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (988364074141213636667359449474662400000000000000:ℤ)
    else
      (24709101853530340916683986236866560000000000000000:ℤ))
    else
      (if j.val < 56 then
      (617727546338258522917099655921664000000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-9025912911046614982194556859694471500097650688000000:ℤ))
    else
      (if j.val < 60 then
      (-225647822776165374554863921492361787502441267200000000:ℤ)
    else
      (-5641195569404134363871598037309044687561031680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-141029889235103359096789950932726117189025792000000000000:ℤ)
    else
      (-3525747230877583977419748773318152929725644800000000000000:ℤ))
    else
      (if j.val < 64 then
      (-88143680771939599435493719332953823243141120000000000000000:ℤ)
    else
      (if j.val < 65 then
      (-2203592019298489985887342983323845581078528000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow19 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (5:ℤ)
    else
      (125:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (3125:ℤ)
    else
      (78125:ℤ))
    else
      (if j.val < 19 then
      (1953125:ℤ)
    else
      (48828125:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (1220703125:ℤ)
    else
      (30517578125:ℤ))
    else
      (if j.val < 23 then
      (762939453125:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (-35672555520:ℤ)
    else
      (-891813888000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (-22295347200000:ℤ)
    else
      (-557383680000000:ℤ))
    else
      (if j.val < 31 then
      (-13934592000000000:ℤ)
    else
      (if j.val < 32 then
      (-348364800000000000:ℤ)
    else
      (-8709120000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (-217728000000000000000:ℤ)
    else
      (-5443200000000000000000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (4771992064978059264000:ℤ))
    else
      (if j.val < 40 then
      (119299801624451481600000:ℤ)
    else
      (2982495040611287040000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (74562376015282176000000000:ℤ)
    else
      (1864059400382054400000000000:ℤ))
    else
      (if j.val < 44 then
      (46601485009551360000000000000:ℤ)
    else
      (1165037125238784000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (29125928130969600000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (-22697220250523902223585378304000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (-567430506263097555589634457600000:ℤ)
    else
      (-14185762656577438889740861440000000:ℤ))
    else
      (if j.val < 52 then
      (-354644066414435972243521536000000000:ℤ)
    else
      (-8866101660360899306088038400000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-221652541509022482652200960000000000000:ℤ)
    else
      (-5541313537725562066305024000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-138532838443139051657625600000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (2530212029801506909868440190655135744000000:ℤ))
    else
      (if j.val < 60 then
      (63255300745037672746711004766378393600000000:ℤ)
    else
      (1581382518625941818667775119159459840000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (39534562965648545466694377978986496000000000000:ℤ)
    else
      (988364074141213636667359449474662400000000000000:ℤ))
    else
      (if j.val < 64 then
      (24709101853530340916683986236866560000000000000000:ℤ)
    else
      (if j.val < 65 then
      (617727546338258522917099655921664000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow20 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (15625:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))
    else
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (6103515625:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-178362777600:ℤ)
    else
      (-4459069440000:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-111476736000000:ℤ)
    else
      (-2786918400000000:ℤ))
    else
      (if j.val < 19 then
      (-69672960000000000:ℤ)
    else
      (-1741824000000000000:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-43545600000000000000:ℤ)
    else
      (-1088640000000000000000:ℤ))
    else
      (if j.val < 23 then
      (-27216000000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (1272531217327482470400:ℤ)
    else
      (31813280433187061760000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (795332010829676544000000:ℤ)
    else
      (19883300270741913600000000:ℤ))
    else
      (if j.val < 31 then
      (497082506768547840000000000:ℤ)
    else
      (if j.val < 32 then
      (12427062669213696000000000000:ℤ)
    else
      (310676566730342400000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (7766914168258560000000000000000:ℤ)
    else
      (194172854206464000000000000000000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-226972202505239022235853783040000:ℤ))
    else
      (if j.val < 40 then
      (-5674305062630975555896344576000000:ℤ)
    else
      (-141857626565774388897408614400000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-3546440664144359722435215360000000000:ℤ)
    else
      (-88661016603608993060880384000000000000:ℤ))
    else
      (if j.val < 44 then
      (-2216525415090224826522009600000000000000:ℤ)
    else
      (-55413135377255620663050240000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-1385328384431390516576256000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (1619335699072964422315801722019286876160000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (40483392476824110557895043050482171904000000:ℤ)
    else
      (1012084811920602763947376076262054297600000000:ℤ))
    else
      (if j.val < 52 then
      (25302120298015069098684401906551357440000000000:ℤ)
    else
      (632553007450376727467110047663783936000000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (15813825186259418186677751191594598400000000000000:ℤ)
    else
      (395345629656485454666943779789864960000000000000000:ℤ))
    else
      (if j.val < 56 then
      (9883640741412136366673594494746624000000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-288829213153491679430225819510223088003124822016000000:ℤ))
    else
      (if j.val < 60 then
      (-7220730328837291985755645487755577200078120550400000000:ℤ)
    else
      (-180518258220932299643891137193889430001953013760000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-4512956455523307491097278429847235750048825344000000000000:ℤ)
    else
      (-112823911388082687277431960746180893751220633600000000000000:ℤ))
    else
      (if j.val < 64 then
      (-2820597784702067181935799018654522343780515840000000000000000:ℤ)
    else
      (if j.val < 65 then
      (-70514944617551679548394975466363058594512896000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow21 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (15625:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))
    else
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (6103515625:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (100:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (2500:ℤ)
    else
      (62500:ℤ))
    else
      (if j.val < 15 then
      (44590694400:ℤ)
    else
      (1114767360000:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (27869184000000:ℤ)
    else
      (696729600000000:ℤ))
    else
      (if j.val < 19 then
      (17418240000000000:ℤ)
    else
      (435456000000000000:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (10886400000000000000:ℤ)
    else
      (272160000000000000000:ℤ))
    else
      (if j.val < 23 then
      (6804000000000000000000:ℤ)
    else
      (178362777600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (4459069440000:ℤ)
    else
      (111476736000000:ℤ))
    else
      (if j.val < 27 then
      (79533201082967654400:ℤ)
    else
      (1988330027074191360000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (49708250676854784000000:ℤ)
    else
      (1242706266921369600000000:ℤ))
    else
      (if j.val < 31 then
      (31067656673034240000000000:ℤ)
    else
      (if j.val < 32 then
      (776691416825856000000000000:ℤ)
    else
      (19417285420646400000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (485432135516160000000000000000:ℤ)
    else
      (12135803387904000000000000000000:ℤ))
    else
      (if j.val < 36 then
      (318132804331870617600:ℤ)
    else
      (7953320108296765440000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (198833002707419136000000:ℤ)
    else
      (3546440664144359722435215360000:ℤ))
    else
      (if j.val < 40 then
      (88661016603608993060880384000000:ℤ)
    else
      (2216525415090224826522009600000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (55413135377255620663050240000000000:ℤ)
    else
      (1385328384431390516576256000000000000:ℤ))
    else
      (if j.val < 44 then
      (34633209610784762914406400000000000000:ℤ)
    else
      (865830240269619072860160000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (21645756006740476821504000000000000000000:ℤ)
    else
      (14185762656577438889740861440000:ℤ))
    else
      (if j.val < 48 then
      (354644066414435972243521536000000:ℤ)
    else
      (6325530074503767274671100476637839360000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (158138251862594181866777511915945984000000:ℤ)
    else
      (3953456296564854546669437797898649600000000:ℤ))
    else
      (if j.val < 52 then
      (98836407414121363666735944947466240000000000:ℤ)
    else
      (2470910185353034091668398623686656000000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (61772754633825852291709965592166400000000000000:ℤ)
    else
      (1544318865845646307292749139804160000000000000000:ℤ))
    else
      (if j.val < 56 then
      (38607971646141157682318728495104000000000000000000:ℤ)
    else
      (25302120298015069098684401906551357440000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (632553007450376727467110047663783936000000:ℤ)
    else
      (282059778470206718193579901865452234378051584000000:ℤ))
    else
      (if j.val < 60 then
      (7051494461755167954839497546636305859451289600000000:ℤ)
    else
      (176287361543879198870987438665907646486282240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (4407184038596979971774685966647691162157056000000000000:ℤ)
    else
      (110179600964924499294367149166192279053926400000000000000:ℤ))
    else
      (if j.val < 64 then
      (2754490024123112482359178729154806976348160000000000000000:ℤ)
    else
      (if j.val < 65 then
      (68862250603077812058979468228870174408704000000000000000000:ℤ)
    else
      (1128239113880826872774319607461808937512206336000000:ℤ))))))))
def rowRow22 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (5:ℤ)
    else
      (125:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (3125:ℤ)
    else
      (78125:ℤ))
    else
      (if j.val < 19 then
      (1953125:ℤ)
    else
      (48828125:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (1220703125:ℤ)
    else
      (30517578125:ℤ))
    else
      (if j.val < 23 then
      (762939453125:ℤ)
    else
      (20:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (500:ℤ)
    else
      (12500:ℤ))
    else
      (if j.val < 27 then
      (17836277760:ℤ)
    else
      (445906944000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (11147673600000:ℤ)
    else
      (278691840000000:ℤ))
    else
      (if j.val < 31 then
      (6967296000000000:ℤ)
    else
      (if j.val < 32 then
      (174182400000000000:ℤ)
    else
      (4354560000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (108864000000000000000:ℤ)
    else
      (2721600000000000000000:ℤ))
    else
      (if j.val < 36 then
      (71345111040:ℤ)
    else
      (1783627776000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (44590694400000:ℤ)
    else
      (1192998016244514816000:ℤ))
    else
      (if j.val < 40 then
      (29824950406112870400000:ℤ)
    else
      (745623760152821760000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (18640594003820544000000000:ℤ)
    else
      (466014850095513600000000000:ℤ))
    else
      (if j.val < 44 then
      (11650371252387840000000000000:ℤ)
    else
      (291259281309696000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (7281482032742400000000000000000:ℤ)
    else
      (4771992064978059264000:ℤ))
    else
      (if j.val < 48 then
      (119299801624451481600000:ℤ)
    else
      (2837152531315487777948172288000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (70928813282887194448704307200000:ℤ)
    else
      (1773220332072179861217607680000000:ℤ))
    else
      (if j.val < 52 then
      (44330508301804496530440192000000000:ℤ)
    else
      (1108262707545112413261004800000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (27706567688627810331525120000000000000:ℤ)
    else
      (692664192215695258288128000000000000000:ℤ))
    else
      (if j.val < 56 then
      (17316604805392381457203200000000000000000:ℤ)
    else
      (11348610125261951111792689152000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (283715253131548777794817228800000:ℤ)
    else
      (158138251862594181866777511915945984000000:ℤ))
    else
      (if j.val < 60 then
      (3953456296564854546669437797898649600000000:ℤ)
    else
      (98836407414121363666735944947466240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (2470910185353034091668398623686656000000000000:ℤ)
    else
      (61772754633825852291709965592166400000000000000:ℤ))
    else
      (if j.val < 64 then
      (1544318865845646307292749139804160000000000000000:ℤ)
    else
      (if j.val < 65 then
      (38607971646141157682318728495104000000000000000000:ℤ)
    else
      (632553007450376727467110047663783936000000:ℤ))))))))
def rowRow23 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (15625:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))
    else
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (6103515625:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (100:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (2500:ℤ)
    else
      (62500:ℤ))
    else
      (if j.val < 15 then
      (89181388800:ℤ)
    else
      (2229534720000:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (55738368000000:ℤ)
    else
      (1393459200000000:ℤ))
    else
      (if j.val < 19 then
      (34836480000000000:ℤ)
    else
      (870912000000000000:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (21772800000000000000:ℤ)
    else
      (544320000000000000000:ℤ))
    else
      (if j.val < 23 then
      (13608000000000000000000:ℤ)
    else
      (356725555200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (8918138880000:ℤ)
    else
      (222953472000000:ℤ))
    else
      (if j.val < 27 then
      (318132804331870617600:ℤ)
    else
      (7953320108296765440000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (198833002707419136000000:ℤ)
    else
      (4970825067685478400000000:ℤ))
    else
      (if j.val < 31 then
      (124270626692136960000000000:ℤ)
    else
      (if j.val < 32 then
      (3106765667303424000000000000:ℤ)
    else
      (77669141682585600000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (1941728542064640000000000000000:ℤ)
    else
      (48543213551616000000000000000000:ℤ))
    else
      (if j.val < 36 then
      (1272531217327482470400:ℤ)
    else
      (31813280433187061760000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (795332010829676544000000:ℤ)
    else
      (28371525313154877779481722880000:ℤ))
    else
      (if j.val < 40 then
      (709288132828871944487043072000000:ℤ)
    else
      (17732203320721798612176076800000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (443305083018044965304401920000000000:ℤ)
    else
      (11082627075451124132610048000000000000:ℤ))
    else
      (if j.val < 44 then
      (277065676886278103315251200000000000000:ℤ)
    else
      (6926641922156952582881280000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (173166048053923814572032000000000000000000:ℤ)
    else
      (113486101252619511117926891520000:ℤ))
    else
      (if j.val < 48 then
      (2837152531315487777948172288000000:ℤ)
    else
      (101208481192060276394737607626205429760000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (2530212029801506909868440190655135744000000:ℤ)
    else
      (63255300745037672746711004766378393600000000:ℤ))
    else
      (if j.val < 52 then
      (1581382518625941818667775119159459840000000000:ℤ)
    else
      (39534562965648545466694377978986496000000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (988364074141213636667359449474662400000000000000:ℤ)
    else
      (24709101853530340916683986236866560000000000000000:ℤ))
    else
      (if j.val < 56 then
      (617727546338258522917099655921664000000000000000000:ℤ)
    else
      (404833924768241105578950430504821719040000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (10120848119206027639473760762620542976000000:ℤ)
    else
      (9025912911046614982194556859694471500097650688000000:ℤ))
    else
      (if j.val < 60 then
      (225647822776165374554863921492361787502441267200000000:ℤ)
    else
      (5641195569404134363871598037309044687561031680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (141029889235103359096789950932726117189025792000000000000:ℤ)
    else
      (3525747230877583977419748773318152929725644800000000000000:ℤ))
    else
      (if j.val < 64 then
      (88143680771939599435493719332953823243141120000000000000000:ℤ)
    else
      (if j.val < 65 then
      (2203592019298489985887342983323845581078528000000000000000000:ℤ)
    else
      (36103651644186459928778227438777886000390602752000000:ℤ))))))))
def rowRow24 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (100:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (2500:ℤ)
    else
      (62500:ℤ))
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (178362777600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (4459069440000:ℤ)
    else
      (111476736000000:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (318132804331870617600:ℤ)
    else
      (7953320108296765440000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (198833002707419136000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (14185762656577438889740861440000:ℤ))
    else
      (if j.val < 48 then
      (354644066414435972243521536000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (25302120298015069098684401906551357440000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (632553007450376727467110047663783936000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 60 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (1128239113880826872774319607461808937512206336000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK14L3D6
