module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 20+3, integer slope 8: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK20L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 96→Col 5 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      ⟨0,0,0,by decide⟩
    else
      (if i.val < 2 then
      ⟨2,0,0,by decide⟩
    else
      ⟨4,0,0,by decide⟩))
    else
      (if i.val < 4 then
      ⟨6,0,0,by decide⟩
    else
      (if i.val < 5 then
      ⟨8,0,0,by decide⟩
    else
      ⟨10,0,0,by decide⟩)))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      ⟨12,0,0,by decide⟩
    else
      (if i.val < 8 then
      ⟨14,0,0,by decide⟩
    else
      ⟨16,0,0,by decide⟩))
    else
      (if i.val < 10 then
      ⟨18,0,0,by decide⟩
    else
      (if i.val < 11 then
      ⟨20,0,0,by decide⟩
    else
      ⟨22,0,0,by decide⟩))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      ⟨24,0,0,by decide⟩
    else
      (if i.val < 14 then
      ⟨26,0,0,by decide⟩
    else
      ⟨28,0,0,by decide⟩))
    else
      (if i.val < 16 then
      ⟨30,0,0,by decide⟩
    else
      (if i.val < 17 then
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩)))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      ⟨4,2,0,by decide⟩
    else
      (if i.val < 20 then
      ⟨6,2,0,by decide⟩
    else
      ⟨8,2,0,by decide⟩))
    else
      (if i.val < 22 then
      ⟨10,2,0,by decide⟩
    else
      (if i.val < 23 then
      ⟨12,2,0,by decide⟩
    else
      ⟨14,2,0,by decide⟩)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      ⟨1,0,1,by decide⟩
    else
      (if i.val < 26 then
      ⟨3,0,1,by decide⟩
    else
      ⟨5,0,1,by decide⟩))
    else
      (if i.val < 28 then
      ⟨7,0,1,by decide⟩
    else
      (if i.val < 29 then
      ⟨9,0,1,by decide⟩
    else
      ⟨11,0,1,by decide⟩)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      ⟨13,0,1,by decide⟩
    else
      (if i.val < 32 then
      ⟨15,0,1,by decide⟩
    else
      ⟨17,0,1,by decide⟩))
    else
      (if i.val < 34 then
      ⟨19,0,1,by decide⟩
    else
      (if i.val < 35 then
      ⟨21,0,1,by decide⟩
    else
      ⟨23,0,1,by decide⟩))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      ⟨25,0,1,by decide⟩
    else
      (if i.val < 38 then
      ⟨27,0,1,by decide⟩
    else
      ⟨1,2,1,by decide⟩))
    else
      (if i.val < 40 then
      ⟨3,2,1,by decide⟩
    else
      (if i.val < 41 then
      ⟨5,2,1,by decide⟩
    else
      ⟨7,2,1,by decide⟩)))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      ⟨9,2,1,by decide⟩
    else
      (if i.val < 44 then
      ⟨11,2,1,by decide⟩
    else
      ⟨0,0,2,by decide⟩))
    else
      (if i.val < 46 then
      ⟨2,0,2,by decide⟩
    else
      (if i.val < 47 then
      ⟨4,0,2,by decide⟩
    else
      ⟨6,0,2,by decide⟩))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      ⟨8,0,2,by decide⟩
    else
      (if i.val < 50 then
      ⟨10,0,2,by decide⟩
    else
      ⟨12,0,2,by decide⟩))
    else
      (if i.val < 52 then
      ⟨14,0,2,by decide⟩
    else
      (if i.val < 53 then
      ⟨16,0,2,by decide⟩
    else
      ⟨18,0,2,by decide⟩)))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      ⟨20,0,2,by decide⟩
    else
      (if i.val < 56 then
      ⟨22,0,2,by decide⟩
    else
      ⟨24,0,2,by decide⟩))
    else
      (if i.val < 58 then
      ⟨0,2,2,by decide⟩
    else
      (if i.val < 59 then
      ⟨2,2,2,by decide⟩
    else
      ⟨4,2,2,by decide⟩))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      ⟨6,2,2,by decide⟩
    else
      (if i.val < 62 then
      ⟨8,2,2,by decide⟩
    else
      ⟨1,0,3,by decide⟩))
    else
      (if i.val < 64 then
      ⟨3,0,3,by decide⟩
    else
      (if i.val < 65 then
      ⟨5,0,3,by decide⟩
    else
      ⟨7,0,3,by decide⟩)))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      ⟨9,0,3,by decide⟩
    else
      (if i.val < 68 then
      ⟨11,0,3,by decide⟩
    else
      ⟨13,0,3,by decide⟩))
    else
      (if i.val < 70 then
      ⟨15,0,3,by decide⟩
    else
      (if i.val < 71 then
      ⟨17,0,3,by decide⟩
    else
      ⟨19,0,3,by decide⟩)))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      ⟨21,0,3,by decide⟩
    else
      (if i.val < 74 then
      ⟨1,2,3,by decide⟩
    else
      ⟨3,2,3,by decide⟩))
    else
      (if i.val < 76 then
      ⟨5,2,3,by decide⟩
    else
      (if i.val < 77 then
      ⟨0,0,4,by decide⟩
    else
      ⟨2,0,4,by decide⟩)))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      ⟨4,0,4,by decide⟩
    else
      (if i.val < 80 then
      ⟨6,0,4,by decide⟩
    else
      ⟨8,0,4,by decide⟩))
    else
      (if i.val < 82 then
      ⟨10,0,4,by decide⟩
    else
      (if i.val < 83 then
      ⟨12,0,4,by decide⟩
    else
      ⟨14,0,4,by decide⟩))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      ⟨16,0,4,by decide⟩
    else
      (if i.val < 86 then
      ⟨18,0,4,by decide⟩
    else
      ⟨0,2,4,by decide⟩))
    else
      (if i.val < 88 then
      ⟨2,2,4,by decide⟩
    else
      (if i.val < 89 then
      ⟨1,0,5,by decide⟩
    else
      ⟨3,0,5,by decide⟩)))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      ⟨5,0,5,by decide⟩
    else
      (if i.val < 92 then
      ⟨7,0,5,by decide⟩
    else
      ⟨9,0,5,by decide⟩))
    else
      (if i.val < 94 then
      ⟨11,0,5,by decide⟩
    else
      (if i.val < 95 then
      ⟨13,0,5,by decide⟩
    else
      ⟨15,0,5,by decide⟩)))))))
def rowRow0 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 10 then
      (1:ℤ)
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
      (0:ℤ)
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
      (172598092627968000:ℤ)
    else
      (if j.val < 26 then
      (172598092627968000:ℤ)
    else
      (172598092627968000:ℤ)))
    else
      (if j.val < 28 then
      (172598092627968000:ℤ)
    else
      (if j.val < 29 then
      (172598092627968000:ℤ)
    else
      (172598092627968000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (172598092627968000:ℤ)
    else
      (if j.val < 32 then
      (172598092627968000:ℤ)
    else
      (172598092627968000:ℤ)))
    else
      (if j.val < 34 then
      (172598092627968000:ℤ)
    else
      (if j.val < 35 then
      (172598092627968000:ℤ)
    else
      (172598092627968000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (172598092627968000:ℤ)
    else
      (if j.val < 38 then
      (172598092627968000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))
    else
      (if j.val < 46 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 47 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 50 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))
    else
      (if j.val < 52 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 53 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 56 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (5141714711696476633737133627755639689183232000000000:ℤ)))
    else
      (if j.val < 64 then
      (5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 65 then
      (5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (5141714711696476633737133627755639689183232000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 68 then
      (5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (5141714711696476633737133627755639689183232000000000:ℤ)))
    else
      (if j.val < 70 then
      (5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 71 then
      (5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (5141714711696476633737133627755639689183232000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (if j.val < 80 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)))
    else
      (if j.val < 82 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (if j.val < 83 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (if j.val < 86 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (if j.val < 92 then
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (if j.val < 95 then
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ))))))))
def rowRow1 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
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
      (1:ℤ)
    else
      (if j.val < 26 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 28 then
      (1:ℤ)
    else
      (if j.val < 29 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (1:ℤ)
    else
      (if j.val < 32 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 34 then
      (1:ℤ)
    else
      (if j.val < 35 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1:ℤ)
    else
      (if j.val < 38 then
      (1:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (345196185255936000:ℤ)))
    else
      (if j.val < 46 then
      (345196185255936000:ℤ)
    else
      (if j.val < 47 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (345196185255936000:ℤ)
    else
      (if j.val < 50 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ)))
    else
      (if j.val < 52 then
      (345196185255936000:ℤ)
    else
      (if j.val < 53 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (345196185255936000:ℤ)
    else
      (if j.val < 56 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (89370304736437865005367427072000000:ℤ)))
    else
      (if j.val < 64 then
      (89370304736437865005367427072000000:ℤ)
    else
      (if j.val < 65 then
      (89370304736437865005367427072000000:ℤ)
    else
      (89370304736437865005367427072000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (89370304736437865005367427072000000:ℤ)
    else
      (if j.val < 68 then
      (89370304736437865005367427072000000:ℤ)
    else
      (89370304736437865005367427072000000:ℤ)))
    else
      (if j.val < 70 then
      (89370304736437865005367427072000000:ℤ)
    else
      (if j.val < 71 then
      (89370304736437865005367427072000000:ℤ)
    else
      (89370304736437865005367427072000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (89370304736437865005367427072000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (20566858846785906534948534511022558756732928000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (if j.val < 80 then
      (20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (20566858846785906534948534511022558756732928000000000:ℤ)))
    else
      (if j.val < 82 then
      (20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (if j.val < 83 then
      (20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (20566858846785906534948534511022558756732928000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (if j.val < 86 then
      (20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ)
    else
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ)
    else
      (if j.val < 92 then
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ)
    else
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ)))
    else
      (if j.val < 94 then
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ)
    else
      (if j.val < 95 then
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ)
    else
      (4437250760379871270901125662171509912734762129651799162880000000000000:ℤ))))))))
def rowRow2 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 10 then
      (1:ℤ)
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
      (0:ℤ)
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
      (345196185255936000:ℤ)
    else
      (if j.val < 26 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ)))
    else
      (if j.val < 28 then
      (345196185255936000:ℤ)
    else
      (if j.val < 29 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (345196185255936000:ℤ)
    else
      (if j.val < 32 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ)))
    else
      (if j.val < 34 then
      (345196185255936000:ℤ)
    else
      (if j.val < 35 then
      (345196185255936000:ℤ)
    else
      (345196185255936000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (345196185255936000:ℤ)
    else
      (if j.val < 38 then
      (345196185255936000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (119160406315250486673823236096000000:ℤ)))
    else
      (if j.val < 46 then
      (119160406315250486673823236096000000:ℤ)
    else
      (if j.val < 47 then
      (119160406315250486673823236096000000:ℤ)
    else
      (119160406315250486673823236096000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (119160406315250486673823236096000000:ℤ)
    else
      (if j.val < 50 then
      (119160406315250486673823236096000000:ℤ)
    else
      (119160406315250486673823236096000000:ℤ)))
    else
      (if j.val < 52 then
      (119160406315250486673823236096000000:ℤ)
    else
      (if j.val < 53 then
      (119160406315250486673823236096000000:ℤ)
    else
      (119160406315250486673823236096000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (119160406315250486673823236096000000:ℤ)
    else
      (if j.val < 56 then
      (119160406315250486673823236096000000:ℤ)
    else
      (119160406315250486673823236096000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (41133717693571813069897069022045117513465856000000000:ℤ)))
    else
      (if j.val < 64 then
      (41133717693571813069897069022045117513465856000000000:ℤ)
    else
      (if j.val < 65 then
      (41133717693571813069897069022045117513465856000000000:ℤ)
    else
      (41133717693571813069897069022045117513465856000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (41133717693571813069897069022045117513465856000000000:ℤ)
    else
      (if j.val < 68 then
      (41133717693571813069897069022045117513465856000000000:ℤ)
    else
      (41133717693571813069897069022045117513465856000000000:ℤ)))
    else
      (if j.val < 70 then
      (41133717693571813069897069022045117513465856000000000:ℤ)
    else
      (if j.val < 71 then
      (41133717693571813069897069022045117513465856000000000:ℤ)
    else
      (41133717693571813069897069022045117513465856000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (41133717693571813069897069022045117513465856000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (if j.val < 80 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)))
    else
      (if j.val < 82 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (if j.val < 83 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (if j.val < 86 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ)
    else
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ)
    else
      (if j.val < 92 then
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ)
    else
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ)
    else
      (if j.val < 95 then
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ)
    else
      (4901510513622825357167209038004974512125601168204673695446183946722738176000000000000000:ℤ))))))))
def rowRow3 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 10 then
      (1:ℤ)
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
      (4:ℤ)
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
      (4:ℤ)))
    else
      (if j.val < 22 then
      (4:ℤ)
    else
      (if j.val < 23 then
      (4:ℤ)
    else
      (4:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-86299046313984000:ℤ)
    else
      (if j.val < 26 then
      (-86299046313984000:ℤ)
    else
      (-86299046313984000:ℤ)))
    else
      (if j.val < 28 then
      (-86299046313984000:ℤ)
    else
      (if j.val < 29 then
      (-86299046313984000:ℤ)
    else
      (-86299046313984000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-86299046313984000:ℤ)
    else
      (if j.val < 32 then
      (-86299046313984000:ℤ)
    else
      (-86299046313984000:ℤ)))
    else
      (if j.val < 34 then
      (-86299046313984000:ℤ)
    else
      (if j.val < 35 then
      (-86299046313984000:ℤ)
    else
      (-86299046313984000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-86299046313984000:ℤ)
    else
      (if j.val < 38 then
      (-86299046313984000:ℤ)
    else
      (-345196185255936000:ℤ)))
    else
      (if j.val < 40 then
      (-345196185255936000:ℤ)
    else
      (if j.val < 41 then
      (-345196185255936000:ℤ)
    else
      (-345196185255936000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-345196185255936000:ℤ)
    else
      (if j.val < 44 then
      (-345196185255936000:ℤ)
    else
      (7447525394703155417113952256000000:ℤ)))
    else
      (if j.val < 46 then
      (7447525394703155417113952256000000:ℤ)
    else
      (if j.val < 47 then
      (7447525394703155417113952256000000:ℤ)
    else
      (7447525394703155417113952256000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (7447525394703155417113952256000000:ℤ)
    else
      (if j.val < 50 then
      (7447525394703155417113952256000000:ℤ)
    else
      (7447525394703155417113952256000000:ℤ)))
    else
      (if j.val < 52 then
      (7447525394703155417113952256000000:ℤ)
    else
      (if j.val < 53 then
      (7447525394703155417113952256000000:ℤ)
    else
      (7447525394703155417113952256000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (7447525394703155417113952256000000:ℤ)
    else
      (if j.val < 56 then
      (7447525394703155417113952256000000:ℤ)
    else
      (7447525394703155417113952256000000:ℤ)))
    else
      (if j.val < 58 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 59 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 62 then
      (29790101578812621668455809024000000:ℤ)
    else
      (-642714338962059579217141703469454961147904000000000:ℤ)))
    else
      (if j.val < 64 then
      (-642714338962059579217141703469454961147904000000000:ℤ)
    else
      (if j.val < 65 then
      (-642714338962059579217141703469454961147904000000000:ℤ)
    else
      (-642714338962059579217141703469454961147904000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-642714338962059579217141703469454961147904000000000:ℤ)
    else
      (if j.val < 68 then
      (-642714338962059579217141703469454961147904000000000:ℤ)
    else
      (-642714338962059579217141703469454961147904000000000:ℤ)))
    else
      (if j.val < 70 then
      (-642714338962059579217141703469454961147904000000000:ℤ)
    else
      (if j.val < 71 then
      (-642714338962059579217141703469454961147904000000000:ℤ)
    else
      (-642714338962059579217141703469454961147904000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-642714338962059579217141703469454961147904000000000:ℤ)
    else
      (if j.val < 74 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (-2570857355848238316868566813877819844591616000000000:ℤ)))
    else
      (if j.val < 76 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (if j.val < 77 then
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)
    else
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)
    else
      (if j.val < 80 then
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)
    else
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)))
    else
      (if j.val < 82 then
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)
    else
      (if j.val < 83 then
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)
    else
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)
    else
      (if j.val < 86 then
      (55465634504748390886264070777143873909184526620647489536000000000000:ℤ)
    else
      (221862538018993563545056283108575495636738106482589958144000000000000:ℤ)))
    else
      (if j.val < 88 then
      (221862538018993563545056283108575495636738106482589958144000000000000:ℤ)
    else
      (if j.val < 89 then
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ)
    else
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ)
    else
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ)
    else
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ))))))))
def rowRow4 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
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
      (1:ℤ)
    else
      (if j.val < 26 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 28 then
      (1:ℤ)
    else
      (if j.val < 29 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (1:ℤ)
    else
      (if j.val < 32 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 34 then
      (1:ℤ)
    else
      (if j.val < 35 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1:ℤ)
    else
      (if j.val < 38 then
      (1:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 40 then
      (4:ℤ)
    else
      (if j.val < 41 then
      (4:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (4:ℤ)
    else
      (if j.val < 44 then
      (4:ℤ)
    else
      (-172598092627968000:ℤ)))
    else
      (if j.val < 46 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 47 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 50 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ)))
    else
      (if j.val < 52 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 53 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 56 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ)))
    else
      (if j.val < 58 then
      (-690392370511872000:ℤ)
    else
      (if j.val < 59 then
      (-690392370511872000:ℤ)
    else
      (-690392370511872000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (-690392370511872000:ℤ)
    else
      (if j.val < 62 then
      (-690392370511872000:ℤ)
    else
      (22342576184109466251341856768000000:ℤ)))
    else
      (if j.val < 64 then
      (22342576184109466251341856768000000:ℤ)
    else
      (if j.val < 65 then
      (22342576184109466251341856768000000:ℤ)
    else
      (22342576184109466251341856768000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (22342576184109466251341856768000000:ℤ)
    else
      (if j.val < 68 then
      (22342576184109466251341856768000000:ℤ)
    else
      (22342576184109466251341856768000000:ℤ)))
    else
      (if j.val < 70 then
      (22342576184109466251341856768000000:ℤ)
    else
      (if j.val < 71 then
      (22342576184109466251341856768000000:ℤ)
    else
      (22342576184109466251341856768000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (22342576184109466251341856768000000:ℤ)
    else
      (if j.val < 74 then
      (89370304736437865005367427072000000:ℤ)
    else
      (89370304736437865005367427072000000:ℤ)))
    else
      (if j.val < 76 then
      (89370304736437865005367427072000000:ℤ)
    else
      (if j.val < 77 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (-2570857355848238316868566813877819844591616000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (if j.val < 80 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (-2570857355848238316868566813877819844591616000000000:ℤ)))
    else
      (if j.val < 82 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (if j.val < 83 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (-2570857355848238316868566813877819844591616000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (if j.val < 86 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (-10283429423392953267474267255511279378366464000000000:ℤ)))
    else
      (if j.val < 88 then
      (-10283429423392953267474267255511279378366464000000000:ℤ)
    else
      (if j.val < 89 then
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ)
    else
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ)
    else
      (if j.val < 92 then
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ)
    else
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ)))
    else
      (if j.val < 94 then
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ)
    else
      (if j.val < 95 then
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ)
    else
      (277328172523741954431320353885719369545922633103237447680000000000000:ℤ))))))))
def rowRow5 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 10 then
      (1:ℤ)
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
      (4:ℤ)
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
      (4:ℤ)))
    else
      (if j.val < 22 then
      (4:ℤ)
    else
      (if j.val < 23 then
      (4:ℤ)
    else
      (4:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 26 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ)))
    else
      (if j.val < 28 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 29 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 32 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ)))
    else
      (if j.val < 34 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 35 then
      (-172598092627968000:ℤ)
    else
      (-172598092627968000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-172598092627968000:ℤ)
    else
      (if j.val < 38 then
      (-172598092627968000:ℤ)
    else
      (-690392370511872000:ℤ)))
    else
      (if j.val < 40 then
      (-690392370511872000:ℤ)
    else
      (if j.val < 41 then
      (-690392370511872000:ℤ)
    else
      (-690392370511872000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-690392370511872000:ℤ)
    else
      (if j.val < 44 then
      (-690392370511872000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))
    else
      (if j.val < 46 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 47 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 50 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))
    else
      (if j.val < 52 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 53 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 56 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))
    else
      (if j.val < 58 then
      (119160406315250486673823236096000000:ℤ)
    else
      (if j.val < 59 then
      (119160406315250486673823236096000000:ℤ)
    else
      (119160406315250486673823236096000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (119160406315250486673823236096000000:ℤ)
    else
      (if j.val < 62 then
      (119160406315250486673823236096000000:ℤ)
    else
      (-5141714711696476633737133627755639689183232000000000:ℤ)))
    else
      (if j.val < 64 then
      (-5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 65 then
      (-5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (-5141714711696476633737133627755639689183232000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 68 then
      (-5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (-5141714711696476633737133627755639689183232000000000:ℤ)))
    else
      (if j.val < 70 then
      (-5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 71 then
      (-5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (-5141714711696476633737133627755639689183232000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-5141714711696476633737133627755639689183232000000000:ℤ)
    else
      (if j.val < 74 then
      (-20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (-20566858846785906534948534511022558756732928000000000:ℤ)))
    else
      (if j.val < 76 then
      (-20566858846785906534948534511022558756732928000000000:ℤ)
    else
      (if j.val < 77 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (if j.val < 80 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)))
    else
      (if j.val < 82 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (if j.val < 83 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (if j.val < 86 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (3549800608303897016720900529737207930187809703721439330304000000000000:ℤ)))
    else
      (if j.val < 88 then
      (3549800608303897016720900529737207930187809703721439330304000000000000:ℤ)
    else
      (if j.val < 89 then
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (-153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ))))))))
def rowRow6 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (4:ℤ)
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
      (4:ℤ)))
    else
      (if j.val < 22 then
      (4:ℤ)
    else
      (if j.val < 23 then
      (4:ℤ)
    else
      (4:ℤ))))))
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
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (-345196185255936000:ℤ)))
    else
      (if j.val < 40 then
      (-345196185255936000:ℤ)
    else
      (if j.val < 41 then
      (-345196185255936000:ℤ)
    else
      (-345196185255936000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-345196185255936000:ℤ)
    else
      (if j.val < 44 then
      (-345196185255936000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 59 then
      (29790101578812621668455809024000000:ℤ)
    else
      (29790101578812621668455809024000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (29790101578812621668455809024000000:ℤ)
    else
      (if j.val < 62 then
      (29790101578812621668455809024000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (if j.val < 74 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (-2570857355848238316868566813877819844591616000000000:ℤ)))
    else
      (if j.val < 76 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (0:ℤ)
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (221862538018993563545056283108575495636738106482589958144000000000000:ℤ)))
    else
      (if j.val < 88 then
      (221862538018993563545056283108575495636738106482589958144000000000000:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (if j.val < 92 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (if j.val < 95 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow7 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (2:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 4 then
      (6:ℤ)
    else
      (if j.val < 5 then
      (8:ℤ)
    else
      (10:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (12:ℤ)
    else
      (if j.val < 8 then
      (14:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 10 then
      (18:ℤ)
    else
      (if j.val < 11 then
      (20:ℤ)
    else
      (22:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (24:ℤ)
    else
      (if j.val < 14 then
      (26:ℤ)
    else
      (28:ℤ)))
    else
      (if j.val < 16 then
      (30:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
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
      (172598092627968000:ℤ)
    else
      (if j.val < 26 then
      (517794277883904000:ℤ)
    else
      (862990463139840000:ℤ)))
    else
      (if j.val < 28 then
      (1208186648395776000:ℤ)
    else
      (if j.val < 29 then
      (1553382833651712000:ℤ)
    else
      (1898579018907648000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (2243775204163584000:ℤ)
    else
      (if j.val < 32 then
      (2588971389419520000:ℤ)
    else
      (2934167574675456000:ℤ)))
    else
      (if j.val < 34 then
      (3279363759931392000:ℤ)
    else
      (if j.val < 35 then
      (3624559945187328000:ℤ)
    else
      (3969756130443264000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4314952315699200000:ℤ)
    else
      (if j.val < 38 then
      (4660148500955136000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (59580203157625243336911618048000000:ℤ)
    else
      (if j.val < 47 then
      (119160406315250486673823236096000000:ℤ)
    else
      (178740609472875730010734854144000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (238320812630500973347646472192000000:ℤ)
    else
      (if j.val < 50 then
      (297901015788126216684558090240000000:ℤ)
    else
      (357481218945751460021469708288000000:ℤ)))
    else
      (if j.val < 52 then
      (417061422103376703358381326336000000:ℤ)
    else
      (if j.val < 53 then
      (476641625261001946695292944384000000:ℤ)
    else
      (536221828418627190032204562432000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (595802031576252433369116180480000000:ℤ)
    else
      (if j.val < 56 then
      (655382234733877676706027798528000000:ℤ)
    else
      (714962437891502920042939416576000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (5141714711696476633737133627755639689183232000000000:ℤ)))
    else
      (if j.val < 64 then
      (15425144135089429901211400883266919067549696000000000:ℤ)
    else
      (if j.val < 65 then
      (25708573558482383168685668138778198445916160000000000:ℤ)
    else
      (35992002981875336436159935394289477824282624000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (46275432405268289703634202649800757202649088000000000:ℤ)
    else
      (if j.val < 68 then
      (56558861828661242971108469905312036581015552000000000:ℤ)
    else
      (66842291252054196238582737160823315959382016000000000:ℤ)))
    else
      (if j.val < 70 then
      (77125720675447149506057004416334595337748480000000000:ℤ)
    else
      (if j.val < 71 then
      (87409150098840102773531271671845874716114944000000000:ℤ)
    else
      (97692579522233056041005538927357154094481408000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (107976008945626009308479806182868433472847872000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (1774900304151948508360450264868603965093904851860719665152000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (3549800608303897016720900529737207930187809703721439330304000000000000:ℤ)
    else
      (if j.val < 80 then
      (5324700912455845525081350794605811895281714555582158995456000000000000:ℤ)
    else
      (7099601216607794033441801059474415860375619407442878660608000000000000:ℤ)))
    else
      (if j.val < 82 then
      (8874501520759742541802251324343019825469524259303598325760000000000000:ℤ)
    else
      (if j.val < 83 then
      (10649401824911691050162701589211623790563429111164317990912000000000000:ℤ)
    else
      (12424302129063639558523151854080227755657333963025037656064000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (14199202433215588066883602118948831720751238814885757321216000000000000:ℤ)
    else
      (if j.val < 86 then
      (15974102737367536575244052383817435685845143666746476986368000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (153172203550713292411475282437655453503925036506396052982693248335085568000000000000000:ℤ)
    else
      (459516610652139877234425847312966360511775109519188158948079745005256704000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (765861017753566462057376412188277267519625182531980264913466241675427840000000000000000:ℤ)
    else
      (if j.val < 92 then
      (1072205424854993046880326977063588174527475255544772370878852738345598976000000000000000:ℤ)
    else
      (1378549831956419631703277541938899081535325328557564476844239235015770112000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (1684894239057846216526228106814209988543175401570356582809625731685941248000000000000000:ℤ)
    else
      (if j.val < 95 then
      (1991238646159272801349178671689520895551025474583148688775012228356112384000000000000000:ℤ)
    else
      (2297583053260699386172129236564831802558875547595940794740398725026283520000000000000000:ℤ))))))))
def rowRow8 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (2:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 4 then
      (6:ℤ)
    else
      (if j.val < 5 then
      (8:ℤ)
    else
      (10:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (12:ℤ)
    else
      (if j.val < 8 then
      (14:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 10 then
      (18:ℤ)
    else
      (if j.val < 11 then
      (20:ℤ)
    else
      (22:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (24:ℤ)
    else
      (if j.val < 14 then
      (26:ℤ)
    else
      (28:ℤ)))
    else
      (if j.val < 16 then
      (30:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (8:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (16:ℤ)
    else
      (if j.val < 20 then
      (24:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 22 then
      (40:ℤ)
    else
      (if j.val < 23 then
      (48:ℤ)
    else
      (56:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-86299046313984000:ℤ)
    else
      (if j.val < 26 then
      (-258897138941952000:ℤ)
    else
      (-431495231569920000:ℤ)))
    else
      (if j.val < 28 then
      (-604093324197888000:ℤ)
    else
      (if j.val < 29 then
      (-776691416825856000:ℤ)
    else
      (-949289509453824000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-1121887602081792000:ℤ)
    else
      (if j.val < 32 then
      (-1294485694709760000:ℤ)
    else
      (-1467083787337728000:ℤ)))
    else
      (if j.val < 34 then
      (-1639681879965696000:ℤ)
    else
      (if j.val < 35 then
      (-1812279972593664000:ℤ)
    else
      (-1984878065221632000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-2157476157849600000:ℤ)
    else
      (if j.val < 38 then
      (-2330074250477568000:ℤ)
    else
      (-345196185255936000:ℤ)))
    else
      (if j.val < 40 then
      (-1035588555767808000:ℤ)
    else
      (if j.val < 41 then
      (-1725980926279680000:ℤ)
    else
      (-2416373296791552000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-3106765667303424000:ℤ)
    else
      (if j.val < 44 then
      (-3797158037815296000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (14895050789406310834227904512000000:ℤ)
    else
      (if j.val < 47 then
      (29790101578812621668455809024000000:ℤ)
    else
      (44685152368218932502683713536000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (59580203157625243336911618048000000:ℤ)
    else
      (if j.val < 50 then
      (74475253947031554171139522560000000:ℤ)
    else
      (89370304736437865005367427072000000:ℤ)))
    else
      (if j.val < 52 then
      (104265355525844175839595331584000000:ℤ)
    else
      (if j.val < 53 then
      (119160406315250486673823236096000000:ℤ)
    else
      (134055457104656797508051140608000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (148950507894063108342279045120000000:ℤ)
    else
      (if j.val < 56 then
      (163845558683469419176506949632000000:ℤ)
    else
      (178740609472875730010734854144000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (59580203157625243336911618048000000:ℤ)
    else
      (119160406315250486673823236096000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (178740609472875730010734854144000000:ℤ)
    else
      (if j.val < 62 then
      (238320812630500973347646472192000000:ℤ)
    else
      (-642714338962059579217141703469454961147904000000000:ℤ)))
    else
      (if j.val < 64 then
      (-1928143016886178737651425110408364883443712000000000:ℤ)
    else
      (if j.val < 65 then
      (-3213571694810297896085708517347274805739520000000000:ℤ)
    else
      (-4499000372734417054519991924286184728035328000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-5784429050658536212954275331225094650331136000000000:ℤ)
    else
      (if j.val < 68 then
      (-7069857728582655371388558738164004572626944000000000:ℤ)
    else
      (-8355286406506774529822842145102914494922752000000000:ℤ)))
    else
      (if j.val < 70 then
      (-9640715084430893688257125552041824417218560000000000:ℤ)
    else
      (if j.val < 71 then
      (-10926143762355012846691408958980734339514368000000000:ℤ)
    else
      (-12211572440279132005125692365919644261810176000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-13497001118203251163559975772858554184105984000000000:ℤ)
    else
      (if j.val < 74 then
      (-2570857355848238316868566813877819844591616000000000:ℤ)
    else
      (-7712572067544714950605700441633459533774848000000000:ℤ)))
    else
      (if j.val < 76 then
      (-12854286779241191584342834069389099222958080000000000:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (110931269009496781772528141554287747818369053241294979072000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (221862538018993563545056283108575495636738106482589958144000000000000:ℤ)
    else
      (if j.val < 80 then
      (332793807028490345317584424662863243455107159723884937216000000000000:ℤ)
    else
      (443725076037987127090112566217150991273476212965179916288000000000000:ℤ)))
    else
      (if j.val < 82 then
      (554656345047483908862640707771438739091845266206474895360000000000000:ℤ)
    else
      (if j.val < 83 then
      (665587614056980690635168849325726486910214319447769874432000000000000:ℤ)
    else
      (776518883066477472407696990880014234728583372689064853504000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (887450152075974254180225132434301982546952425930359832576000000000000:ℤ)
    else
      (if j.val < 86 then
      (998381421085471035952753273988589730365321479171654811648000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (443725076037987127090112566217150991273476212965179916288000000000000:ℤ)
    else
      (if j.val < 89 then
      (-4786631360959790387858602576176732921997657390824876655709164010471424000000000000000:ℤ)
    else
      (-14359894082879371163575807728530198765992972172474629967127492031414272000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-23933156804798951939293012880883664609988286954124383278545820052357120000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-33506419526718532715010218033237130453983601735774136589964148073299968000000000000000:ℤ)
    else
      (-43079682248638113490727423185590596297978916517423889901382476094242816000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-52652944970557694266444628337944062141974231299073643212800804115185664000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-62226207692477275042161833490297527985969546080723396524219132136128512000000000000000:ℤ)
    else
      (-71799470414396855817879038642650993829964860862373149835637460157071360000000000000000:ℤ))))))))
def rowRow9 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (531441:ℤ)
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 10 then
      (387420489:ℤ)
    else
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (282429536481:ℤ)
    else
      (if j.val < 14 then
      (2541865828329:ℤ)
    else
      (22876792454961:ℤ)))
    else
      (if j.val < 16 then
      (205891132094649:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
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
      (-632859672969216000:ℤ)
    else
      (if j.val < 26 then
      (-5695737056722944000:ℤ)
    else
      (-51261633510506496000:ℤ)))
    else
      (if j.val < 28 then
      (-461354701594558464000:ℤ)
    else
      (if j.val < 29 then
      (-4152192314351026176000:ℤ)
    else
      (-37369730829159235584000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-336327577462433120256000:ℤ)
    else
      (if j.val < 32 then
      (-3026948197161898082304000:ℤ)
    else
      (-27242533774457082740736000:ℤ)))
    else
      (if j.val < 34 then
      (-245182803970113744666624000:ℤ)
    else
      (if j.val < 35 then
      (-2206645235731023701999616000:ℤ)
    else
      (-19859807121579213317996544000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-178738264094212919861968896000:ℤ)
    else
      (if j.val < 38 then
      (-1608644376847916278757720064000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (44501262852300336072631517184000000:ℤ)))
    else
      (if j.val < 46 then
      (400511365670703024653683654656000000:ℤ)
    else
      (if j.val < 47 then
      (3604602291036327221883152891904000000:ℤ)
    else
      (32441420619326944996948376027136000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (291972785573942504972535384244224000000:ℤ)
    else
      (if j.val < 50 then
      (2627755070165482544752818458198016000000:ℤ)
    else
      (23649795631489342902775366123782144000000:ℤ)))
    else
      (if j.val < 52 then
      (212848160683404086124978295114039296000000:ℤ)
    else
      (if j.val < 53 then
      (1915633446150636775124804656026353664000000:ℤ)
    else
      (17240701015355730976123241904237182976000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (155166309138201578785109177138134646784000000:ℤ)
    else
      (if j.val < 56 then
      (1396496782243814209065982594243211821056000000:ℤ)
    else
      (12568471040194327881593843348188906389504000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (-28163054655423911109070472668900232207007744000000000:ℤ)))
    else
      (if j.val < 64 then
      (-253467491898815199981634254020102089863069696000000000:ℤ)
    else
      (if j.val < 65 then
      (-2281207427089336799834708286180918808767627264000000000:ℤ)
    else
      (-20530866843804031198512374575628269278908645376000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-184777801594236280786611371180654423510177808384000000000:ℤ)
    else
      (if j.val < 68 then
      (-1663000214348126527079502340625889811591600275456000000000:ℤ)
    else
      (-14967001929133138743715521065633008304324402479104000000000:ℤ)))
    else
      (if j.val < 70 then
      (-134703017362198248693439689590697074738919622311936000000000:ℤ)
    else
      (if j.val < 71 then
      (-1212327156259784238240957206316273672650276600807424000000000:ℤ)
    else
      (-10910944406338058144168614856846463053852489407266816000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-98198499657042523297517533711618167484672404665401344000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (1980362395449525842928315220846001421501284936449687289856000000000000:ℤ)
    else
      (17823261559045732586354836987614012793511564428047185608704000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (160409354031411593277193532888526115141604079852424670478336000000000000:ℤ)
    else
      (if j.val < 80 then
      (1443684186282704339494741795996735036274436718671822034305024000000000000:ℤ)
    else
      (12993157676544339055452676163970615326469930468046398308745216000000000000:ℤ)))
    else
      (if j.val < 82 then
      (116938419088899051499074085475735537938229374212417584778706944000000000000:ℤ)
    else
      (if j.val < 83 then
      (1052445771800091463491666769281619841444064367911758263008362496000000000000:ℤ)
    else
      (9472011946200823171425000923534578572996579311205824367075262464000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (85248107515807408542825008311811207156969213800852419303677362176000000000000:ℤ)
    else
      (if j.val < 86 then
      (767232967642266676885425074806300864412722924207671773733096259584000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (-1253291497944720136979144729556817987210315046201879323726857203557072896000000000000000:ℤ)
    else
      (-11279623481502481232812302566011361884892835415816913913541714832013656064000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-101516611333522331095310723094102256964035518742352225221875433488122904576000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-913649502001700979857796507846920312676319668681170026996878901393106141184000000000000000:ℤ)
    else
      (-8222845518015308818720168570622282814086877018130530242971910112537955270656000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-74005609662137779368481517135600545326781893163174772186747191012841597435904000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-666050486959240014316333654220404907941037038468572949680724719115574376923136000000000000000:ℤ)
    else
      (-5994454382633160128847002887983644171469333346217156547126522472040169392308224000000000000000:ℤ))))))))
def rowRow10 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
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
      (3:ℤ)
    else
      (if j.val < 26 then
      (27:ℤ)
    else
      (243:ℤ)))
    else
      (if j.val < 28 then
      (2187:ℤ)
    else
      (if j.val < 29 then
      (19683:ℤ)
    else
      (177147:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (1594323:ℤ)
    else
      (if j.val < 32 then
      (14348907:ℤ)
    else
      (129140163:ℤ)))
    else
      (if j.val < 34 then
      (1162261467:ℤ)
    else
      (if j.val < 35 then
      (10460353203:ℤ)
    else
      (94143178827:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (847288609443:ℤ)
    else
      (if j.val < 38 then
      (7625597484987:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (-421906448646144000:ℤ)))
    else
      (if j.val < 46 then
      (-3797158037815296000:ℤ)
    else
      (if j.val < 47 then
      (-34174422340337664000:ℤ)
    else
      (-307569801063038976000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (-2768128209567350784000:ℤ)
    else
      (if j.val < 50 then
      (-24913153886106157056000:ℤ)
    else
      (-224218384974955413504000:ℤ)))
    else
      (if j.val < 52 then
      (-2017965464774598721536000:ℤ)
    else
      (if j.val < 53 then
      (-18161689182971388493824000:ℤ)
    else
      (-163455202646742496444416000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (-1471096823820682467999744000:ℤ)
    else
      (if j.val < 56 then
      (-13239871414386142211997696000:ℤ)
    else
      (-119158842729475279907979264000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (400511365670703024653683654656000000:ℤ)))
    else
      (if j.val < 64 then
      (3604602291036327221883152891904000000:ℤ)
    else
      (if j.val < 65 then
      (32441420619326944996948376027136000000:ℤ)
    else
      (291972785573942504972535384244224000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (2627755070165482544752818458198016000000:ℤ)
    else
      (if j.val < 68 then
      (23649795631489342902775366123782144000000:ℤ)
    else
      (212848160683404086124978295114039296000000:ℤ)))
    else
      (if j.val < 70 then
      (1915633446150636775124804656026353664000000:ℤ)
    else
      (if j.val < 71 then
      (17240701015355730976123241904237182976000000:ℤ)
    else
      (155166309138201578785109177138134646784000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (1396496782243814209065982594243211821056000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (-37550739540565214812093963558533642942676992000000000:ℤ)
    else
      (-337956655865086933308845672026802786484092928000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-3041609902785782399779611048241225078356836352000000000:ℤ)
    else
      (if j.val < 80 then
      (-27374489125072041598016499434171025705211527168000000000:ℤ)
    else
      (-246370402125648374382148494907539231346903744512000000000:ℤ)))
    else
      (if j.val < 82 then
      (-2217333619130835369439336454167853082122133700608000000000:ℤ)
    else
      (if j.val < 83 then
      (-19956002572177518324954028087510677739099203305472000000000:ℤ)
    else
      (-179604023149597664924586252787596099651892829749248000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (-1616436208346378984321276275088364896867035467743232000000000:ℤ)
    else
      (if j.val < 86 then
      (-14547925875117410858891486475795284071803319209689088000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (29705435931742887643924728312690021322519274046745309347840000000000000:ℤ)
    else
      (267348923385685988795322554814210191902673466420707784130560000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (2406140310471173899157902993327891727124061197786370057175040000000000000:ℤ)
    else
      (if j.val < 92 then
      (21655262794240565092421126939951025544116550780077330514575360000000000000:ℤ)
    else
      (194897365148165085831790142459559229897048957020695974631178240000000000000:ℤ)))
    else
      (if j.val < 94 then
      (1754076286333485772486111282136033069073440613186263771680604160000000000000:ℤ)
    else
      (if j.val < 95 then
      (15786686577001371952375001539224297621660965518676373945125437440000000000000:ℤ)
    else
      (142080179193012347571375013853018678594948689668087365506128936960000000000000:ℤ))))))))
def rowRow11 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (531441:ℤ)
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 10 then
      (387420489:ℤ)
    else
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (282429536481:ℤ)
    else
      (if j.val < 14 then
      (2541865828329:ℤ)
    else
      (22876792454961:ℤ)))
    else
      (if j.val < 16 then
      (205891132094649:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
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
      (-1265719345938432000:ℤ)
    else
      (if j.val < 26 then
      (-11391474113445888000:ℤ)
    else
      (-102523267021012992000:ℤ)))
    else
      (if j.val < 28 then
      (-922709403189116928000:ℤ)
    else
      (if j.val < 29 then
      (-8304384628702052352000:ℤ)
    else
      (-74739461658318471168000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-672655154924866240512000:ℤ)
    else
      (if j.val < 32 then
      (-6053896394323796164608000:ℤ)
    else
      (-54485067548914165481472000:ℤ)))
    else
      (if j.val < 34 then
      (-490365607940227489333248000:ℤ)
    else
      (if j.val < 35 then
      (-4413290471462047403999232000:ℤ)
    else
      (-39719614243158426635993088000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-357476528188425839723937792000:ℤ)
    else
      (if j.val < 38 then
      (-3217288753695832557515440128000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (178005051409201344290526068736000000:ℤ)))
    else
      (if j.val < 46 then
      (1602045462682812098614734618624000000:ℤ)
    else
      (if j.val < 47 then
      (14418409164145308887532611567616000000:ℤ)
    else
      (129765682477307779987793504108544000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (1167891142295770019890141536976896000000:ℤ)
    else
      (if j.val < 50 then
      (10511020280661930179011273832792064000000:ℤ)
    else
      (94599182525957371611101464495128576000000:ℤ)))
    else
      (if j.val < 52 then
      (851392642733616344499913180456157184000000:ℤ)
    else
      (if j.val < 53 then
      (7662533784602547100499218624105414656000000:ℤ)
    else
      (68962804061422923904492967616948731904000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (620665236552806315140436708552538587136000000:ℤ)
    else
      (if j.val < 56 then
      (5585987128975256836263930376972847284224000000:ℤ)
    else
      (50273884160777311526375373392755625558016000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (-225304437243391288872563781351201857656061952000000000:ℤ)))
    else
      (if j.val < 64 then
      (-2027739935190521599853074032160816718904557568000000000:ℤ)
    else
      (if j.val < 65 then
      (-18249659416714694398677666289447350470141018112000000000:ℤ)
    else
      (-164246934750432249588098996605026154231269163008000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-1478222412753890246292890969445235388081422467072000000000:ℤ)
    else
      (if j.val < 68 then
      (-13304001714785012216636018725007118492732802203648000000000:ℤ)
    else
      (-119736015433065109949724168525064066434595219832832000000000:ℤ)))
    else
      (if j.val < 70 then
      (-1077624138897585989547517516725576597911356978495488000000000:ℤ)
    else
      (if j.val < 71 then
      (-9698617250078273905927657650530189381202212806459392000000000:ℤ)
    else
      (-87287555250704465153348918854771704430819915258134528000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-785587997256340186380140269692945339877379237323210752000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (31685798327192413486853043533536022744020558983194996637696000000000000:ℤ)
    else
      (285172184944731721381677391801824204696185030848754969739264000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (2566549664502585492435096526216417842265665277638794727653376000000000000:ℤ)
    else
      (if j.val < 80 then
      (23098946980523269431915868735947760580390987498749152548880384000000000000:ℤ)
    else
      (207890522824709424887242818623529845223518887488742372939923456000000000000:ℤ)))
    else
      (if j.val < 82 then
      (1871014705422384823985185367611768607011669987398681356459311104000000000000:ℤ)
    else
      (if j.val < 83 then
      (16839132348801463415866668308505917463105029886588132208133799936000000000000:ℤ)
    else
      (151552191139213170742800014776553257167945268979293189873204199424000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (1363969720252918536685200132988979314511507420813638708858837794816000000000000:ℤ)
    else
      (if j.val < 86 then
      (12275727482276266830166801196900813830603566787322748379729540153344000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (-40105327934231044383332631345818175590730081478460138359259430513826332672000000000000000:ℤ)
    else
      (-360947951408079399449993682112363580316570733306141245233334874624436994048000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-3248531562672714595049943139011272222849136599755271207100013871619932946432000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-29236784064054431355449488251101450005642229397797440863900124844579396517888000000000000000:ℤ)
    else
      (-263131056576489882199045394259913050050780064580176967775101123601214568660992000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-2368179509188408939791408548339217450457020581221592709975910112410931117948928000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-21313615582695680458122676935052957054113185230994334389783191011698380061540352000000000000000:ℤ)
    else
      (-191822540244261124123104092415476613487018667078949009508048719105285420553863168000000000000000:ℤ))))))))
def rowRow12 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (531441:ℤ)
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 10 then
      (387420489:ℤ)
    else
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (282429536481:ℤ)
    else
      (if j.val < 14 then
      (2541865828329:ℤ)
    else
      (22876792454961:ℤ)))
    else
      (if j.val < 16 then
      (205891132094649:ℤ)
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (36:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (324:ℤ)
    else
      (if j.val < 20 then
      (2916:ℤ)
    else
      (26244:ℤ)))
    else
      (if j.val < 22 then
      (236196:ℤ)
    else
      (if j.val < 23 then
      (2125764:ℤ)
    else
      (19131876:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (316429836484608000:ℤ)
    else
      (if j.val < 26 then
      (2847868528361472000:ℤ)
    else
      (25630816755253248000:ℤ)))
    else
      (if j.val < 28 then
      (230677350797279232000:ℤ)
    else
      (if j.val < 29 then
      (2076096157175513088000:ℤ)
    else
      (18684865414579617792000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (168163788731216560128000:ℤ)
    else
      (if j.val < 32 then
      (1513474098580949041152000:ℤ)
    else
      (13621266887228541370368000:ℤ)))
    else
      (if j.val < 34 then
      (122591401985056872333312000:ℤ)
    else
      (if j.val < 35 then
      (1103322617865511850999808000:ℤ)
    else
      (9929903560789606658998272000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (89369132047106459930984448000:ℤ)
    else
      (if j.val < 38 then
      (804322188423958139378860032000:ℤ)
    else
      (1265719345938432000:ℤ)))
    else
      (if j.val < 40 then
      (11391474113445888000:ℤ)
    else
      (if j.val < 41 then
      (102523267021012992000:ℤ)
    else
      (922709403189116928000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (8304384628702052352000:ℤ)
    else
      (if j.val < 44 then
      (74739461658318471168000:ℤ)
    else
      (11125315713075084018157879296000000:ℤ)))
    else
      (if j.val < 46 then
      (100127841417675756163420913664000000:ℤ)
    else
      (if j.val < 47 then
      (901150572759081805470788222976000000:ℤ)
    else
      (8110355154831736249237094006784000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (72993196393485626243133846061056000000:ℤ)
    else
      (if j.val < 50 then
      (656938767541370636188204614549504000000:ℤ)
    else
      (5912448907872335725693841530945536000000:ℤ)))
    else
      (if j.val < 52 then
      (53212040170851021531244573778509824000000:ℤ)
    else
      (if j.val < 53 then
      (478908361537659193781201164006588416000000:ℤ)
    else
      (4310175253838932744030810476059295744000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (38791577284550394696277294284533661696000000:ℤ)
    else
      (if j.val < 56 then
      (349124195560953552266495648560802955264000000:ℤ)
    else
      (3142117760048581970398460837047226597376000000:ℤ)))
    else
      (if j.val < 58 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 59 then
      (400511365670703024653683654656000000:ℤ)
    else
      (3604602291036327221883152891904000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (32441420619326944996948376027136000000:ℤ)
    else
      (if j.val < 62 then
      (291972785573942504972535384244224000000:ℤ)
    else
      (3520381831927988888633809083612529025875968000000000:ℤ)))
    else
      (if j.val < 64 then
      (31683436487351899997704281752512761232883712000000000:ℤ)
    else
      (if j.val < 65 then
      (285150928386167099979338535772614851095953408000000000:ℤ)
    else
      (2566358355475503899814046821953533659863580672000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (23097225199279535098326421397581802938772226048000000000:ℤ)
    else
      (if j.val < 68 then
      (207875026793515815884937792578236226448950034432000000000:ℤ)
    else
      (1870875241141642342964440133204126038040550309888000000000:ℤ)))
    else
      (if j.val < 70 then
      (16837877170274781086679961198837134342364952788992000000000:ℤ)
    else
      (if j.val < 71 then
      (151540894532473029780119650789534209081284575100928000000000:ℤ)
    else
      (1363868050792257268021076857105807881731561175908352000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (12274812457130315412189691713952270935584050583175168000000000:ℤ)
    else
      (if j.val < 74 then
      (14081527327711955554535236334450116103503872000000000:ℤ)
    else
      (126733745949407599990817127010051044931534848000000000:ℤ)))
    else
      (if j.val < 76 then
      (1140603713544668399917354143090459404383813632000000000:ℤ)
    else
      (if j.val < 77 then
      (123772649715595365183019701302875088843830308528105455616000000000000:ℤ)
    else
      (1113953847440358286647177311725875799594472776752949100544000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (10025584626963224579824595805532882196350254990776541904896000000000000:ℤ)
    else
      (if j.val < 80 then
      (90230261642669021218421362249795939767152294916988877144064000000000000:ℤ)
    else
      (812072354784021190965792260248163457904370654252899894296576000000000000:ℤ)))
    else
      (if j.val < 82 then
      (7308651193056190718692130342233471121139335888276099048669184000000000000:ℤ)
    else
      (if j.val < 83 then
      (65777860737505716468229173080101240090254022994484891438022656000000000000:ℤ)
    else
      (592000746637551448214062557720911160812286206950364022942203904000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (5328006719737963033926563019488200447310575862553276206479835136000000000000:ℤ)
    else
      (if j.val < 86 then
      (47952060477641667305339067175393804025795182762979485858318516224000000000000:ℤ)
    else
      (495090598862381460732078805211500355375321234112421822464000000000000:ℤ)))
    else
      (if j.val < 88 then
      (4455815389761433146588709246903503198377891107011796402176000000000000:ℤ)
    else
      (if j.val < 89 then
      (39165359310772504280598272798650562100322345193808728866464287611158528000000000000000:ℤ)
    else
      (352488233796952538525384455187855058902901106744278559798178588500426752000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (3172394104172572846728460096690695530126109960698507038183607296503840768000000000000000:ℤ)
    else
      (if j.val < 92 then
      (28551546937553155620556140870216259771134989646286563343652465668534566912000000000000000:ℤ)
    else
      (256963922437978400585005267831946337940214906816579070092872191016811102208000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (2312675301941805605265047410487517041461934161349211630835849719151299919872000000000000000:ℤ)
    else
      (if j.val < 95 then
      (20814077717476250447385426694387653373157407452142904677522647472361699278848000000000000000:ℤ)
    else
      (187326699457286254026468840249488880358416667069286142097703827251255293509632000000000000000:ℤ))))))))
def rowRow13 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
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
      (3:ℤ)
    else
      (if j.val < 26 then
      (27:ℤ)
    else
      (243:ℤ)))
    else
      (if j.val < 28 then
      (2187:ℤ)
    else
      (if j.val < 29 then
      (19683:ℤ)
    else
      (177147:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (1594323:ℤ)
    else
      (if j.val < 32 then
      (14348907:ℤ)
    else
      (129140163:ℤ)))
    else
      (if j.val < 34 then
      (1162261467:ℤ)
    else
      (if j.val < 35 then
      (10460353203:ℤ)
    else
      (94143178827:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (847288609443:ℤ)
    else
      (if j.val < 38 then
      (7625597484987:ℤ)
    else
      (12:ℤ)))
    else
      (if j.val < 40 then
      (108:ℤ)
    else
      (if j.val < 41 then
      (972:ℤ)
    else
      (8748:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (78732:ℤ)
    else
      (if j.val < 44 then
      (708588:ℤ)
    else
      (210953224323072000:ℤ)))
    else
      (if j.val < 46 then
      (1898579018907648000:ℤ)
    else
      (if j.val < 47 then
      (17087211170168832000:ℤ)
    else
      (153784900531519488000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (1384064104783675392000:ℤ)
    else
      (if j.val < 50 then
      (12456576943053078528000:ℤ)
    else
      (112109192487477706752000:ℤ)))
    else
      (if j.val < 52 then
      (1008982732387299360768000:ℤ)
    else
      (if j.val < 53 then
      (9080844591485694246912000:ℤ)
    else
      (81727601323371248222208000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (735548411910341233999872000:ℤ)
    else
      (if j.val < 56 then
      (6619935707193071105998848000:ℤ)
    else
      (59579421364737639953989632000:ℤ)))
    else
      (if j.val < 58 then
      (843812897292288000:ℤ)
    else
      (if j.val < 59 then
      (7594316075630592000:ℤ)
    else
      (68348844680675328000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (615139602126077952000:ℤ)
    else
      (if j.val < 62 then
      (5536256419134701568000:ℤ)
    else
      (100127841417675756163420913664000000:ℤ)))
    else
      (if j.val < 64 then
      (901150572759081805470788222976000000:ℤ)
    else
      (if j.val < 65 then
      (8110355154831736249237094006784000000:ℤ)
    else
      (72993196393485626243133846061056000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (656938767541370636188204614549504000000:ℤ)
    else
      (if j.val < 68 then
      (5912448907872335725693841530945536000000:ℤ)
    else
      (53212040170851021531244573778509824000000:ℤ)))
    else
      (if j.val < 70 then
      (478908361537659193781201164006588416000000:ℤ)
    else
      (if j.val < 71 then
      (4310175253838932744030810476059295744000000:ℤ)
    else
      (38791577284550394696277294284533661696000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (349124195560953552266495648560802955264000000:ℤ)
    else
      (if j.val < 74 then
      (400511365670703024653683654656000000:ℤ)
    else
      (3604602291036327221883152891904000000:ℤ)))
    else
      (if j.val < 76 then
      (32441420619326944996948376027136000000:ℤ)
    else
      (if j.val < 77 then
      (4693842442570651851511745444816705367834624000000000:ℤ)
    else
      (42244581983135866663605709003350348310511616000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (380201237848222799972451381030153134794604544000000000:ℤ)
    else
      (if j.val < 80 then
      (3421811140634005199752062429271378213151440896000000000:ℤ)
    else
      (30796300265706046797768561863442403918362968064000000000:ℤ)))
    else
      (if j.val < 82 then
      (277166702391354421179917056770981635265266712576000000000:ℤ)
    else
      (if j.val < 83 then
      (2494500321522189790619253510938834717387400413184000000000:ℤ)
    else
      (22450502893699708115573281598449512456486603718656000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (202054526043297373040159534386045612108379433467904000000000:ℤ)
    else
      (if j.val < 86 then
      (1818490734389676357361435809474410508975414901211136000000000:ℤ)
    else
      (18775369770282607406046981779266821471338496000000000:ℤ)))
    else
      (if j.val < 88 then
      (168978327932543466654422836013401393242046464000000000:ℤ)
    else
      (if j.val < 89 then
      (1856589745733930477745295519543126332657454627921581834240000000000000:ℤ)
    else
      (16709307711605374299707659675888136993917091651294236508160000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (150383769404448368697368937082993232945253824861648128573440000000000000:ℤ)
    else
      (if j.val < 92 then
      (1353453924640035318276320433746939096507284423754833157160960000000000000:ℤ)
    else
      (12181085321760317864486883903722451868565559813793498414448640000000000000:ℤ)))
    else
      (if j.val < 94 then
      (109629767895842860780381955133502066817090038324141485730037760000000000000:ℤ)
    else
      (if j.val < 95 then
      (986667911062585747023437596201518601353810344917273371570339840000000000000:ℤ)
    else
      (8880011199563271723210938365813667412184293104255460344133058560000000000000:ℤ))))))))
def rowRow14 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (if j.val < 5 then
      (6561:ℤ)
    else
      (59049:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (531441:ℤ)
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 10 then
      (387420489:ℤ)
    else
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (282429536481:ℤ)
    else
      (if j.val < 14 then
      (2541865828329:ℤ)
    else
      (22876792454961:ℤ)))
    else
      (if j.val < 16 then
      (205891132094649:ℤ)
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (36:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (324:ℤ)
    else
      (if j.val < 20 then
      (2916:ℤ)
    else
      (26244:ℤ)))
    else
      (if j.val < 22 then
      (236196:ℤ)
    else
      (if j.val < 23 then
      (2125764:ℤ)
    else
      (19131876:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (632859672969216000:ℤ)
    else
      (if j.val < 26 then
      (5695737056722944000:ℤ)
    else
      (51261633510506496000:ℤ)))
    else
      (if j.val < 28 then
      (461354701594558464000:ℤ)
    else
      (if j.val < 29 then
      (4152192314351026176000:ℤ)
    else
      (37369730829159235584000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (336327577462433120256000:ℤ)
    else
      (if j.val < 32 then
      (3026948197161898082304000:ℤ)
    else
      (27242533774457082740736000:ℤ)))
    else
      (if j.val < 34 then
      (245182803970113744666624000:ℤ)
    else
      (if j.val < 35 then
      (2206645235731023701999616000:ℤ)
    else
      (19859807121579213317996544000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (178738264094212919861968896000:ℤ)
    else
      (if j.val < 38 then
      (1608644376847916278757720064000:ℤ)
    else
      (2531438691876864000:ℤ)))
    else
      (if j.val < 40 then
      (22782948226891776000:ℤ)
    else
      (if j.val < 41 then
      (205046534042025984000:ℤ)
    else
      (1845418806378233856000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (16608769257404104704000:ℤ)
    else
      (if j.val < 44 then
      (149478923316636942336000:ℤ)
    else
      (44501262852300336072631517184000000:ℤ)))
    else
      (if j.val < 46 then
      (400511365670703024653683654656000000:ℤ)
    else
      (if j.val < 47 then
      (3604602291036327221883152891904000000:ℤ)
    else
      (32441420619326944996948376027136000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (291972785573942504972535384244224000000:ℤ)
    else
      (if j.val < 50 then
      (2627755070165482544752818458198016000000:ℤ)
    else
      (23649795631489342902775366123782144000000:ℤ)))
    else
      (if j.val < 52 then
      (212848160683404086124978295114039296000000:ℤ)
    else
      (if j.val < 53 then
      (1915633446150636775124804656026353664000000:ℤ)
    else
      (17240701015355730976123241904237182976000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (155166309138201578785109177138134646784000000:ℤ)
    else
      (if j.val < 56 then
      (1396496782243814209065982594243211821056000000:ℤ)
    else
      (12568471040194327881593843348188906389504000000:ℤ)))
    else
      (if j.val < 58 then
      (178005051409201344290526068736000000:ℤ)
    else
      (if j.val < 59 then
      (1602045462682812098614734618624000000:ℤ)
    else
      (14418409164145308887532611567616000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (129765682477307779987793504108544000000:ℤ)
    else
      (if j.val < 62 then
      (1167891142295770019890141536976896000000:ℤ)
    else
      (28163054655423911109070472668900232207007744000000000:ℤ)))
    else
      (if j.val < 64 then
      (253467491898815199981634254020102089863069696000000000:ℤ)
    else
      (if j.val < 65 then
      (2281207427089336799834708286180918808767627264000000000:ℤ)
    else
      (20530866843804031198512374575628269278908645376000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (184777801594236280786611371180654423510177808384000000000:ℤ)
    else
      (if j.val < 68 then
      (1663000214348126527079502340625889811591600275456000000000:ℤ)
    else
      (14967001929133138743715521065633008304324402479104000000000:ℤ)))
    else
      (if j.val < 70 then
      (134703017362198248693439689590697074738919622311936000000000:ℤ)
    else
      (if j.val < 71 then
      (1212327156259784238240957206316273672650276600807424000000000:ℤ)
    else
      (10910944406338058144168614856846463053852489407266816000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (98198499657042523297517533711618167484672404665401344000000000:ℤ)
    else
      (if j.val < 74 then
      (112652218621695644436281890675600928828030976000000000:ℤ)
    else
      (1013869967595260799926537016080408359452278784000000000:ℤ)))
    else
      (if j.val < 76 then
      (9124829708357347199338833144723675235070509056000000000:ℤ)
    else
      (if j.val < 77 then
      (1980362395449525842928315220846001421501284936449687289856000000000000:ℤ)
    else
      (17823261559045732586354836987614012793511564428047185608704000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (160409354031411593277193532888526115141604079852424670478336000000000000:ℤ)
    else
      (if j.val < 80 then
      (1443684186282704339494741795996735036274436718671822034305024000000000000:ℤ)
    else
      (12993157676544339055452676163970615326469930468046398308745216000000000000:ℤ)))
    else
      (if j.val < 82 then
      (116938419088899051499074085475735537938229374212417584778706944000000000000:ℤ)
    else
      (if j.val < 83 then
      (1052445771800091463491666769281619841444064367911758263008362496000000000000:ℤ)
    else
      (9472011946200823171425000923534578572996579311205824367075262464000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (85248107515807408542825008311811207156969213800852419303677362176000000000000:ℤ)
    else
      (if j.val < 86 then
      (767232967642266676885425074806300864412722924207671773733096259584000000000000:ℤ)
    else
      (7921449581798103371713260883384005686005139745798749159424000000000000:ℤ)))
    else
      (if j.val < 88 then
      (71293046236182930345419347950456051174046257712188742434816000000000000:ℤ)
    else
      (if j.val < 89 then
      (1253291497944720136979144729556817987210315046201879323726857203557072896000000000000000:ℤ)
    else
      (11279623481502481232812302566011361884892835415816913913541714832013656064000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (101516611333522331095310723094102256964035518742352225221875433488122904576000000000000000:ℤ)
    else
      (if j.val < 92 then
      (913649502001700979857796507846920312676319668681170026996878901393106141184000000000000000:ℤ)
    else
      (8222845518015308818720168570622282814086877018130530242971910112537955270656000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (74005609662137779368481517135600545326781893163174772186747191012841597435904000000000000000:ℤ)
    else
      (if j.val < 95 then
      (666050486959240014316333654220404907941037038468572949680724719115574376923136000000000000000:ℤ)
    else
      (5994454382633160128847002887983644171469333346217156547126522472040169392308224000000000000000:ℤ))))))))
def rowRow15 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (4:ℤ)
    else
      (36:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (324:ℤ)
    else
      (if j.val < 20 then
      (2916:ℤ)
    else
      (26244:ℤ)))
    else
      (if j.val < 22 then
      (236196:ℤ)
    else
      (if j.val < 23 then
      (2125764:ℤ)
    else
      (19131876:ℤ))))))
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
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (1265719345938432000:ℤ)))
    else
      (if j.val < 40 then
      (11391474113445888000:ℤ)
    else
      (if j.val < 41 then
      (102523267021012992000:ℤ)
    else
      (922709403189116928000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (8304384628702052352000:ℤ)
    else
      (if j.val < 44 then
      (74739461658318471168000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 59 then
      (400511365670703024653683654656000000:ℤ)
    else
      (3604602291036327221883152891904000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (32441420619326944996948376027136000000:ℤ)
    else
      (if j.val < 62 then
      (291972785573942504972535384244224000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (if j.val < 74 then
      (14081527327711955554535236334450116103503872000000000:ℤ)
    else
      (126733745949407599990817127010051044931534848000000000:ℤ)))
    else
      (if j.val < 76 then
      (1140603713544668399917354143090459404383813632000000000:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (0:ℤ)
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (495090598862381460732078805211500355375321234112421822464000000000000:ℤ)))
    else
      (if j.val < 88 then
      (4455815389761433146588709246903503198377891107011796402176000000000000:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (if j.val < 92 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (if j.val < 95 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow16 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (6:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 4 then
      (1458:ℤ)
    else
      (if j.val < 5 then
      (17496:ℤ)
    else
      (196830:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2125764:ℤ)
    else
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (229582512:ℤ)))
    else
      (if j.val < 10 then
      (2324522934:ℤ)
    else
      (if j.val < 11 then
      (23245229340:ℤ)
    else
      (230127770466:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (2259436291848:ℤ)
    else
      (if j.val < 14 then
      (22029503845518:ℤ)
    else
      (213516729579636:ℤ)))
    else
      (if j.val < 16 then
      (2058911320946490:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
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
      (-210953224323072000:ℤ)
    else
      (if j.val < 26 then
      (-5695737056722944000:ℤ)
    else
      (-85436055850844160000:ℤ)))
    else
      (if j.val < 28 then
      (-1076494303720636416000:ℤ)
    else
      (if j.val < 29 then
      (-12456576943053078528000:ℤ)
    else
      (-137022346373583863808000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-1457419502337210187776000:ℤ)
    else
      (if j.val < 32 then
      (-15134740985809490411520000:ℤ)
    else
      (-154374358055256802197504000:ℤ)))
    else
      (if j.val < 34 then
      (-1552824425144053716221952000:ℤ)
    else
      (if j.val < 35 then
      (-15446516650117165913997312000:ℤ)
    else
      (-152258521265440635437973504000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-1489485534118440998849740800000:ℤ)
    else
      (if j.val < 38 then
      (-14477799391631246508819480576000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (267007577113802016435789103104000000:ℤ)
    else
      (if j.val < 47 then
      (4806136388048436295844203855872000000:ℤ)
    else
      (64882841238653889993896752054272000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (778594094863846679926761024651264000000:ℤ)
    else
      (if j.val < 50 then
      (8759183567218275149176061527326720000000:ℤ)
    else
      (94599182525957371611101464495128576000000:ℤ)))
    else
      (if j.val < 52 then
      (993291416522552401916565377198850048000000:ℤ)
    else
      (if j.val < 53 then
      (10216711712803396133998958165473886208000000:ℤ)
    else
      (103444206092134385856739451425423097856000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (1034442060921343858567394514254230978560000000:ℤ)
    else
      (if j.val < 56 then
      (10240976403121304199817205691116886687744000000:ℤ)
    else
      (100547768321554623052750746785511251116032000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (-9387684885141303703023490889633410735669248000000000:ℤ)))
    else
      (if j.val < 64 then
      (-253467491898815199981634254020102089863069696000000000:ℤ)
    else
      (if j.val < 65 then
      (-3802012378482227999724513810301531347946045440000000000:ℤ)
    else
      (-47905355968876072796528874009799294984120172544000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-554333404782708842359834113541963270530533425152000000000:ℤ)
    else
      (if j.val < 68 then
      (-6097667452609797265958175248961595975835867676672000000000:ℤ)
    else
      (-64857008359576934556100591284409702652072410742784000000000:ℤ)))
    else
      (if j.val < 70 then
      (-673515086810991243467198447953485373694598111559680000000000:ℤ)
    else
      (if j.val < 71 then
      (-6869853885472110683365424169125550811684900737908736000000000:ℤ)
    else
      (-69102647906807701579734560760027599341065766246023168000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-687389497599297663082622735981327172392706832657809408000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (11882174372697155057569891325076008529007709618698123739136000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (213879138708548791036258043851368153522138773136566227304448000000000000:ℤ)
    else
      (if j.val < 80 then
      (2887368372565408678989483591993470072548873437343644068610048000000000000:ℤ)
    else
      (34648420470784904147873803103921640870586481248123728823320576000000000000:ℤ)))
    else
      (if j.val < 82 then
      (389794730296330171663580284919118459794097914041391949262356480000000000000:ℤ)
    else
      (if j.val < 83 then
      (4209783087200365853966667077126479365776257471647033052033449984000000000000:ℤ)
    else
      (44202722415603841466650004309828033340650703452293847046351224832000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (454656573417639512228400044329659771503835806937879569619612598272000000000000:ℤ)
    else
      (if j.val < 86 then
      (4603397805853600061312550448837805186476337545246030642398577557504000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (-417763832648240045659714909852272662403438348733959774575619067852357632000000000000000:ℤ)
    else
      (-11279623481502481232812302566011361884892835415816913913541714832013656064000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-169194352222537218492184538490170428273392531237253708703125722480204840960000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-2131848838003968953001525184976147396244745893589396729659384103250580996096000000000000000:ℤ)
    else
      (-24668536554045926456160505711866848442260631054391590728915730337613865811968000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-271353902094505191017765562830535332864866941598307498018073033713752523931648000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-2886218776823373395370779168288421267744493833363816115283140449500822300000256000000000000000:ℤ)
    else
      (-29972271913165800644235014439918220857346666731085782735632612360200846961541120000000000000000:ℤ))))))))
def rowRow17 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (6:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 4 then
      (1458:ℤ)
    else
      (if j.val < 5 then
      (17496:ℤ)
    else
      (196830:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2125764:ℤ)
    else
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (229582512:ℤ)))
    else
      (if j.val < 10 then
      (2324522934:ℤ)
    else
      (if j.val < 11 then
      (23245229340:ℤ)
    else
      (230127770466:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (2259436291848:ℤ)
    else
      (if j.val < 14 then
      (22029503845518:ℤ)
    else
      (213516729579636:ℤ)))
    else
      (if j.val < 16 then
      (2058911320946490:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (24:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (432:ℤ)
    else
      (if j.val < 20 then
      (5832:ℤ)
    else
      (69984:ℤ)))
    else
      (if j.val < 22 then
      (787320:ℤ)
    else
      (if j.val < 23 then
      (8503056:ℤ)
    else
      (89282088:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (105476612161536000:ℤ)
    else
      (if j.val < 26 then
      (2847868528361472000:ℤ)
    else
      (42718027925422080000:ℤ)))
    else
      (if j.val < 28 then
      (538247151860318208000:ℤ)
    else
      (if j.val < 29 then
      (6228288471526539264000:ℤ)
    else
      (68511173186791931904000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (728709751168605093888000:ℤ)
    else
      (if j.val < 32 then
      (7567370492904745205760000:ℤ)
    else
      (77187179027628401098752000:ℤ)))
    else
      (if j.val < 34 then
      (776412212572026858110976000:ℤ)
    else
      (if j.val < 35 then
      (7723258325058582956998656000:ℤ)
    else
      (76129260632720317718986752000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (744742767059220499424870400000:ℤ)
    else
      (if j.val < 38 then
      (7238899695815623254409740288000:ℤ)
    else
      (421906448646144000:ℤ)))
    else
      (if j.val < 40 then
      (11391474113445888000:ℤ)
    else
      (if j.val < 41 then
      (170872111701688320000:ℤ)
    else
      (2152988607441272832000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (24913153886106157056000:ℤ)
    else
      (if j.val < 44 then
      (274044692747167727616000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (66751894278450504108947275776000000:ℤ)
    else
      (if j.val < 47 then
      (1201534097012109073961050963968000000:ℤ)
    else
      (16220710309663472498474188013568000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (194648523715961669981690256162816000000:ℤ)
    else
      (if j.val < 50 then
      (2189795891804568787294015381831680000000:ℤ)
    else
      (23649795631489342902775366123782144000000:ℤ)))
    else
      (if j.val < 52 then
      (248322854130638100479141344299712512000000:ℤ)
    else
      (if j.val < 53 then
      (2554177928200849033499739541368471552000000:ℤ)
    else
      (25861051523033596464184862856355774464000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (258610515230335964641848628563557744640000000:ℤ)
    else
      (if j.val < 56 then
      (2560244100780326049954301422779221671936000000:ℤ)
    else
      (25136942080388655763187686696377812779008000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (267007577113802016435789103104000000:ℤ)
    else
      (4806136388048436295844203855872000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (64882841238653889993896752054272000000:ℤ)
    else
      (if j.val < 62 then
      (778594094863846679926761024651264000000:ℤ)
    else
      (1173460610642662962877936361204176341958656000000000:ℤ)))
    else
      (if j.val < 64 then
      (31683436487351899997704281752512761232883712000000000:ℤ)
    else
      (if j.val < 65 then
      (475251547310278499965564226287691418493255680000000000:ℤ)
    else
      (5988169496109509099566109251224911873015021568000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (69291675597838605294979264192745408816316678144000000000:ℤ)
    else
      (if j.val < 68 then
      (762208431576224658244771906120199496979483459584000000000:ℤ)
    else
      (8107126044947116819512573910551212831509051342848000000000:ℤ)))
    else
      (if j.val < 70 then
      (84189385851373905433399805994185671711824763944960000000000:ℤ)
    else
      (if j.val < 71 then
      (858731735684013835420678021140693851460612592238592000000000:ℤ)
    else
      (8637830988350962697466820095003449917633220780752896000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (85923687199912207885327841997665896549088354082226176000000000:ℤ)
    else
      (if j.val < 74 then
      (4693842442570651851511745444816705367834624000000000:ℤ)
    else
      (126733745949407599990817127010051044931534848000000000:ℤ)))
    else
      (if j.val < 76 then
      (1901006189241113999862256905150765673973022720000000000:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (742635898293572191098118207817250533062981851168632733696000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (13367446169284299439766127740710509595133673321035389206528000000000000:ℤ)
    else
      (if j.val < 80 then
      (180460523285338042436842724499591879534304589833977754288128000000000000:ℤ)
    else
      (2165526279424056509242112693995102554411655078007733051457536000000000000:ℤ)))
    else
      (if j.val < 82 then
      (24362170643520635728973767807444903737131119627586996828897280000000000000:ℤ)
    else
      (if j.val < 83 then
      (263111442950022865872916692320404960361016091977939565752090624000000000000:ℤ)
    else
      (2762670150975240091665625269364252083790668965768365440396951552000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (28416035838602469514275002770603735718989737933617473101225787392000000000000:ℤ)
    else
      (if j.val < 86 then
      (287712362865850003832034403052362824154771096577876915149911097344000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (2970543593174288764392472831269002132251927404674530934784000000000000:ℤ)
    else
      (if j.val < 89 then
      (13055119770257501426866090932883520700107448397936242955488095870386176000000000000000:ℤ)
    else
      (352488233796952538525384455187855058902901106744278559798178588500426752000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (5287323506954288077880766827817825883543516601164178396972678827506401280000000000000000:ℤ)
    else
      (if j.val < 92 then
      (66620276187624029781297662030504606132648309174668647801855753226580656128000000000000000:ℤ)
    else
      (770891767313935201755015803495839013820644720449737210278616573050433306624000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (8479809440453287219305173838454229152027091924947109313064782303554766372864000000000000000:ℤ)
    else
      (if j.val < 95 then
      (90194336775730418605336849009013164617015432292619253602598139046900696875008000000000000000:ℤ)
    else
      (936633497286431270132344201247444401792083335346430710488519136256276467548160000000000000000:ℤ))))))))
def rowRow18 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (1490116119384765625:ℤ)
    else
      (37252902984619140625:ℤ)))
    else
      (if j.val < 16 then
      (931322574615478515625:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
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
      (1582149182423040000:ℤ)
    else
      (if j.val < 26 then
      (39553729560576000000:ℤ)
    else
      (988843239014400000000:ℤ)))
    else
      (if j.val < 28 then
      (24721080975360000000000:ℤ)
    else
      (if j.val < 29 then
      (618027024384000000000000:ℤ)
    else
      (15450675609600000000000000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (386266890240000000000000000:ℤ)
    else
      (if j.val < 32 then
      (9656672256000000000000000000:ℤ)
    else
      (241416806400000000000000000000:ℤ)))
    else
      (if j.val < 34 then
      (6035420160000000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (150885504000000000000000000000000:ℤ)
    else
      (3772137600000000000000000000000000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (94303440000000000000000000000000000:ℤ)
    else
      (if j.val < 38 then
      (2357586000000000000000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (100127841417675756163420913664000000:ℤ)))
    else
      (if j.val < 46 then
      (2503196035441893904085522841600000000:ℤ)
    else
      (if j.val < 47 then
      (62579900886047347602138071040000000000:ℤ)
    else
      (1564497522151183690053451776000000000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (39112438053779592251336294400000000000000:ℤ)
    else
      (if j.val < 50 then
      (977810951344489806283407360000000000000000:ℤ)
    else
      (24445273783612245157085184000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (611131844590306128927129600000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (15278296114757653223178240000000000000000000000:ℤ)
    else
      (381957402868941330579456000000000000000000000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (9548935071723533264486400000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (238723376793088331612160000000000000000000000000000:ℤ)
    else
      (5968084419827208290304000000000000000000000000000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (158417182436759499988521408762563806164418560000000000:ℤ)))
    else
      (if j.val < 64 then
      (3960429560918987499713035219064095154110464000000000000:ℤ)
    else
      (if j.val < 65 then
      (99010739022974687492825880476602378852761600000000000000:ℤ)
    else
      (2475268475574367187320647011915059471319040000000000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (61881711889359179683016175297876486782976000000000000000000:ℤ)
    else
      (if j.val < 68 then
      (1547042797233979492075404382446912169574400000000000000000000:ℤ)
    else
      (38676069930849487301885109561172804239360000000000000000000000:ℤ)))
    else
      (if j.val < 70 then
      (966901748271237182547127739029320105984000000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (24172543706780929563678193475733002649600000000000000000000000000:ℤ)
    else
      (604313592669523239091954836893325066240000000000000000000000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (15107839816738080977298870922333126656000000000000000000000000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (10025584626963224579824595805532882196350254990776541904896000000000000:ℤ)
    else
      (250639615674080614495614895138322054908756374769413547622400000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (6265990391852015362390372378458051372718909369235338690560000000000000000:ℤ)
    else
      (if j.val < 80 then
      (156649759796300384059759309461451284317972734230883467264000000000000000000:ℤ)
    else
      (3916243994907509601493982736536282107949318355772086681600000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (97906099872687740037349568413407052698732958894302167040000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (2447652496817193500933739210335176317468323972357554176000000000000000000000000:ℤ)
    else
      (61191312420429837523343480258379407936708099308938854400000000000000000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (1529782810510745938083587006459485198417702482723471360000000000000000000000000000:ℤ)
    else
      (if j.val < 86 then
      (38244570262768648452089675161487129960442562068086784000000000000000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (15861970520862864233642300483453477650630549803492535190918036482519203840000000000000000:ℤ)
    else
      (396549263021571605841057512086336941265763745087313379772950912062980096000000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (9913731575539290146026437802158423531644093627182834494323772801574502400000000000000000000:ℤ)
    else
      (if j.val < 92 then
      (247843289388482253650660945053960588291102340679570862358094320039362560000000000000000000000:ℤ)
    else
      (6196082234712056341266523626349014707277558516989271558952358000984064000000000000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (154902055867801408531663090658725367681938962924731788973808950024601600000000000000000000000000:ℤ)
    else
      (if j.val < 95 then
      (3872551396695035213291577266468134192048474073118294724345223750615040000000000000000000000000000:ℤ)
    else
      (96813784917375880332289431661703354801211851827957368108630593765376000000000000000000000000000000:ℤ))))))))
def rowRow19 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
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
      (5:ℤ)
    else
      (if j.val < 26 then
      (125:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 28 then
      (78125:ℤ)
    else
      (if j.val < 29 then
      (1953125:ℤ)
    else
      (48828125:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (1220703125:ℤ)
    else
      (if j.val < 32 then
      (30517578125:ℤ)
    else
      (762939453125:ℤ)))
    else
      (if j.val < 34 then
      (19073486328125:ℤ)
    else
      (if j.val < 35 then
      (476837158203125:ℤ)
    else
      (11920928955078125:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (298023223876953125:ℤ)
    else
      (if j.val < 38 then
      (7450580596923828125:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (632859672969216000:ℤ)))
    else
      (if j.val < 46 then
      (15821491824230400000:ℤ)
    else
      (if j.val < 47 then
      (395537295605760000000:ℤ)
    else
      (9888432390144000000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (247210809753600000000000:ℤ)
    else
      (if j.val < 50 then
      (6180270243840000000000000:ℤ)
    else
      (154506756096000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (3862668902400000000000000000:ℤ)
    else
      (if j.val < 53 then
      (96566722560000000000000000000:ℤ)
    else
      (2414168064000000000000000000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (60354201600000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (1508855040000000000000000000000000:ℤ)
    else
      (37721376000000000000000000000000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (1501917621265136342451313704960000000:ℤ)))
    else
      (if j.val < 64 then
      (37547940531628408561282842624000000000:ℤ)
    else
      (if j.val < 65 then
      (938698513290710214032071065600000000000:ℤ)
    else
      (23467462832267755350801776640000000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (586686570806693883770044416000000000000000:ℤ)
    else
      (if j.val < 68 then
      (14667164270167347094251110400000000000000000:ℤ)
    else
      (366679106754183677356277760000000000000000000:ℤ)))
    else
      (if j.val < 70 then
      (9166977668854591933906944000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (229174441721364798347673600000000000000000000000:ℤ)
    else
      (5729361043034119958691840000000000000000000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (143234026075852998967296000000000000000000000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (126733745949407599990817127010051044931534848000000000:ℤ)
    else
      (3168343648735189999770428175251276123288371200000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (79208591218379749994260704381281903082209280000000000000:ℤ)
    else
      (if j.val < 80 then
      (1980214780459493749856517609532047577055232000000000000000:ℤ)
    else
      (49505369511487343746412940238301189426380800000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (1237634237787183593660323505957529735659520000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (30940855944679589841508087648938243391488000000000000000000000:ℤ)
    else
      (773521398616989746037702191223456084787200000000000000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (19338034965424743650942554780586402119680000000000000000000000000:ℤ)
    else
      (if j.val < 86 then
      (483450874135618591273563869514660052992000000000000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (250639615674080614495614895138322054908756374769413547622400000000000000:ℤ)
    else
      (6265990391852015362390372378458051372718909369235338690560000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (156649759796300384059759309461451284317972734230883467264000000000000000000:ℤ)
    else
      (if j.val < 92 then
      (3916243994907509601493982736536282107949318355772086681600000000000000000000:ℤ)
    else
      (97906099872687740037349568413407052698732958894302167040000000000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (2447652496817193500933739210335176317468323972357554176000000000000000000000000:ℤ)
    else
      (if j.val < 95 then
      (61191312420429837523343480258379407936708099308938854400000000000000000000000000:ℤ)
    else
      (1529782810510745938083587006459485198417702482723471360000000000000000000000000000:ℤ))))))))
def rowRow20 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (1490116119384765625:ℤ)
    else
      (37252902984619140625:ℤ)))
    else
      (if j.val < 16 then
      (931322574615478515625:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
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
      (3164298364846080000:ℤ)
    else
      (if j.val < 26 then
      (79107459121152000000:ℤ)
    else
      (1977686478028800000000:ℤ)))
    else
      (if j.val < 28 then
      (49442161950720000000000:ℤ)
    else
      (if j.val < 29 then
      (1236054048768000000000000:ℤ)
    else
      (30901351219200000000000000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (772533780480000000000000000:ℤ)
    else
      (if j.val < 32 then
      (19313344512000000000000000000:ℤ)
    else
      (482833612800000000000000000000:ℤ)))
    else
      (if j.val < 34 then
      (12070840320000000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (301771008000000000000000000000000:ℤ)
    else
      (7544275200000000000000000000000000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (188606880000000000000000000000000000:ℤ)
    else
      (if j.val < 38 then
      (4715172000000000000000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (400511365670703024653683654656000000:ℤ)))
    else
      (if j.val < 46 then
      (10012784141767575616342091366400000000:ℤ)
    else
      (if j.val < 47 then
      (250319603544189390408552284160000000000:ℤ)
    else
      (6257990088604734760213807104000000000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (156449752215118369005345177600000000000000:ℤ)
    else
      (if j.val < 50 then
      (3911243805377959225133629440000000000000000:ℤ)
    else
      (97781095134448980628340736000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (2444527378361224515708518400000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (61113184459030612892712960000000000000000000000:ℤ)
    else
      (1527829611475765322317824000000000000000000000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (38195740286894133057945600000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (954893507172353326448640000000000000000000000000000:ℤ)
    else
      (23872337679308833161216000000000000000000000000000000:ℤ)))
    else
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (1267337459494075999908171270100510449315348480000000000:ℤ)))
    else
      (if j.val < 64 then
      (31683436487351899997704281752512761232883712000000000000:ℤ)
    else
      (if j.val < 65 then
      (792085912183797499942607043812819030822092800000000000000:ℤ)
    else
      (19802147804594937498565176095320475770552320000000000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (495053695114873437464129402383011894263808000000000000000000:ℤ)
    else
      (if j.val < 68 then
      (12376342377871835936603235059575297356595200000000000000000000:ℤ)
    else
      (309408559446795898415080876489382433914880000000000000000000000:ℤ)))
    else
      (if j.val < 70 then
      (7735213986169897460377021912234560847872000000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (193380349654247436509425547805864021196800000000000000000000000000:ℤ)
    else
      (4834508741356185912735638695146600529920000000000000000000000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (120862718533904647818390967378665013248000000000000000000000000000000:ℤ)
    else
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (160409354031411593277193532888526115141604079852424670478336000000000000:ℤ)
    else
      (4010233850785289831929838322213152878540101996310616761958400000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (100255846269632245798245958055328821963502549907765419048960000000000000000:ℤ)
    else
      (if j.val < 80 then
      (2506396156740806144956148951383220549087563747694135476224000000000000000000:ℤ)
    else
      (62659903918520153623903723784580513727189093692353386905600000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (1566497597963003840597593094614512843179727342308834672640000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (39162439949075096014939827365362821079493183557720866816000000000000000000000000:ℤ)
    else
      (979060998726877400373495684134070526987329588943021670400000000000000000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (24476524968171935009337392103351763174683239723575541760000000000000000000000000000:ℤ)
    else
      (if j.val < 86 then
      (611913124204298375233434802583794079367080993089388544000000000000000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (507583056667611655476553615470511284820177593711761126109377167440614522880000000000000000:ℤ)
    else
      (12689576416690291386913840386762782120504439842794028152734429186015363072000000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (317239410417257284672846009669069553012610996069850703818360729650384076800000000000000000000:ℤ)
    else
      (if j.val < 92 then
      (7930985260431432116821150241726738825315274901746267595459018241259601920000000000000000000000:ℤ)
    else
      (198274631510785802920528756043168470632881872543656689886475456031490048000000000000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (4956865787769645073013218901079211765822046813591417247161886400787251200000000000000000000000000:ℤ)
    else
      (if j.val < 95 then
      (123921644694241126825330472526980294145551170339785431179047160019681280000000000000000000000000000:ℤ)
    else
      (3098041117356028170633261813174507353638779258494635779476179000492032000000000000000000000000000000:ℤ))))))))
def rowRow21 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (1490116119384765625:ℤ)
    else
      (37252902984619140625:ℤ)))
    else
      (if j.val < 16 then
      (931322574615478515625:ℤ)
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (100:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2500:ℤ)
    else
      (if j.val < 20 then
      (62500:ℤ)
    else
      (1562500:ℤ)))
    else
      (if j.val < 22 then
      (39062500:ℤ)
    else
      (if j.val < 23 then
      (976562500:ℤ)
    else
      (24414062500:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-791074591211520000:ℤ)
    else
      (if j.val < 26 then
      (-19776864780288000000:ℤ)
    else
      (-494421619507200000000:ℤ)))
    else
      (if j.val < 28 then
      (-12360540487680000000000:ℤ)
    else
      (if j.val < 29 then
      (-309013512192000000000000:ℤ)
    else
      (-7725337804800000000000000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-193133445120000000000000000:ℤ)
    else
      (if j.val < 32 then
      (-4828336128000000000000000000:ℤ)
    else
      (-120708403200000000000000000000:ℤ)))
    else
      (if j.val < 34 then
      (-3017710080000000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (-75442752000000000000000000000000:ℤ)
    else
      (-1886068800000000000000000000000000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-47151720000000000000000000000000000:ℤ)
    else
      (if j.val < 38 then
      (-1178793000000000000000000000000000000:ℤ)
    else
      (-3164298364846080000:ℤ)))
    else
      (if j.val < 40 then
      (-79107459121152000000:ℤ)
    else
      (if j.val < 41 then
      (-1977686478028800000000:ℤ)
    else
      (-49442161950720000000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-1236054048768000000000000:ℤ)
    else
      (if j.val < 44 then
      (-30901351219200000000000000:ℤ)
    else
      (25031960354418939040855228416000000:ℤ)))
    else
      (if j.val < 46 then
      (625799008860473476021380710400000000:ℤ)
    else
      (if j.val < 47 then
      (15644975221511836900534517760000000000:ℤ)
    else
      (391124380537795922513362944000000000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (9778109513444898062834073600000000000000:ℤ)
    else
      (if j.val < 50 then
      (244452737836122451570851840000000000000000:ℤ)
    else
      (6111318445903061289271296000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (152782961147576532231782400000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (3819574028689413305794560000000000000000000000:ℤ)
    else
      (95489350717235332644864000000000000000000000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (2387233767930883316121600000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (59680844198272082903040000000000000000000000000000:ℤ)
    else
      (1492021104956802072576000000000000000000000000000000:ℤ)))
    else
      (if j.val < 58 then
      (100127841417675756163420913664000000:ℤ)
    else
      (if j.val < 59 then
      (2503196035441893904085522841600000000:ℤ)
    else
      (62579900886047347602138071040000000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (1564497522151183690053451776000000000000:ℤ)
    else
      (if j.val < 62 then
      (39112438053779592251336294400000000000000:ℤ)
    else
      (-19802147804594937498565176095320475770552320000000000:ℤ)))
    else
      (if j.val < 64 then
      (-495053695114873437464129402383011894263808000000000000:ℤ)
    else
      (if j.val < 65 then
      (-12376342377871835936603235059575297356595200000000000000:ℤ)
    else
      (-309408559446795898415080876489382433914880000000000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-7735213986169897460377021912234560847872000000000000000000:ℤ)
    else
      (if j.val < 68 then
      (-193380349654247436509425547805864021196800000000000000000000:ℤ)
    else
      (-4834508741356185912735638695146600529920000000000000000000000:ℤ)))
    else
      (if j.val < 70 then
      (-120862718533904647818390967378665013248000000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (-3021567963347616195459774184466625331200000000000000000000000000:ℤ)
    else
      (-75539199083690404886494354611665633280000000000000000000000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-1888479977092260122162358865291640832000000000000000000000000000000:ℤ)
    else
      (if j.val < 74 then
      (-79208591218379749994260704381281903082209280000000000:ℤ)
    else
      (-1980214780459493749856517609532047577055232000000000000:ℤ)))
    else
      (if j.val < 76 then
      (-49505369511487343746412940238301189426380800000000000000:ℤ)
    else
      (if j.val < 77 then
      (626599039185201536239037237845805137271890936923533869056000000000000:ℤ)
    else
      (15664975979630038405975930946145128431797273423088346726400000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (391624399490750960149398273653628210794931835577208668160000000000000000:ℤ)
    else
      (if j.val < 80 then
      (9790609987268774003734956841340705269873295889430216704000000000000000000:ℤ)
    else
      (244765249681719350093373921033517631746832397235755417600000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (6119131242042983752334348025837940793670809930893885440000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (152978281051074593808358700645948519841770248272347136000000000000000000000000:ℤ)
    else
      (3824457026276864845208967516148712996044256206808678400000000000000000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (95611425656921621130224187903717824901106405170216960000000000000000000000000000:ℤ)
    else
      (if j.val < 86 then
      (2390285641423040528255604697592945622527660129255424000000000000000000000000000000:ℤ)
    else
      (2506396156740806144956148951383220549087563747694135476224000000000000:ℤ)))
    else
      (if j.val < 88 then
      (62659903918520153623903723784580513727189093692353386905600000000000000:ℤ)
    else
      (if j.val < 89 then
      (-495686578776964507301321890107921176582204681359141724716188640078725120000000000000000:ℤ)
    else
      (-12392164469424112682533047252698029414555117033978543117904716001968128000000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-309804111735602817063326181317450735363877925849463577947617900049203200000000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-7745102793390070426583154532936268384096948146236589448690447501230080000000000000000000000:ℤ)
    else
      (-193627569834751760664578863323406709602423703655914736217261187530752000000000000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-4840689245868794016614471583085167740060592591397868405431529688268800000000000000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-121017231146719850415361789577129193501514814784946710135788242206720000000000000000000000000000:ℤ)
    else
      (-3025430778667996260384044739428229837537870369623667753394706055168000000000000000000000000000000:ℤ))))))))
def rowRow22 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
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
      (5:ℤ)
    else
      (if j.val < 26 then
      (125:ℤ)
    else
      (3125:ℤ)))
    else
      (if j.val < 28 then
      (78125:ℤ)
    else
      (if j.val < 29 then
      (1953125:ℤ)
    else
      (48828125:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (1220703125:ℤ)
    else
      (if j.val < 32 then
      (30517578125:ℤ)
    else
      (762939453125:ℤ)))
    else
      (if j.val < 34 then
      (19073486328125:ℤ)
    else
      (if j.val < 35 then
      (476837158203125:ℤ)
    else
      (11920928955078125:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (298023223876953125:ℤ)
    else
      (if j.val < 38 then
      (7450580596923828125:ℤ)
    else
      (20:ℤ)))
    else
      (if j.val < 40 then
      (500:ℤ)
    else
      (if j.val < 41 then
      (12500:ℤ)
    else
      (312500:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (7812500:ℤ)
    else
      (if j.val < 44 then
      (195312500:ℤ)
    else
      (-316429836484608000:ℤ)))
    else
      (if j.val < 46 then
      (-7910745912115200000:ℤ)
    else
      (if j.val < 47 then
      (-197768647802880000000:ℤ)
    else
      (-4944216195072000000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (-123605404876800000000000:ℤ)
    else
      (if j.val < 50 then
      (-3090135121920000000000000:ℤ)
    else
      (-77253378048000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (-1931334451200000000000000000:ℤ)
    else
      (if j.val < 53 then
      (-48283361280000000000000000000:ℤ)
    else
      (-1207084032000000000000000000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (-30177100800000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (-754427520000000000000000000000000:ℤ)
    else
      (-18860688000000000000000000000000000:ℤ)))
    else
      (if j.val < 58 then
      (-1265719345938432000:ℤ)
    else
      (if j.val < 59 then
      (-31642983648460800000:ℤ)
    else
      (-791074591211520000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (-19776864780288000000000:ℤ)
    else
      (if j.val < 62 then
      (-494421619507200000000000:ℤ)
    else
      (375479405316284085612828426240000000:ℤ)))
    else
      (if j.val < 64 then
      (9386985132907102140320710656000000000:ℤ)
    else
      (if j.val < 65 then
      (234674628322677553508017766400000000000:ℤ)
    else
      (5866865708066938837700444160000000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (146671642701673470942511104000000000000000:ℤ)
    else
      (if j.val < 68 then
      (3666791067541836773562777600000000000000000:ℤ)
    else
      (91669776688545919339069440000000000000000000:ℤ)))
    else
      (if j.val < 70 then
      (2291744417213647983476736000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (57293610430341199586918400000000000000000000000:ℤ)
    else
      (1432340260758529989672960000000000000000000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (35808506518963249741824000000000000000000000000000:ℤ)
    else
      (if j.val < 74 then
      (1501917621265136342451313704960000000:ℤ)
    else
      (37547940531628408561282842624000000000:ℤ)))
    else
      (if j.val < 76 then
      (938698513290710214032071065600000000000:ℤ)
    else
      (if j.val < 77 then
      (-15841718243675949998852140876256380616441856000000000:ℤ)
    else
      (-396042956091898749971303521906409515411046400000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-9901073902297468749282588047660237885276160000000000000:ℤ)
    else
      (if j.val < 80 then
      (-247526847557436718732064701191505947131904000000000000000:ℤ)
    else
      (-6188171188935917968301617529787648678297600000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (-154704279723397949207540438244691216957440000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (-3867606993084948730188510956117280423936000000000000000000000:ℤ)
    else
      (-96690174827123718254712773902932010598400000000000000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (-2417254370678092956367819347573300264960000000000000000000000000:ℤ)
    else
      (if j.val < 86 then
      (-60431359266952323909195483689332506624000000000000000000000000000:ℤ)
    else
      (-63366872974703799995408563505025522465767424000000000:ℤ)))
    else
      (if j.val < 88 then
      (-1584171824367594999885214087625638061644185600000000000:ℤ)
    else
      (if j.val < 89 then
      (15664975979630038405975930946145128431797273423088346726400000000000000:ℤ)
    else
      (391624399490750960149398273653628210794931835577208668160000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (9790609987268774003734956841340705269873295889430216704000000000000000000:ℤ)
    else
      (if j.val < 92 then
      (244765249681719350093373921033517631746832397235755417600000000000000000000:ℤ)
    else
      (6119131242042983752334348025837940793670809930893885440000000000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (152978281051074593808358700645948519841770248272347136000000000000000000000000:ℤ)
    else
      (if j.val < 95 then
      (3824457026276864845208967516148712996044256206808678400000000000000000000000000:ℤ)
    else
      (95611425656921621130224187903717824901106405170216960000000000000000000000000000:ℤ))))))))
def rowRow23 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
      (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (1490116119384765625:ℤ)
    else
      (37252902984619140625:ℤ)))
    else
      (if j.val < 16 then
      (931322574615478515625:ℤ)
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (100:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2500:ℤ)
    else
      (if j.val < 20 then
      (62500:ℤ)
    else
      (1562500:ℤ)))
    else
      (if j.val < 22 then
      (39062500:ℤ)
    else
      (if j.val < 23 then
      (976562500:ℤ)
    else
      (24414062500:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-1582149182423040000:ℤ)
    else
      (if j.val < 26 then
      (-39553729560576000000:ℤ)
    else
      (-988843239014400000000:ℤ)))
    else
      (if j.val < 28 then
      (-24721080975360000000000:ℤ)
    else
      (if j.val < 29 then
      (-618027024384000000000000:ℤ)
    else
      (-15450675609600000000000000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-386266890240000000000000000:ℤ)
    else
      (if j.val < 32 then
      (-9656672256000000000000000000:ℤ)
    else
      (-241416806400000000000000000000:ℤ)))
    else
      (if j.val < 34 then
      (-6035420160000000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (-150885504000000000000000000000000:ℤ)
    else
      (-3772137600000000000000000000000000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-94303440000000000000000000000000000:ℤ)
    else
      (if j.val < 38 then
      (-2357586000000000000000000000000000000:ℤ)
    else
      (-6328596729692160000:ℤ)))
    else
      (if j.val < 40 then
      (-158214918242304000000:ℤ)
    else
      (if j.val < 41 then
      (-3955372956057600000000:ℤ)
    else
      (-98884323901440000000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-2472108097536000000000000:ℤ)
    else
      (if j.val < 44 then
      (-61802702438400000000000000:ℤ)
    else
      (100127841417675756163420913664000000:ℤ)))
    else
      (if j.val < 46 then
      (2503196035441893904085522841600000000:ℤ)
    else
      (if j.val < 47 then
      (62579900886047347602138071040000000000:ℤ)
    else
      (1564497522151183690053451776000000000000:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (39112438053779592251336294400000000000000:ℤ)
    else
      (if j.val < 50 then
      (977810951344489806283407360000000000000000:ℤ)
    else
      (24445273783612245157085184000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (611131844590306128927129600000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (15278296114757653223178240000000000000000000000:ℤ)
    else
      (381957402868941330579456000000000000000000000000:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (9548935071723533264486400000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (238723376793088331612160000000000000000000000000000:ℤ)
    else
      (5968084419827208290304000000000000000000000000000000:ℤ)))
    else
      (if j.val < 58 then
      (400511365670703024653683654656000000:ℤ)
    else
      (if j.val < 59 then
      (10012784141767575616342091366400000000:ℤ)
    else
      (250319603544189390408552284160000000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (6257990088604734760213807104000000000000:ℤ)
    else
      (if j.val < 62 then
      (156449752215118369005345177600000000000000:ℤ)
    else
      (-158417182436759499988521408762563806164418560000000000:ℤ)))
    else
      (if j.val < 64 then
      (-3960429560918987499713035219064095154110464000000000000:ℤ)
    else
      (if j.val < 65 then
      (-99010739022974687492825880476602378852761600000000000000:ℤ)
    else
      (-2475268475574367187320647011915059471319040000000000000000:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (-61881711889359179683016175297876486782976000000000000000000:ℤ)
    else
      (if j.val < 68 then
      (-1547042797233979492075404382446912169574400000000000000000000:ℤ)
    else
      (-38676069930849487301885109561172804239360000000000000000000000:ℤ)))
    else
      (if j.val < 70 then
      (-966901748271237182547127739029320105984000000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (-24172543706780929563678193475733002649600000000000000000000000000:ℤ)
    else
      (-604313592669523239091954836893325066240000000000000000000000000000:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (-15107839816738080977298870922333126656000000000000000000000000000000:ℤ)
    else
      (if j.val < 74 then
      (-633668729747037999954085635050255224657674240000000000:ℤ)
    else
      (-15841718243675949998852140876256380616441856000000000000:ℤ)))
    else
      (if j.val < 76 then
      (-396042956091898749971303521906409515411046400000000000000:ℤ)
    else
      (if j.val < 77 then
      (10025584626963224579824595805532882196350254990776541904896000000000000:ℤ)
    else
      (250639615674080614495614895138322054908756374769413547622400000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (6265990391852015362390372378458051372718909369235338690560000000000000000:ℤ)
    else
      (if j.val < 80 then
      (156649759796300384059759309461451284317972734230883467264000000000000000000:ℤ)
    else
      (3916243994907509601493982736536282107949318355772086681600000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (97906099872687740037349568413407052698732958894302167040000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (2447652496817193500933739210335176317468323972357554176000000000000000000000000:ℤ)
    else
      (61191312420429837523343480258379407936708099308938854400000000000000000000000000:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (1529782810510745938083587006459485198417702482723471360000000000000000000000000000:ℤ)
    else
      (if j.val < 86 then
      (38244570262768648452089675161487129960442562068086784000000000000000000000000000000:ℤ)
    else
      (40102338507852898319298383222131528785401019963106167619584000000000000:ℤ)))
    else
      (if j.val < 88 then
      (1002558462696322457982459580553288219635025499077654190489600000000000000:ℤ)
    else
      (if j.val < 89 then
      (-15861970520862864233642300483453477650630549803492535190918036482519203840000000000000000:ℤ)
    else
      (-396549263021571605841057512086336941265763745087313379772950912062980096000000000000000000:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (-9913731575539290146026437802158423531644093627182834494323772801574502400000000000000000000:ℤ)
    else
      (if j.val < 92 then
      (-247843289388482253650660945053960588291102340679570862358094320039362560000000000000000000000:ℤ)
    else
      (-6196082234712056341266523626349014707277558516989271558952358000984064000000000000000000000000:ℤ)))
    else
      (if j.val < 94 then
      (-154902055867801408531663090658725367681938962924731788973808950024601600000000000000000000000000:ℤ)
    else
      (if j.val < 95 then
      (-3872551396695035213291577266468134192048474073118294724345223750615040000000000000000000000000000:ℤ)
    else
      (-96813784917375880332289431661703354801211851827957368108630593765376000000000000000000000000000000:ℤ))))))))
def rowRow24 (j : Fin 96) : ℤ :=
  (if j.val < 48 then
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
      (4:ℤ)
    else
      (100:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2500:ℤ)
    else
      (if j.val < 20 then
      (62500:ℤ)
    else
      (1562500:ℤ)))
    else
      (if j.val < 22 then
      (39062500:ℤ)
    else
      (if j.val < 23 then
      (976562500:ℤ)
    else
      (24414062500:ℤ))))))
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
      (0:ℤ)))
    else
      (if j.val < 28 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (-3164298364846080000:ℤ)))
    else
      (if j.val < 40 then
      (-79107459121152000000:ℤ)
    else
      (if j.val < 41 then
      (-1977686478028800000000:ℤ)
    else
      (-49442161950720000000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-1236054048768000000000000:ℤ)
    else
      (if j.val < 44 then
      (-30901351219200000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 72 then
      (if j.val < 60 then
      (if j.val < 54 then
      (if j.val < 51 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 57 then
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (100127841417675756163420913664000000:ℤ)
    else
      (if j.val < 59 then
      (2503196035441893904085522841600000000:ℤ)
    else
      (62579900886047347602138071040000000000:ℤ)))))
    else
      (if j.val < 66 then
      (if j.val < 63 then
      (if j.val < 61 then
      (1564497522151183690053451776000000000000:ℤ)
    else
      (if j.val < 62 then
      (39112438053779592251336294400000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 69 then
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 84 then
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (if j.val < 74 then
      (-79208591218379749994260704381281903082209280000000000:ℤ)
    else
      (-1980214780459493749856517609532047577055232000000000000:ℤ)))
    else
      (if j.val < 76 then
      (-49505369511487343746412940238301189426380800000000000000:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (0:ℤ)
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 90 then
      (if j.val < 87 then
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (2506396156740806144956148951383220549087563747694135476224000000000000:ℤ)))
    else
      (if j.val < 88 then
      (62659903918520153623903723784580513727189093692353386905600000000000000:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 93 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (if j.val < 92 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (if j.val < 95 then
      (0:ℤ)
    else
      (0:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK20L3D8
