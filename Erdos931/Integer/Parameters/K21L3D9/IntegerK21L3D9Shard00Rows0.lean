module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 21+3, integer slope 9: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 108→Col 5 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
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
      (if i.val < 11 then
      (if i.val < 10 then
      ⟨18,0,0,by decide⟩
    else
      ⟨20,0,0,by decide⟩)
    else
      (if i.val < 12 then
      ⟨22,0,0,by decide⟩
    else
      ⟨24,0,0,by decide⟩))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      ⟨26,0,0,by decide⟩
    else
      (if i.val < 15 then
      ⟨28,0,0,by decide⟩
    else
      ⟨30,0,0,by decide⟩))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩)
    else
      (if i.val < 19 then
      ⟨4,2,0,by decide⟩
    else
      ⟨6,2,0,by decide⟩)))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      ⟨8,2,0,by decide⟩
    else
      (if i.val < 22 then
      ⟨10,2,0,by decide⟩
    else
      ⟨12,2,0,by decide⟩))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      ⟨0,0,1,by decide⟩
    else
      ⟨2,0,1,by decide⟩)
    else
      (if i.val < 26 then
      ⟨4,0,1,by decide⟩
    else
      ⟨6,0,1,by decide⟩)))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      ⟨8,0,1,by decide⟩
    else
      (if i.val < 29 then
      ⟨10,0,1,by decide⟩
    else
      ⟨12,0,1,by decide⟩))
    else
      (if i.val < 31 then
      ⟨14,0,1,by decide⟩
    else
      (if i.val < 32 then
      ⟨16,0,1,by decide⟩
    else
      ⟨18,0,1,by decide⟩)))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      ⟨20,0,1,by decide⟩
    else
      (if i.val < 35 then
      ⟨22,0,1,by decide⟩
    else
      ⟨24,0,1,by decide⟩))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      ⟨26,0,1,by decide⟩
    else
      ⟨28,0,1,by decide⟩)
    else
      (if i.val < 39 then
      ⟨0,2,1,by decide⟩
    else
      ⟨2,2,1,by decide⟩))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      ⟨4,2,1,by decide⟩
    else
      (if i.val < 42 then
      ⟨6,2,1,by decide⟩
    else
      ⟨8,2,1,by decide⟩))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      ⟨10,2,1,by decide⟩
    else
      ⟨0,0,2,by decide⟩)
    else
      (if i.val < 46 then
      ⟨2,0,2,by decide⟩
    else
      ⟨4,0,2,by decide⟩)))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      ⟨6,0,2,by decide⟩
    else
      (if i.val < 49 then
      ⟨8,0,2,by decide⟩
    else
      ⟨10,0,2,by decide⟩))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      ⟨12,0,2,by decide⟩
    else
      ⟨14,0,2,by decide⟩)
    else
      (if i.val < 53 then
      ⟨16,0,2,by decide⟩
    else
      ⟨18,0,2,by decide⟩))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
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
      ⟨26,0,2,by decide⟩
    else
      (if i.val < 59 then
      ⟨0,2,2,by decide⟩
    else
      ⟨2,2,2,by decide⟩)))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      ⟨4,2,2,by decide⟩
    else
      (if i.val < 62 then
      ⟨6,2,2,by decide⟩
    else
      ⟨8,2,2,by decide⟩))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      ⟨0,0,3,by decide⟩
    else
      ⟨2,0,3,by decide⟩)
    else
      (if i.val < 66 then
      ⟨4,0,3,by decide⟩
    else
      ⟨6,0,3,by decide⟩))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      ⟨8,0,3,by decide⟩
    else
      (if i.val < 69 then
      ⟨10,0,3,by decide⟩
    else
      ⟨12,0,3,by decide⟩))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      ⟨14,0,3,by decide⟩
    else
      ⟨16,0,3,by decide⟩)
    else
      (if i.val < 73 then
      ⟨18,0,3,by decide⟩
    else
      ⟨20,0,3,by decide⟩)))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      ⟨22,0,3,by decide⟩
    else
      (if i.val < 76 then
      ⟨24,0,3,by decide⟩
    else
      ⟨0,2,3,by decide⟩))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      ⟨2,2,3,by decide⟩
    else
      ⟨4,2,3,by decide⟩)
    else
      (if i.val < 80 then
      ⟨6,2,3,by decide⟩
    else
      ⟨0,0,4,by decide⟩)))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      ⟨2,0,4,by decide⟩
    else
      (if i.val < 83 then
      ⟨4,0,4,by decide⟩
    else
      ⟨6,0,4,by decide⟩))
    else
      (if i.val < 85 then
      ⟨8,0,4,by decide⟩
    else
      (if i.val < 86 then
      ⟨10,0,4,by decide⟩
    else
      ⟨12,0,4,by decide⟩)))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      ⟨14,0,4,by decide⟩
    else
      (if i.val < 89 then
      ⟨16,0,4,by decide⟩
    else
      ⟨18,0,4,by decide⟩))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      ⟨20,0,4,by decide⟩
    else
      ⟨22,0,4,by decide⟩)
    else
      (if i.val < 93 then
      ⟨0,2,4,by decide⟩
    else
      ⟨2,2,4,by decide⟩))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      ⟨4,2,4,by decide⟩
    else
      (if i.val < 96 then
      ⟨0,0,5,by decide⟩
    else
      ⟨2,0,5,by decide⟩))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      ⟨4,0,5,by decide⟩
    else
      ⟨6,0,5,by decide⟩)
    else
      (if i.val < 100 then
      ⟨8,0,5,by decide⟩
    else
      ⟨10,0,5,by decide⟩)))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      ⟨12,0,5,by decide⟩
    else
      (if i.val < 103 then
      ⟨14,0,5,by decide⟩
    else
      ⟨16,0,5,by decide⟩))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      ⟨18,0,5,by decide⟩
    else
      ⟨20,0,5,by decide⟩)
    else
      (if i.val < 107 then
      ⟨0,2,5,by decide⟩
    else
      ⟨2,2,5,by decide⟩)))))))
def rowRow0 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-3451961852559360000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (11916040631525048667382323609600000000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-41133717693571813069897069022045117513465856000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (141992024332155880668836021189488317207512388148857573212160000000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (-490151051362282535716720903800497451212560116820467369544618394672273817600000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow1 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (-6903923705118720000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (35748121894575146002146970828800000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (-164534870774287252279588276088180470053863424000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (709960121660779403344180105947441586037561940744287866060800000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow2 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-6903923705118720000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (47664162526100194669529294438400000000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-329069741548574504559176552176360940107726848000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (2271872389314494090701376339031813075320198210381721171394560000000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (-15684833643593041142935068921615918438801923738254955825427788629512762163200000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow3 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1725980926279680000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (6903923705118720000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (2979010157881262166845580902400000000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (11916040631525048667382323609600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (5141714711696476633737133627755639689183232000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (20566858846785906534948534511022558756732928000000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (8874501520759742541802251324343019825469524259303598325760000000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (35498006083038970167209005297372079301878097037214393303040000000000000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (15317220355071329241147528243765545350392503650639605298269324833508556800000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (61268881420285316964590112975062181401570014602558421193077299334034227200000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow4 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (4:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (3451961852559360000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (13807847410237440000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (8937030473643786500536742707200000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (35748121894575146002146970828800000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (20566858846785906534948534511022558756732928000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (82267435387143626139794138044090235026931712000000000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (44372507603798712709011256621715099127347621296517991628800000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (177490030415194850836045026486860396509390485186071966515200000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow5 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (3451961852559360000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (13807847410237440000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (11916040631525048667382323609600000000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (47664162526100194669529294438400000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (41133717693571813069897069022045117513465856000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (164534870774287252279588276088180470053863424000000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (141992024332155880668836021189488317207512388148857573212160000000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (567968097328623522675344084757953268830049552595430292848640000000000000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (490151051362282535716720903800497451212560116820467369544618394672273817600000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (1960604205449130142866883615201989804850240467281869478178473578689095270400000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow6 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (6903923705118720000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (11916040631525048667382323609600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (20566858846785906534948534511022558756732928000000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (35498006083038970167209005297372079301878097037214393303040000000000000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (61268881420285316964590112975062181401570014602558421193077299334034227200000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow7 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (4:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
    else
      (16777216:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (if j.val < 15 then
      (268435456:ℤ)
    else
      (1073741824:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (3797158037815296000:ℤ)
    else
      (15188632151261184000:ℤ))
    else
      (if j.val < 26 then
      (60754528605044736000:ℤ)
    else
      (243018114420178944000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (972072457680715776000:ℤ)
    else
      (if j.val < 29 then
      (3888289830722863104000:ℤ)
    else
      (15553159322891452416000:ℤ)))
    else
      (if j.val < 31 then
      (62212637291565809664000:ℤ)
    else
      (if j.val < 32 then
      (248850549166263238656000:ℤ)
    else
      (995402196665052954624000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (3981608786660211818496000:ℤ)
    else
      (if j.val < 35 then
      (15926435146640847273984000:ℤ)
    else
      (63705740586563389095936000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (254822962346253556383744000:ℤ)
    else
      (1019291849385014225534976000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (14418409164145308887532611567616000000:ℤ))
    else
      (if j.val < 46 then
      (57673636656581235550130446270464000000:ℤ)
    else
      (230694546626324942200521785081856000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (922778186505299768802087140327424000000:ℤ)
    else
      (if j.val < 49 then
      (3691112746021199075208348561309696000000:ℤ)
    else
      (14764450984084796300833394245238784000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (59057803936339185203333576980955136000000:ℤ)
    else
      (236231215745356740813334307923820544000000:ℤ))
    else
      (if j.val < 53 then
      (944924862981426963253337231695282176000000:ℤ)
    else
      (3779699451925707853013348926781128704000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (15118797807702831412053395707124514816000000:ℤ)
    else
      (if j.val < 56 then
      (60475191230811325648213582828498059264000000:ℤ)
    else
      (241900764923245302592854331313992237056000000:ℤ)))
    else
      (if j.val < 58 then
      (967603059692981210371417325255968948224000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (54748978250144083196032998868342051410423054336000000000:ℤ)
    else
      (218995913000576332784131995473368205641692217344000000000:ℤ))
    else
      (if j.val < 66 then
      (875983652002305331136527981893472822566768869376000000000:ℤ)
    else
      (3503934608009221324546111927573891290267075477504000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (14015738432036885298184447710295565161068301910016000000000:ℤ)
    else
      (if j.val < 69 then
      (56062953728147541192737790841182260644273207640064000000000:ℤ)
    else
      (224251814912590164770951163364729042577092830560256000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (897007259650360659083804653458916170308371322241024000000000:ℤ)
    else
      (3588029038601442636335218613835664681233485288964096000000000:ℤ))
    else
      (if j.val < 73 then
      (14352116154405770545340874455342658724933941155856384000000000:ℤ)
    else
      (57408464617623082181363497821370634899735764623425536000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (229633858470492328725453991285482539598943058493702144000000000:ℤ)
    else
      (if j.val < 76 then
      (918535433881969314901815965141930158395772233974808576000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (207890522824709424887242818623529845223518887488742372939923456000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (831562091298837699548971274494119380894075549954969491759693824000000000000:ℤ)
    else
      (if j.val < 83 then
      (3326248365195350798195885097976477523576302199819877967038775296000000000000:ℤ)
    else
      (13304993460781403192783540391905910094305208799279511868155101184000000000000:ℤ)))
    else
      (if j.val < 85 then
      (53219973843125612771134161567623640377220835197118047472620404736000000000000:ℤ)
    else
      (if j.val < 86 then
      (212879895372502451084536646270494561508883340788472189890481618944000000000000:ℤ)
    else
      (851519581490009804338146585081978246035533363153888759561926475776000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (3406078325960039217352586340327912984142133452615555038247705903104000000000000:ℤ)
    else
      (if j.val < 89 then
      (13624313303840156869410345361311651936568533810462220152990823612416000000000000:ℤ)
    else
      (54497253215360627477641381445246607746274135241848880611963294449664000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (217989012861442509910565525780986430985096540967395522447853177798656000000000000:ℤ)
    else
      (871956051445770039642262103123945723940386163869582089791412711194624000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (789393169729469646597136182779739150152340193740530903325303370803643705982976000000000000000:ℤ)
    else
      (3157572678917878586388544731118956600609360774962123613301213483214574823931904000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (12630290715671514345554178924475826402437443099848494453204853932858299295727616000000000000000:ℤ)
    else
      (50521162862686057382216715697903305609749772399393977812819415731433197182910464000000000000000:ℤ))
    else
      (if j.val < 100 then
      (202084651450744229528866862791613222438999089597575911251277662925732788731641856000000000000000:ℤ)
    else
      (808338605802976918115467451166452889755996358390303645005110651702931154926567424000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (3233354423211907672461869804665811559023985433561214580020442606811724619706269696000000000000000:ℤ)
    else
      (if j.val < 103 then
      (12933417692847630689847479218663246236095941734244858320081770427246898478825078784000000000000000:ℤ)
    else
      (51733670771390522759389916874652984944383766936979433280327081708987593915300315136000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (206934683085562091037559667498611939777535067747917733121308326835950375661201260544000000000000000:ℤ)
    else
      (827738732342248364150238669994447759110140270991670932485233307343801502644805042176000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow8 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 26 then
      (16:ℤ)
    else
      (64:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (256:ℤ)
    else
      (if j.val < 29 then
      (1024:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 31 then
      (16384:ℤ)
    else
      (if j.val < 32 then
      (65536:ℤ)
    else
      (262144:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (1048576:ℤ)
    else
      (if j.val < 35 then
      (4194304:ℤ)
    else
      (16777216:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (67108864:ℤ)
    else
      (268435456:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (7594316075630592000:ℤ))
    else
      (if j.val < 46 then
      (30377264302522368000:ℤ)
    else
      (121509057210089472000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (486036228840357888000:ℤ)
    else
      (if j.val < 49 then
      (1944144915361431552000:ℤ)
    else
      (7776579661445726208000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (31106318645782904832000:ℤ)
    else
      (124425274583131619328000:ℤ))
    else
      (if j.val < 53 then
      (497701098332526477312000:ℤ)
    else
      (1990804393330105909248000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (7963217573320423636992000:ℤ)
    else
      (if j.val < 56 then
      (31852870293281694547968000:ℤ)
    else
      (127411481173126778191872000:ℤ)))
    else
      (if j.val < 58 then
      (509645924692507112767488000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (43255227492435926662597834702848000000:ℤ)
    else
      (173020909969743706650391338811392000000:ℤ))
    else
      (if j.val < 66 then
      (692083639878974826601565355245568000000:ℤ)
    else
      (2768334559515899306406261420982272000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (11073338238063597225625045683929088000000:ℤ)
    else
      (if j.val < 69 then
      (44293352952254388902500182735716352000000:ℤ)
    else
      (177173411809017555610000730942865408000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (708693647236070222440002923771461632000000:ℤ)
    else
      (2834774588944280889760011695085846528000000:ℤ))
    else
      (if j.val < 73 then
      (11339098355777123559040046780343386112000000:ℤ)
    else
      (45356393423108494236160187121373544448000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (181425573692433976944640748485494177792000000:ℤ)
    else
      (if j.val < 76 then
      (725702294769735907778562993941976711168000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (218995913000576332784131995473368205641692217344000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (875983652002305331136527981893472822566768869376000000000:ℤ)
    else
      (if j.val < 83 then
      (3503934608009221324546111927573891290267075477504000000000:ℤ)
    else
      (14015738432036885298184447710295565161068301910016000000000:ℤ)))
    else
      (if j.val < 85 then
      (56062953728147541192737790841182260644273207640064000000000:ℤ)
    else
      (if j.val < 86 then
      (224251814912590164770951163364729042577092830560256000000000:ℤ)
    else
      (897007259650360659083804653458916170308371322241024000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (3588029038601442636335218613835664681233485288964096000000000:ℤ)
    else
      (if j.val < 89 then
      (14352116154405770545340874455342658724933941155856384000000000:ℤ)
    else
      (57408464617623082181363497821370634899735764623425536000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (229633858470492328725453991285482539598943058493702144000000000:ℤ)
    else
      (918535433881969314901815965141930158395772233974808576000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (1039452614123547124436214093117649226117594437443711864699617280000000000000:ℤ)
    else
      (4157810456494188497744856372470596904470377749774847458798469120000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (16631241825976753990979425489882387617881510999099389835193876480000000000000:ℤ)
    else
      (66524967303907015963917701959529550471526043996397559340775505920000000000000:ℤ))
    else
      (if j.val < 100 then
      (266099869215628063855670807838118201886104175985590237363102023680000000000000:ℤ)
    else
      (1064399476862512255422683231352472807544416703942360949452408094720000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (4257597907450049021690732925409891230177666815769443797809632378880000000000000:ℤ)
    else
      (if j.val < 103 then
      (17030391629800196086762931701639564920710667263077775191238529515520000000000000:ℤ)
    else
      (68121566519200784347051726806558259682842669052311100764954118062080000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (272486266076803137388206907226233038731370676209244403059816472248320000000000000:ℤ)
    else
      (1089945064307212549552827628904932154925482704836977612239265888993280000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow9 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (4:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
    else
      (16777216:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (if j.val < 15 then
      (268435456:ℤ)
    else
      (1073741824:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (7594316075630592000:ℤ)
    else
      (30377264302522368000:ℤ))
    else
      (if j.val < 26 then
      (121509057210089472000:ℤ)
    else
      (486036228840357888000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (1944144915361431552000:ℤ)
    else
      (if j.val < 29 then
      (7776579661445726208000:ℤ)
    else
      (31106318645782904832000:ℤ)))
    else
      (if j.val < 31 then
      (124425274583131619328000:ℤ)
    else
      (if j.val < 32 then
      (497701098332526477312000:ℤ)
    else
      (1990804393330105909248000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (7963217573320423636992000:ℤ)
    else
      (if j.val < 35 then
      (31852870293281694547968000:ℤ)
    else
      (127411481173126778191872000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (509645924692507112767488000:ℤ)
    else
      (2038583698770028451069952000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (57673636656581235550130446270464000000:ℤ))
    else
      (if j.val < 46 then
      (230694546626324942200521785081856000000:ℤ)
    else
      (922778186505299768802087140327424000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (3691112746021199075208348561309696000000:ℤ)
    else
      (if j.val < 49 then
      (14764450984084796300833394245238784000000:ℤ)
    else
      (59057803936339185203333576980955136000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (236231215745356740813334307923820544000000:ℤ)
    else
      (944924862981426963253337231695282176000000:ℤ))
    else
      (if j.val < 53 then
      (3779699451925707853013348926781128704000000:ℤ)
    else
      (15118797807702831412053395707124514816000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (60475191230811325648213582828498059264000000:ℤ)
    else
      (if j.val < 56 then
      (241900764923245302592854331313992237056000000:ℤ)
    else
      (967603059692981210371417325255968948224000000:ℤ)))
    else
      (if j.val < 58 then
      (3870412238771924841485669301023875792896000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (437991826001152665568263990946736411283384434688000000000:ℤ)
    else
      (1751967304004610662273055963786945645133537738752000000000:ℤ))
    else
      (if j.val < 66 then
      (7007869216018442649092223855147782580534150955008000000000:ℤ)
    else
      (28031476864073770596368895420591130322136603820032000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (112125907456295082385475581682364521288546415280128000000000:ℤ)
    else
      (if j.val < 69 then
      (448503629825180329541902326729458085154185661120512000000000:ℤ)
    else
      (1794014519300721318167609306917832340616742644482048000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (7176058077202885272670437227671329362466970577928192000000000:ℤ)
    else
      (28704232308811541090681748910685317449867882311712768000000000:ℤ))
    else
      (if j.val < 73 then
      (114816929235246164362726995642741269799471529246851072000000000:ℤ)
    else
      (459267716940984657450907982570965079197886116987404288000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (1837070867763938629803631930283860316791544467949617152000000000:ℤ)
    else
      (if j.val < 76 then
      (7348283471055754519214527721135441267166177871798468608000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (3326248365195350798195885097976477523576302199819877967038775296000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (13304993460781403192783540391905910094305208799279511868155101184000000000000:ℤ)
    else
      (if j.val < 83 then
      (53219973843125612771134161567623640377220835197118047472620404736000000000000:ℤ)
    else
      (212879895372502451084536646270494561508883340788472189890481618944000000000000:ℤ)))
    else
      (if j.val < 85 then
      (851519581490009804338146585081978246035533363153888759561926475776000000000000:ℤ)
    else
      (if j.val < 86 then
      (3406078325960039217352586340327912984142133452615555038247705903104000000000000:ℤ)
    else
      (13624313303840156869410345361311651936568533810462220152990823612416000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (54497253215360627477641381445246607746274135241848880611963294449664000000000000:ℤ)
    else
      (if j.val < 89 then
      (217989012861442509910565525780986430985096540967395522447853177798656000000000000:ℤ)
    else
      (871956051445770039642262103123945723940386163869582089791412711194624000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (3487824205783080158569048412495782895761544655478328359165650844778496000000000000:ℤ)
    else
      (13951296823132320634276193649983131583046178621913313436662603379113984000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (25260581431343028691108357848951652804874886199696988906409707865716598591455232000000000000000:ℤ)
    else
      (101042325725372114764433431395806611219499544798787955625638831462866394365820928000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (404169302901488459057733725583226444877998179195151822502555325851465577463283712000000000000000:ℤ)
    else
      (1616677211605953836230934902332905779511992716780607290010221303405862309853134848000000000000000:ℤ))
    else
      (if j.val < 100 then
      (6466708846423815344923739609331623118047970867122429160040885213623449239412539392000000000000000:ℤ)
    else
      (25866835385695261379694958437326492472191883468489716640163540854493796957650157568000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (103467341542781045518779833749305969888767533873958866560654163417975187830600630272000000000000000:ℤ)
    else
      (if j.val < 103 then
      (413869366171124182075119334997223879555070135495835466242616653671900751322402521088000000000000000:ℤ)
    else
      (1655477464684496728300477339988895518220280541983341864970466614687603005289610084352000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (6621909858737986913201909359955582072881122167933367459881866458750412021158440337408000000000000000:ℤ)
    else
      (26487639434951947652807637439822328291524488671733469839527465835001648084633761349632000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow10 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (4:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
    else
      (16777216:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (if j.val < 15 then
      (268435456:ℤ)
    else
      (1073741824:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 19 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (1024:ℤ)
    else
      (if j.val < 22 then
      (4096:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-1898579018907648000:ℤ)
    else
      (-7594316075630592000:ℤ))
    else
      (if j.val < 26 then
      (-30377264302522368000:ℤ)
    else
      (-121509057210089472000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-486036228840357888000:ℤ)
    else
      (if j.val < 29 then
      (-1944144915361431552000:ℤ)
    else
      (-7776579661445726208000:ℤ)))
    else
      (if j.val < 31 then
      (-31106318645782904832000:ℤ)
    else
      (if j.val < 32 then
      (-124425274583131619328000:ℤ)
    else
      (-497701098332526477312000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-1990804393330105909248000:ℤ)
    else
      (if j.val < 35 then
      (-7963217573320423636992000:ℤ)
    else
      (-31852870293281694547968000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-127411481173126778191872000:ℤ)
    else
      (-509645924692507112767488000:ℤ))
    else
      (if j.val < 39 then
      (-7594316075630592000:ℤ)
    else
      (-30377264302522368000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-121509057210089472000:ℤ)
    else
      (if j.val < 42 then
      (-486036228840357888000:ℤ)
    else
      (-1944144915361431552000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-7776579661445726208000:ℤ)
    else
      (3604602291036327221883152891904000000:ℤ))
    else
      (if j.val < 46 then
      (14418409164145308887532611567616000000:ℤ)
    else
      (57673636656581235550130446270464000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (230694546626324942200521785081856000000:ℤ)
    else
      (if j.val < 49 then
      (922778186505299768802087140327424000000:ℤ)
    else
      (3691112746021199075208348561309696000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (14764450984084796300833394245238784000000:ℤ)
    else
      (59057803936339185203333576980955136000000:ℤ))
    else
      (if j.val < 53 then
      (236231215745356740813334307923820544000000:ℤ)
    else
      (944924862981426963253337231695282176000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (3779699451925707853013348926781128704000000:ℤ)
    else
      (if j.val < 56 then
      (15118797807702831412053395707124514816000000:ℤ)
    else
      (60475191230811325648213582828498059264000000:ℤ)))
    else
      (if j.val < 58 then
      (241900764923245302592854331313992237056000000:ℤ)
    else
      (if j.val < 59 then
      (14418409164145308887532611567616000000:ℤ)
    else
      (57673636656581235550130446270464000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (230694546626324942200521785081856000000:ℤ)
    else
      (if j.val < 62 then
      (922778186505299768802087140327424000000:ℤ)
    else
      (3691112746021199075208348561309696000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-6843622281268010399504124858542756426302881792000000000:ℤ)
    else
      (-27374489125072041598016499434171025705211527168000000000:ℤ))
    else
      (if j.val < 66 then
      (-109497956500288166392065997736684102820846108672000000000:ℤ)
    else
      (-437991826001152665568263990946736411283384434688000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (-1751967304004610662273055963786945645133537738752000000000:ℤ)
    else
      (if j.val < 69 then
      (-7007869216018442649092223855147782580534150955008000000000:ℤ)
    else
      (-28031476864073770596368895420591130322136603820032000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (-112125907456295082385475581682364521288546415280128000000000:ℤ)
    else
      (-448503629825180329541902326729458085154185661120512000000000:ℤ))
    else
      (if j.val < 73 then
      (-1794014519300721318167609306917832340616742644482048000000000:ℤ)
    else
      (-7176058077202885272670437227671329362466970577928192000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (-28704232308811541090681748910685317449867882311712768000000000:ℤ)
    else
      (if j.val < 76 then
      (-114816929235246164362726995642741269799471529246851072000000000:ℤ)
    else
      (-27374489125072041598016499434171025705211527168000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (-109497956500288166392065997736684102820846108672000000000:ℤ)
    else
      (-437991826001152665568263990946736411283384434688000000000:ℤ))
    else
      (if j.val < 80 then
      (-1751967304004610662273055963786945645133537738752000000000:ℤ)
    else
      (12993157676544339055452676163970615326469930468046398308745216000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (51972630706177356221810704655882461305879721872185593234980864000000000000:ℤ)
    else
      (if j.val < 83 then
      (207890522824709424887242818623529845223518887488742372939923456000000000000:ℤ)
    else
      (831562091298837699548971274494119380894075549954969491759693824000000000000:ℤ)))
    else
      (if j.val < 85 then
      (3326248365195350798195885097976477523576302199819877967038775296000000000000:ℤ)
    else
      (if j.val < 86 then
      (13304993460781403192783540391905910094305208799279511868155101184000000000000:ℤ)
    else
      (53219973843125612771134161567623640377220835197118047472620404736000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (212879895372502451084536646270494561508883340788472189890481618944000000000000:ℤ)
    else
      (if j.val < 89 then
      (851519581490009804338146585081978246035533363153888759561926475776000000000000:ℤ)
    else
      (3406078325960039217352586340327912984142133452615555038247705903104000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (13624313303840156869410345361311651936568533810462220152990823612416000000000000:ℤ)
    else
      (54497253215360627477641381445246607746274135241848880611963294449664000000000000:ℤ))
    else
      (if j.val < 93 then
      (51972630706177356221810704655882461305879721872185593234980864000000000000:ℤ)
    else
      (207890522824709424887242818623529845223518887488742372939923456000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (831562091298837699548971274494119380894075549954969491759693824000000000000:ℤ)
    else
      (if j.val < 96 then
      (-24668536554045926456160505711866848442260631054391590728915730337613865811968000000000000000:ℤ)
    else
      (-98674146216183705824642022847467393769042524217566362915662921350455463247872000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (-394696584864734823298568091389869575076170096870265451662651685401821852991488000000000000000:ℤ)
    else
      (-1578786339458939293194272365559478300304680387481061806650606741607287411965952000000000000000:ℤ))
    else
      (if j.val < 100 then
      (-6315145357835757172777089462237913201218721549924247226602426966429149647863808000000000000000:ℤ)
    else
      (-25260581431343028691108357848951652804874886199696988906409707865716598591455232000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (-101042325725372114764433431395806611219499544798787955625638831462866394365820928000000000000000:ℤ)
    else
      (if j.val < 103 then
      (-404169302901488459057733725583226444877998179195151822502555325851465577463283712000000000000000:ℤ)
    else
      (-1616677211605953836230934902332905779511992716780607290010221303405862309853134848000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (-6466708846423815344923739609331623118047970867122429160040885213623449239412539392000000000000000:ℤ)
    else
      (-25866835385695261379694958437326492472191883468489716640163540854493796957650157568000000000000000:ℤ))
    else
      (if j.val < 107 then
      (-98674146216183705824642022847467393769042524217566362915662921350455463247872000000000000000:ℤ)
    else
      (-394696584864734823298568091389869575076170096870265451662651685401821852991488000000000000000:ℤ))))))))
def rowRow11 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 26 then
      (16:ℤ)
    else
      (64:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (256:ℤ)
    else
      (if j.val < 29 then
      (1024:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 31 then
      (16384:ℤ)
    else
      (if j.val < 32 then
      (65536:ℤ)
    else
      (262144:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (1048576:ℤ)
    else
      (if j.val < 35 then
      (4194304:ℤ)
    else
      (16777216:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (67108864:ℤ)
    else
      (268435456:ℤ))
    else
      (if j.val < 39 then
      (4:ℤ)
    else
      (16:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (64:ℤ)
    else
      (if j.val < 42 then
      (256:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4096:ℤ)
    else
      (-3797158037815296000:ℤ))
    else
      (if j.val < 46 then
      (-15188632151261184000:ℤ)
    else
      (-60754528605044736000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-243018114420178944000:ℤ)
    else
      (if j.val < 49 then
      (-972072457680715776000:ℤ)
    else
      (-3888289830722863104000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-15553159322891452416000:ℤ)
    else
      (-62212637291565809664000:ℤ))
    else
      (if j.val < 53 then
      (-248850549166263238656000:ℤ)
    else
      (-995402196665052954624000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (-3981608786660211818496000:ℤ)
    else
      (if j.val < 56 then
      (-15926435146640847273984000:ℤ)
    else
      (-63705740586563389095936000:ℤ)))
    else
      (if j.val < 58 then
      (-254822962346253556383744000:ℤ)
    else
      (if j.val < 59 then
      (-15188632151261184000:ℤ)
    else
      (-60754528605044736000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (-243018114420178944000:ℤ)
    else
      (if j.val < 62 then
      (-972072457680715776000:ℤ)
    else
      (-3888289830722863104000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (10813806873108981665649458675712000000:ℤ)
    else
      (43255227492435926662597834702848000000:ℤ))
    else
      (if j.val < 66 then
      (173020909969743706650391338811392000000:ℤ)
    else
      (692083639878974826601565355245568000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (2768334559515899306406261420982272000000:ℤ)
    else
      (if j.val < 69 then
      (11073338238063597225625045683929088000000:ℤ)
    else
      (44293352952254388902500182735716352000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (177173411809017555610000730942865408000000:ℤ)
    else
      (708693647236070222440002923771461632000000:ℤ))
    else
      (if j.val < 73 then
      (2834774588944280889760011695085846528000000:ℤ)
    else
      (11339098355777123559040046780343386112000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (45356393423108494236160187121373544448000000:ℤ)
    else
      (if j.val < 76 then
      (181425573692433976944640748485494177792000000:ℤ)
    else
      (43255227492435926662597834702848000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (173020909969743706650391338811392000000:ℤ)
    else
      (692083639878974826601565355245568000000:ℤ))
    else
      (if j.val < 80 then
      (2768334559515899306406261420982272000000:ℤ)
    else
      (-27374489125072041598016499434171025705211527168000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (-109497956500288166392065997736684102820846108672000000000:ℤ)
    else
      (if j.val < 83 then
      (-437991826001152665568263990946736411283384434688000000000:ℤ)
    else
      (-1751967304004610662273055963786945645133537738752000000000:ℤ)))
    else
      (if j.val < 85 then
      (-7007869216018442649092223855147782580534150955008000000000:ℤ)
    else
      (if j.val < 86 then
      (-28031476864073770596368895420591130322136603820032000000000:ℤ)
    else
      (-112125907456295082385475581682364521288546415280128000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (-448503629825180329541902326729458085154185661120512000000000:ℤ)
    else
      (if j.val < 89 then
      (-1794014519300721318167609306917832340616742644482048000000000:ℤ)
    else
      (-7176058077202885272670437227671329362466970577928192000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (-28704232308811541090681748910685317449867882311712768000000000:ℤ)
    else
      (-114816929235246164362726995642741269799471529246851072000000000:ℤ))
    else
      (if j.val < 93 then
      (-109497956500288166392065997736684102820846108672000000000:ℤ)
    else
      (-437991826001152665568263990946736411283384434688000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (-1751967304004610662273055963786945645133537738752000000000:ℤ)
    else
      (if j.val < 96 then
      (64965788382721695277263380819853076632349652340231991543726080000000000000:ℤ)
    else
      (259863153530886781109053523279412306529398609360927966174904320000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (1039452614123547124436214093117649226117594437443711864699617280000000000000:ℤ)
    else
      (4157810456494188497744856372470596904470377749774847458798469120000000000000:ℤ))
    else
      (if j.val < 100 then
      (16631241825976753990979425489882387617881510999099389835193876480000000000000:ℤ)
    else
      (66524967303907015963917701959529550471526043996397559340775505920000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (266099869215628063855670807838118201886104175985590237363102023680000000000000:ℤ)
    else
      (if j.val < 103 then
      (1064399476862512255422683231352472807544416703942360949452408094720000000000000:ℤ)
    else
      (4257597907450049021690732925409891230177666815769443797809632378880000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (17030391629800196086762931701639564920710667263077775191238529515520000000000000:ℤ)
    else
      (68121566519200784347051726806558259682842669052311100764954118062080000000000000:ℤ))
    else
      (if j.val < 107 then
      (259863153530886781109053523279412306529398609360927966174904320000000000000:ℤ)
    else
      (1039452614123547124436214093117649226117594437443711864699617280000000000000:ℤ))))))))
def rowRow12 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (4:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
    else
      (16777216:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (if j.val < 15 then
      (268435456:ℤ)
    else
      (1073741824:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 19 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (1024:ℤ)
    else
      (if j.val < 22 then
      (4096:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-3797158037815296000:ℤ)
    else
      (-15188632151261184000:ℤ))
    else
      (if j.val < 26 then
      (-60754528605044736000:ℤ)
    else
      (-243018114420178944000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-972072457680715776000:ℤ)
    else
      (if j.val < 29 then
      (-3888289830722863104000:ℤ)
    else
      (-15553159322891452416000:ℤ)))
    else
      (if j.val < 31 then
      (-62212637291565809664000:ℤ)
    else
      (if j.val < 32 then
      (-248850549166263238656000:ℤ)
    else
      (-995402196665052954624000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-3981608786660211818496000:ℤ)
    else
      (if j.val < 35 then
      (-15926435146640847273984000:ℤ)
    else
      (-63705740586563389095936000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-254822962346253556383744000:ℤ)
    else
      (-1019291849385014225534976000:ℤ))
    else
      (if j.val < 39 then
      (-15188632151261184000:ℤ)
    else
      (-60754528605044736000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-243018114420178944000:ℤ)
    else
      (if j.val < 42 then
      (-972072457680715776000:ℤ)
    else
      (-3888289830722863104000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-15553159322891452416000:ℤ)
    else
      (14418409164145308887532611567616000000:ℤ))
    else
      (if j.val < 46 then
      (57673636656581235550130446270464000000:ℤ)
    else
      (230694546626324942200521785081856000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (922778186505299768802087140327424000000:ℤ)
    else
      (if j.val < 49 then
      (3691112746021199075208348561309696000000:ℤ)
    else
      (14764450984084796300833394245238784000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (59057803936339185203333576980955136000000:ℤ)
    else
      (236231215745356740813334307923820544000000:ℤ))
    else
      (if j.val < 53 then
      (944924862981426963253337231695282176000000:ℤ)
    else
      (3779699451925707853013348926781128704000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (15118797807702831412053395707124514816000000:ℤ)
    else
      (if j.val < 56 then
      (60475191230811325648213582828498059264000000:ℤ)
    else
      (241900764923245302592854331313992237056000000:ℤ)))
    else
      (if j.val < 58 then
      (967603059692981210371417325255968948224000000:ℤ)
    else
      (if j.val < 59 then
      (57673636656581235550130446270464000000:ℤ)
    else
      (230694546626324942200521785081856000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (922778186505299768802087140327424000000:ℤ)
    else
      (if j.val < 62 then
      (3691112746021199075208348561309696000000:ℤ)
    else
      (14764450984084796300833394245238784000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-54748978250144083196032998868342051410423054336000000000:ℤ)
    else
      (-218995913000576332784131995473368205641692217344000000000:ℤ))
    else
      (if j.val < 66 then
      (-875983652002305331136527981893472822566768869376000000000:ℤ)
    else
      (-3503934608009221324546111927573891290267075477504000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (-14015738432036885298184447710295565161068301910016000000000:ℤ)
    else
      (if j.val < 69 then
      (-56062953728147541192737790841182260644273207640064000000000:ℤ)
    else
      (-224251814912590164770951163364729042577092830560256000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (-897007259650360659083804653458916170308371322241024000000000:ℤ)
    else
      (-3588029038601442636335218613835664681233485288964096000000000:ℤ))
    else
      (if j.val < 73 then
      (-14352116154405770545340874455342658724933941155856384000000000:ℤ)
    else
      (-57408464617623082181363497821370634899735764623425536000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (-229633858470492328725453991285482539598943058493702144000000000:ℤ)
    else
      (if j.val < 76 then
      (-918535433881969314901815965141930158395772233974808576000000000:ℤ)
    else
      (-218995913000576332784131995473368205641692217344000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (-875983652002305331136527981893472822566768869376000000000:ℤ)
    else
      (-3503934608009221324546111927573891290267075477504000000000:ℤ))
    else
      (if j.val < 80 then
      (-14015738432036885298184447710295565161068301910016000000000:ℤ)
    else
      (207890522824709424887242818623529845223518887488742372939923456000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (831562091298837699548971274494119380894075549954969491759693824000000000000:ℤ)
    else
      (if j.val < 83 then
      (3326248365195350798195885097976477523576302199819877967038775296000000000000:ℤ)
    else
      (13304993460781403192783540391905910094305208799279511868155101184000000000000:ℤ)))
    else
      (if j.val < 85 then
      (53219973843125612771134161567623640377220835197118047472620404736000000000000:ℤ)
    else
      (if j.val < 86 then
      (212879895372502451084536646270494561508883340788472189890481618944000000000000:ℤ)
    else
      (851519581490009804338146585081978246035533363153888759561926475776000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (3406078325960039217352586340327912984142133452615555038247705903104000000000000:ℤ)
    else
      (if j.val < 89 then
      (13624313303840156869410345361311651936568533810462220152990823612416000000000000:ℤ)
    else
      (54497253215360627477641381445246607746274135241848880611963294449664000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (217989012861442509910565525780986430985096540967395522447853177798656000000000000:ℤ)
    else
      (871956051445770039642262103123945723940386163869582089791412711194624000000000000:ℤ))
    else
      (if j.val < 93 then
      (831562091298837699548971274494119380894075549954969491759693824000000000000:ℤ)
    else
      (3326248365195350798195885097976477523576302199819877967038775296000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (13304993460781403192783540391905910094305208799279511868155101184000000000000:ℤ)
    else
      (if j.val < 96 then
      (-789393169729469646597136182779739150152340193740530903325303370803643705982976000000000000000:ℤ)
    else
      (-3157572678917878586388544731118956600609360774962123613301213483214574823931904000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (-12630290715671514345554178924475826402437443099848494453204853932858299295727616000000000000000:ℤ)
    else
      (-50521162862686057382216715697903305609749772399393977812819415731433197182910464000000000000000:ℤ))
    else
      (if j.val < 100 then
      (-202084651450744229528866862791613222438999089597575911251277662925732788731641856000000000000000:ℤ)
    else
      (-808338605802976918115467451166452889755996358390303645005110651702931154926567424000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (-3233354423211907672461869804665811559023985433561214580020442606811724619706269696000000000000000:ℤ)
    else
      (if j.val < 103 then
      (-12933417692847630689847479218663246236095941734244858320081770427246898478825078784000000000000000:ℤ)
    else
      (-51733670771390522759389916874652984944383766936979433280327081708987593915300315136000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (-206934683085562091037559667498611939777535067747917733121308326835950375661201260544000000000000000:ℤ)
    else
      (-827738732342248364150238669994447759110140270991670932485233307343801502644805042176000000000000000:ℤ))
    else
      (if j.val < 107 then
      (-3157572678917878586388544731118956600609360774962123613301213483214574823931904000000000000000:ℤ)
    else
      (-12630290715671514345554178924475826402437443099848494453204853932858299295727616000000000000000:ℤ))))))))
def rowRow13 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 19 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (1024:ℤ)
    else
      (if j.val < 22 then
      (4096:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (-7594316075630592000:ℤ)
    else
      (-30377264302522368000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-121509057210089472000:ℤ)
    else
      (if j.val < 42 then
      (-486036228840357888000:ℤ)
    else
      (-1944144915361431552000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-7776579661445726208000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (14418409164145308887532611567616000000:ℤ)
    else
      (57673636656581235550130446270464000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (230694546626324942200521785081856000000:ℤ)
    else
      (if j.val < 62 then
      (922778186505299768802087140327424000000:ℤ)
    else
      (3691112746021199075208348561309696000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (-27374489125072041598016499434171025705211527168000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (-109497956500288166392065997736684102820846108672000000000:ℤ)
    else
      (-437991826001152665568263990946736411283384434688000000000:ℤ))
    else
      (if j.val < 80 then
      (-1751967304004610662273055963786945645133537738752000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (51972630706177356221810704655882461305879721872185593234980864000000000000:ℤ)
    else
      (207890522824709424887242818623529845223518887488742372939923456000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (831562091298837699548971274494119380894075549954969491759693824000000000000:ℤ)
    else
      (if j.val < 96 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (-98674146216183705824642022847467393769042524217566362915662921350455463247872000000000000000:ℤ)
    else
      (-394696584864734823298568091389869575076170096870265451662651685401821852991488000000000000000:ℤ))))))))
def rowRow14 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (4:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 4 then
      (192:ℤ)
    else
      (if j.val < 5 then
      (1024:ℤ)
    else
      (5120:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (24576:ℤ)
    else
      (if j.val < 8 then
      (114688:ℤ)
    else
      (524288:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (2359296:ℤ)
    else
      (10485760:ℤ))
    else
      (if j.val < 12 then
      (46137344:ℤ)
    else
      (201326592:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (872415232:ℤ)
    else
      (if j.val < 15 then
      (3758096384:ℤ)
    else
      (16106127360:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (15188632151261184000:ℤ))
    else
      (if j.val < 26 then
      (121509057210089472000:ℤ)
    else
      (729054343260536832000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (3888289830722863104000:ℤ)
    else
      (if j.val < 29 then
      (19441449153614315520000:ℤ)
    else
      (93318955937348714496000:ℤ)))
    else
      (if j.val < 31 then
      (435488461040960667648000:ℤ)
    else
      (if j.val < 32 then
      (1990804393330105909248000:ℤ)
    else
      (8958619769985476591616000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (39816087866602118184960000:ℤ)
    else
      (if j.val < 35 then
      (175190786613049320013824000:ℤ)
    else
      (764468887038760669151232000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (3312698510501296232988672000:ℤ)
    else
      (14270085891390199157489664000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (57673636656581235550130446270464000000:ℤ)
    else
      (461389093252649884401043570163712000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (2768334559515899306406261420982272000000:ℤ)
    else
      (if j.val < 49 then
      (14764450984084796300833394245238784000000:ℤ)
    else
      (73822254920423981504166971226193920000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (354346823618035111220001461885730816000000:ℤ)
    else
      (1653618510217497185693340155466743808000000:ℤ))
    else
      (if j.val < 53 then
      (7559398903851415706026697853562257408000000:ℤ)
    else
      (34017295067331370677120140341030158336000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (151187978077028314120533957071245148160000000:ℤ)
    else
      (if j.val < 56 then
      (665227103538924582130349411113478651904000000:ℤ)
    else
      (2902809179078943631114251975767906844672000000:ℤ)))
    else
      (if j.val < 58 then
      (12578839776008755734828425228327596326912000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (218995913000576332784131995473368205641692217344000000000:ℤ))
    else
      (if j.val < 66 then
      (1751967304004610662273055963786945645133537738752000000000:ℤ)
    else
      (10511803824027663973638335782721673870801226432512000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (56062953728147541192737790841182260644273207640064000000000:ℤ)
    else
      (if j.val < 69 then
      (280314768640737705963688954205911303221366038200320000000000:ℤ)
    else
      (1345510889475540988625706980188374255462556983361536000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (6279050817552524613586632574212413192158599255687168000000000:ℤ)
    else
      (28704232308811541090681748910685317449867882311712768000000000:ℤ))
    else
      (if j.val < 73 then
      (129169045389651934908067870098083928524405470402707456000000000:ℤ)
    else
      (574084646176230821813634978213706348997357646234255360000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (2525972443175415615979993904140307935588373643430723584000000000:ℤ)
    else
      (if j.val < 76 then
      (11022425206583631778821791581703161900749266807697702912000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (831562091298837699548971274494119380894075549954969491759693824000000000000:ℤ)
    else
      (if j.val < 83 then
      (6652496730390701596391770195952955047152604399639755934077550592000000000000:ℤ)
    else
      (39914980382344209578350621175717730282915626397838535604465303552000000000000:ℤ)))
    else
      (if j.val < 85 then
      (212879895372502451084536646270494561508883340788472189890481618944000000000000:ℤ)
    else
      (if j.val < 86 then
      (1064399476862512255422683231352472807544416703942360949452408094720000000000000:ℤ)
    else
      (5109117488940058826028879510491869476213200178923332557371558854656000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (23842548281720274521468104382295390888994934168308885267733941321728000000000000:ℤ)
    else
      (if j.val < 89 then
      (108994506430721254955282762890493215492548270483697761223926588899328000000000000:ℤ)
    else
      (490475278938245647298772433007219469716467217176639925507669650046976000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (2179890128614425099105655257809864309850965409673955224478531777986560000000000000:ℤ)
    else
      (9591516565903470436064883134363402963344247802565402987705539823140864000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (0:ℤ)
    else
      (3157572678917878586388544731118956600609360774962123613301213483214574823931904000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (25260581431343028691108357848951652804874886199696988906409707865716598591455232000000000000000:ℤ)
    else
      (151563488588058172146650147093709916829249317198181933438458247194299591548731392000000000000000:ℤ))
    else
      (if j.val < 100 then
      (808338605802976918115467451166452889755996358390303645005110651702931154926567424000000000000000:ℤ)
    else
      (4041693029014884590577337255832264448779981791951518225025553258514655774632837120000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (19400126539271446034771218827994869354143912601367287480122655640870347718237618176000000000000000:ℤ)
    else
      (if j.val < 103 then
      (90533923849933414828932354530642723652671592139714008240572392990728289351775551488000000000000000:ℤ)
    else
      (413869366171124182075119334997223879555070135495835466242616653671900751322402521088000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (1862412147770058819338037007487507457997815609731259598091774941523553380950811344896000000000000000:ℤ)
    else
      (8277387323422483641502386699944477591101402709916709324852333073438015026448050421760000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow15 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (4:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 4 then
      (192:ℤ)
    else
      (if j.val < 5 then
      (1024:ℤ)
    else
      (5120:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (24576:ℤ)
    else
      (if j.val < 8 then
      (114688:ℤ)
    else
      (524288:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (2359296:ℤ)
    else
      (10485760:ℤ))
    else
      (if j.val < 12 then
      (46137344:ℤ)
    else
      (201326592:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (872415232:ℤ)
    else
      (if j.val < 15 then
      (3758096384:ℤ)
    else
      (16106127360:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 19 then
      (128:ℤ)
    else
      (768:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (4096:ℤ)
    else
      (if j.val < 22 then
      (20480:ℤ)
    else
      (98304:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (-7594316075630592000:ℤ))
    else
      (if j.val < 26 then
      (-60754528605044736000:ℤ)
    else
      (-364527171630268416000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-1944144915361431552000:ℤ)
    else
      (if j.val < 29 then
      (-9720724576807157760000:ℤ)
    else
      (-46659477968674357248000:ℤ)))
    else
      (if j.val < 31 then
      (-217744230520480333824000:ℤ)
    else
      (if j.val < 32 then
      (-995402196665052954624000:ℤ)
    else
      (-4479309884992738295808000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-19908043933301059092480000:ℤ)
    else
      (if j.val < 35 then
      (-87595393306524660006912000:ℤ)
    else
      (-382234443519380334575616000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-1656349255250648116494336000:ℤ)
    else
      (-7135042945695099578744832000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (-30377264302522368000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-243018114420178944000:ℤ)
    else
      (if j.val < 42 then
      (-1458108686521073664000:ℤ)
    else
      (-7776579661445726208000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-38882898307228631040000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (14418409164145308887532611567616000000:ℤ)
    else
      (115347273313162471100260892540928000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (692083639878974826601565355245568000000:ℤ)
    else
      (if j.val < 49 then
      (3691112746021199075208348561309696000000:ℤ)
    else
      (18455563730105995376041742806548480000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (88586705904508777805000365471432704000000:ℤ)
    else
      (413404627554374296423335038866685952000000:ℤ))
    else
      (if j.val < 53 then
      (1889849725962853926506674463390564352000000:ℤ)
    else
      (8504323766832842669280035085257539584000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (37796994519257078530133489267811287040000000:ℤ)
    else
      (if j.val < 56 then
      (166306775884731145532587352778369662976000000:ℤ)
    else
      (725702294769735907778562993941976711168000000:ℤ)))
    else
      (if j.val < 58 then
      (3144709944002188933707106307081899081728000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (57673636656581235550130446270464000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (461389093252649884401043570163712000000:ℤ)
    else
      (if j.val < 62 then
      (2768334559515899306406261420982272000000:ℤ)
    else
      (14764450984084796300833394245238784000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (-27374489125072041598016499434171025705211527168000000000:ℤ))
    else
      (if j.val < 66 then
      (-218995913000576332784131995473368205641692217344000000000:ℤ)
    else
      (-1313975478003457996704791972840209233850153304064000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (-7007869216018442649092223855147782580534150955008000000000:ℤ)
    else
      (if j.val < 69 then
      (-35039346080092213245461119275738912902670754775040000000000:ℤ)
    else
      (-168188861184442623578213372523546781932819622920192000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (-784881352194065576698329071776551649019824906960896000000000:ℤ)
    else
      (-3588029038601442636335218613835664681233485288964096000000000:ℤ))
    else
      (if j.val < 73 then
      (-16146130673706491863508483762260491065550683800338432000000000:ℤ)
    else
      (-71760580772028852726704372276713293624669705779281920000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (-315746555396926951997499238017538491948546705428840448000000000:ℤ)
    else
      (if j.val < 76 then
      (-1377803150822953972352723947712895237593658350962212864000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (-109497956500288166392065997736684102820846108672000000000:ℤ)
    else
      (-875983652002305331136527981893472822566768869376000000000:ℤ))
    else
      (if j.val < 80 then
      (-5255901912013831986819167891360836935400613216256000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (51972630706177356221810704655882461305879721872185593234980864000000000000:ℤ)
    else
      (if j.val < 83 then
      (415781045649418849774485637247059690447037774977484745879846912000000000000:ℤ)
    else
      (2494686273896513098646913823482358142682226649864908475279081472000000000000:ℤ)))
    else
      (if j.val < 85 then
      (13304993460781403192783540391905910094305208799279511868155101184000000000000:ℤ)
    else
      (if j.val < 86 then
      (66524967303907015963917701959529550471526043996397559340775505920000000000000:ℤ)
    else
      (319319843058753676626804969405741842263325011182708284835722428416000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (1490159267607517157591756523893461930562183385519305329233371332608000000000000:ℤ)
    else
      (if j.val < 89 then
      (6812156651920078434705172680655825968284266905231110076495411806208000000000000:ℤ)
    else
      (30654704933640352956173277062951216857279201073539995344229353127936000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (136243133038401568694103453613116519365685338104622201529908236124160000000000000:ℤ)
    else
      (599469785368966902254055195897712685209015487660337686731596238946304000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (207890522824709424887242818623529845223518887488742372939923456000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (1663124182597675399097942548988238761788151099909938983519387648000000000000:ℤ)
    else
      (if j.val < 96 then
      (0:ℤ)
    else
      (-98674146216183705824642022847467393769042524217566362915662921350455463247872000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (-789393169729469646597136182779739150152340193740530903325303370803643705982976000000000000000:ℤ)
    else
      (-4736359018376817879582817096678434900914041162443185419951820224821862235897856000000000000000:ℤ))
    else
      (if j.val < 100 then
      (-25260581431343028691108357848951652804874886199696988906409707865716598591455232000000000000000:ℤ)
    else
      (-126302907156715143455541789244758264024374430998484944532048539328582992957276160000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (-606253954352232688586600588374839667316997268792727733753832988777198366194925568000000000000000:ℤ)
    else
      (if j.val < 103 then
      (-2829185120310419213404136079082585114145987254366062757517887280960259042242985984000000000000000:ℤ)
    else
      (-12933417692847630689847479218663246236095941734244858320081770427246898478825078784000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (-58200379617814338104313656483984608062431737804101862440367966922611043154712854528000000000000000:ℤ)
    else
      (-258668353856952613796949584373264924721918834684897166401635408544937969576501575680000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (-394696584864734823298568091389869575076170096870265451662651685401821852991488000000000000000:ℤ))))))))
def rowRow16 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (if j.val < 15 then
      (72057594037927936:ℤ)
    else
      (1152921504606846976:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-5062877383753728000:ℤ)
    else
      (-81006038140059648000:ℤ))
    else
      (if j.val < 26 then
      (-1296096610240954368000:ℤ)
    else
      (-20737545763855269888000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-331800732221684318208000:ℤ)
    else
      (if j.val < 29 then
      (-5308811715546949091328000:ℤ)
    else
      (-84940987448751185461248000:ℤ)))
    else
      (if j.val < 31 then
      (-1359055799180018967379968000:ℤ)
    else
      (if j.val < 32 then
      (-21744892786880303478079488000:ℤ)
    else
      (-347918284590084855649271808000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-5566692553441357690388348928000:ℤ)
    else
      (if j.val < 35 then
      (-89067080855061723046213582848000:ℤ)
    else
      (-1425073293680987568739417325568000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-22801172698895801099830677209088000:ℤ)
    else
      (-364818763182332817597290835345408000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (25632727402924993577835753897984000000:ℤ))
    else
      (if j.val < 46 then
      (410123638446799897245372062367744000000:ℤ)
    else
      (6561978215148798355925952997883904000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (104991651442380773694815247966142464000000:ℤ)
    else
      (if j.val < 49 then
      (1679866423078092379117043967458279424000000:ℤ)
    else
      (26877862769249478065872703479332470784000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (430045804307991649053963255669319532544000000:ℤ)
    else
      (6880732868927866384863412090709112520704000000:ℤ))
    else
      (if j.val < 53 then
      (110091725902845862157814593451345800331264000000:ℤ)
    else
      (1761467614445533794525033495221532805300224000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (28183481831128540712400535923544524884803584000000:ℤ)
    else
      (if j.val < 56 then
      (450935709298056651398408574776712398156857344000000:ℤ)
    else
      (7214971348768906422374537196427398370509717504000000:ℤ)))
    else
      (if j.val < 58 then
      (115439541580302502757992595142838373928155480064000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-129775355852193382390596738058292270009891684352000000000:ℤ)
    else
      (-2076405693635094118249547808932676320158266949632000000000:ℤ))
    else
      (if j.val < 66 then
      (-33222491098161505891992764942922821122532271194112000000000:ℤ)
    else
      (-531559857570584094271884239086765137960516339105792000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (-8504957721129345508350147825388242207368261425692672000000000:ℤ)
    else
      (if j.val < 69 then
      (-136079323538069528133602365206211875317892182811082752000000000:ℤ)
    else
      (-2177269176609112450137637843299390005086274924977324032000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (-34836306825745799202202205492790240081380398799637184512000000000:ℤ)
    else
      (-557380909211932787235235287884643841302086380794194952192000000000:ℤ))
    else
      (if j.val < 73 then
      (-8918094547390924595763764606154301460833382092707119235072000000000:ℤ)
    else
      (-142689512758254793532220233698468823373334113483313907761152000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (-2283032204132076696515523739175501173973345815733022524178432000000000:ℤ)
    else
      (if j.val < 76 then
      (-36528515266113227144248379826808018783573533051728360386854912000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (657036714112661886063384710711402967620010311075531450279264256000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (10512587425802590177014155371382447481920164977208503204468228096000000000000:ℤ)
    else
      (if j.val < 83 then
      (168201398812841442832226485942119159710722639635336051271491649536000000000000:ℤ)
    else
      (2691222381005463085315623775073906555371562234165376820343866392576000000000000:ℤ)))
    else
      (if j.val < 85 then
      (43059558096087409365049980401182504885944995746646029125501862281216000000000000:ℤ)
    else
      (if j.val < 86 then
      (688952929537398549840799686418920078175119931946336466008029796499456000000000000:ℤ)
    else
      (11023246872598376797452794982702721250801918911141383456128476743991296000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (176371949961574028759244719723243540012830702578262135298055627903860736000000000000:ℤ)
    else
      (if j.val < 89 then
      (2821951199385184460147915515571896640205291241252194164768890046461771776000000000000:ℤ)
    else
      (45151219190162951362366648249150346243284659860035106636302240743388348416000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (722419507042607221797866371986405539892554557760561706180835851894213574656000000000000:ℤ)
    else
      (11558712112681715548765861951782488638280872924168987298893373630307417194496000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (-3326496320176859745331141774347542756197515878149397716070414204538811337146368000000000000000:ℤ)
    else
      (-53223941122829755925298268389560684099160254050390363457126627272620981394341888000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (-851583057965276094804772294232970945586564064806245815314026036361935702309470208000000000000000:ℤ)
    else
      (-13625328927444417516876356707727535129385025036899933045024416581790971236951523328000000000000000:ℤ))
    else
      (if j.val < 100 then
      (-218005262839110680270021707323640562070160400590398928720390665308655539791224373248000000000000000:ℤ)
    else
      (-3488084205425770884320347317178248993122566409446382859526250644938488636659589971968000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (-55809347286812334149125557074851983889961062551142125752420010319015818186553439551488000000000000000:ℤ)
    else
      (if j.val < 103 then
      (-892949556588997346386008913197631742239377000818274012038720165104253090984855032823808000000000000000:ℤ)
    else
      (-14287192905423957542176142611162107875830032013092384192619522641668049455757680525180928000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (-228595086486783320674818281778593726013280512209478147081912362266688791292122888402894848000000000000000:ℤ)
    else
      (-3657521383788533130797092508457499616212488195351650353310597796267020660673966214446317568000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow17 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 26 then
      (256:ℤ)
    else
      (4096:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (65536:ℤ)
    else
      (if j.val < 29 then
      (1048576:ℤ)
    else
      (16777216:ℤ)))
    else
      (if j.val < 31 then
      (268435456:ℤ)
    else
      (if j.val < 32 then
      (4294967296:ℤ)
    else
      (68719476736:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (1099511627776:ℤ)
    else
      (if j.val < 35 then
      (17592186044416:ℤ)
    else
      (281474976710656:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (4503599627370496:ℤ)
    else
      (72057594037927936:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (-10125754767507456000:ℤ))
    else
      (if j.val < 46 then
      (-162012076280119296000:ℤ)
    else
      (-2592193220481908736000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-41475091527710539776000:ℤ)
    else
      (if j.val < 49 then
      (-663601464443368636416000:ℤ)
    else
      (-10617623431093898182656000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-169881974897502370922496000:ℤ)
    else
      (-2718111598360037934759936000:ℤ))
    else
      (if j.val < 53 then
      (-43489785573760606956158976000:ℤ)
    else
      (-695836569180169711298543616000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (-11133385106882715380776697856000:ℤ)
    else
      (if j.val < 56 then
      (-178134161710123446092427165696000:ℤ)
    else
      (-2850146587361975137478834651136000:ℤ)))
    else
      (if j.val < 58 then
      (-45602345397791602199661354418176000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (76898182208774980733507261693952000000:ℤ)
    else
      (1230370915340399691736116187103232000000:ℤ))
    else
      (if j.val < 66 then
      (19685934645446395067777858993651712000000:ℤ)
    else
      (314974954327142321084445743898427392000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (5039599269234277137351131902374838272000000:ℤ)
    else
      (if j.val < 69 then
      (80633588307748434197618110437997412352000000:ℤ)
    else
      (1290137412923974947161889767007958597632000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (20642198606783599154590236272127337562112000000:ℤ)
    else
      (330275177708537586473443780354037400993792000000:ℤ))
    else
      (if j.val < 73 then
      (5284402843336601383575100485664598415900672000000:ℤ)
    else
      (84550445493385622137201607770633574654410752000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (1352807127894169954195225724330137194470572032000000:ℤ)
    else
      (if j.val < 76 then
      (21644914046306719267123611589282195111529152512000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (-519101423408773529562386952233169080039566737408000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (-8305622774540376472998191235730705280633067798528000000000:ℤ)
    else
      (if j.val < 83 then
      (-132889964392646023567971059771691284490129084776448000000000:ℤ)
    else
      (-2126239430282336377087536956347060551842065356423168000000000:ℤ)))
    else
      (if j.val < 85 then
      (-34019830884517382033400591301552968829473045702770688000000000:ℤ)
    else
      (if j.val < 86 then
      (-544317294152278112534409460824847501271568731244331008000000000:ℤ)
    else
      (-8709076706436449800550551373197560020345099699909296128000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (-139345227302983196808808821971160960325521595198548738048000000000:ℤ)
    else
      (if j.val < 89 then
      (-2229523636847731148940941151538575365208345523176779808768000000000:ℤ)
    else
      (-35672378189563698383055058424617205843333528370828476940288000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (-570758051033019174128880934793875293493336453933255631044608000000000:ℤ)
    else
      (-9132128816528306786062094956702004695893383262932090096713728000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (3285183570563309430316923553557014838100051555377657251396321280000000000000:ℤ)
    else
      (52562937129012950885070776856912237409600824886042516022341140480000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (841006994064207214161132429710595798553613198176680256357458247680000000000000:ℤ)
    else
      (13456111905027315426578118875369532776857811170826884101719331962880000000000000:ℤ))
    else
      (if j.val < 100 then
      (215297790480437046825249902005912524429724978733230145627509311406080000000000000:ℤ)
    else
      (3444764647686992749203998432094600390875599659731682330040148982497280000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (55116234362991883987263974913513606254009594555706917280642383719956480000000000000:ℤ)
    else
      (if j.val < 103 then
      (881859749807870143796223598616217700064153512891310676490278139519303680000000000000:ℤ)
    else
      (14109755996925922300739577577859483201026456206260970823844450232308858880000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (225756095950814756811833241245751731216423299300175533181511203716941742080000000000000:ℤ)
    else
      (3612097535213036108989331859932027699462772788802808530904179259471067873280000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow18 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (if j.val < 15 then
      (72057594037927936:ℤ)
    else
      (1152921504606846976:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-10125754767507456000:ℤ)
    else
      (-162012076280119296000:ℤ))
    else
      (if j.val < 26 then
      (-2592193220481908736000:ℤ)
    else
      (-41475091527710539776000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-663601464443368636416000:ℤ)
    else
      (if j.val < 29 then
      (-10617623431093898182656000:ℤ)
    else
      (-169881974897502370922496000:ℤ)))
    else
      (if j.val < 31 then
      (-2718111598360037934759936000:ℤ)
    else
      (if j.val < 32 then
      (-43489785573760606956158976000:ℤ)
    else
      (-695836569180169711298543616000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-11133385106882715380776697856000:ℤ)
    else
      (if j.val < 35 then
      (-178134161710123446092427165696000:ℤ)
    else
      (-2850146587361975137478834651136000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-45602345397791602199661354418176000:ℤ)
    else
      (-729637526364665635194581670690816000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (102530909611699974311343015591936000000:ℤ))
    else
      (if j.val < 46 then
      (1640494553787199588981488249470976000000:ℤ)
    else
      (26247912860595193423703811991535616000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (419966605769523094779260991864569856000000:ℤ)
    else
      (if j.val < 49 then
      (6719465692312369516468175869833117696000000:ℤ)
    else
      (107511451076997912263490813917329883136000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (1720183217231966596215853022677278130176000000:ℤ)
    else
      (27522931475711465539453648362836450082816000000:ℤ))
    else
      (if j.val < 53 then
      (440366903611383448631258373805383201325056000000:ℤ)
    else
      (7045870457782135178100133980886131221200896000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (112733927324514162849602143694178099539214336000000:ℤ)
    else
      (if j.val < 56 then
      (1803742837192226605593634299106849592627429376000000:ℤ)
    else
      (28859885395075625689498148785709593482038870016000000:ℤ)))
    else
      (if j.val < 58 then
      (461758166321210011031970380571353495712621920256000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-1038202846817547059124773904466338160079133474816000000000:ℤ)
    else
      (-16611245549080752945996382471461410561266135597056000000000:ℤ))
    else
      (if j.val < 66 then
      (-265779928785292047135942119543382568980258169552896000000000:ℤ)
    else
      (-4252478860564672754175073912694121103684130712846336000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (-68039661769034764066801182603105937658946091405541376000000000:ℤ)
    else
      (if j.val < 69 then
      (-1088634588304556225068818921649695002543137462488662016000000000:ℤ)
    else
      (-17418153412872899601101102746395120040690199399818592256000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (-278690454605966393617617643942321920651043190397097476096000000000:ℤ)
    else
      (-4459047273695462297881882303077150730416691046353559617536000000000:ℤ))
    else
      (if j.val < 73 then
      (-71344756379127396766110116849234411686667056741656953880576000000000:ℤ)
    else
      (-1141516102066038348257761869587750586986672907866511262089216000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (-18264257633056613572124189913404009391786766525864180193427456000000000:ℤ)
    else
      (if j.val < 76 then
      (-292228122128905817153987038614464150268588264413826883094839296000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (10512587425802590177014155371382447481920164977208503204468228096000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (168201398812841442832226485942119159710722639635336051271491649536000000000000:ℤ)
    else
      (if j.val < 83 then
      (2691222381005463085315623775073906555371562234165376820343866392576000000000000:ℤ)
    else
      (43059558096087409365049980401182504885944995746646029125501862281216000000000000:ℤ)))
    else
      (if j.val < 85 then
      (688952929537398549840799686418920078175119931946336466008029796499456000000000000:ℤ)
    else
      (if j.val < 86 then
      (11023246872598376797452794982702721250801918911141383456128476743991296000000000000:ℤ)
    else
      (176371949961574028759244719723243540012830702578262135298055627903860736000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (2821951199385184460147915515571896640205291241252194164768890046461771776000000000000:ℤ)
    else
      (if j.val < 89 then
      (45151219190162951362366648249150346243284659860035106636302240743388348416000000000000:ℤ)
    else
      (722419507042607221797866371986405539892554557760561706180835851894213574656000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (11558712112681715548765861951782488638280872924168987298893373630307417194496000000000000:ℤ)
    else
      (184939393802907448780253791228519818212493966786703796782293978084918675111936000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (-106447882245659511850596536779121368198320508100780726914253254545241962788683776000000000000000:ℤ)
    else
      (-1703166115930552189609544588465941891173128129612491630628052072723871404618940416000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (-27250657854888835033752713415455070258770050073799866090048833163581942473903046656000000000000000:ℤ)
    else
      (-436010525678221360540043414647281124140320801180797857440781330617311079582448746496000000000000000:ℤ))
    else
      (if j.val < 100 then
      (-6976168410851541768640694634356497986245132818892765719052501289876977273319179943936000000000000000:ℤ)
    else
      (-111618694573624668298251114149703967779922125102284251504840020638031636373106879102976000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (-1785899113177994692772017826395263484478754001636548024077440330208506181969710065647616000000000000000:ℤ)
    else
      (if j.val < 103 then
      (-28574385810847915084352285222324215751660064026184768385239045283336098911515361050361856000000000000000:ℤ)
    else
      (-457190172973566641349636563557187452026561024418956294163824724533377582584245776805789696000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (-7315042767577066261594185016914999232424976390703300706621195592534041321347932428892635136000000000000000:ℤ)
    else
      (-117040684281233060185506960270639987718799622251252811305939129480544661141566918862282162176000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow19 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (if j.val < 15 then
      (72057594037927936:ℤ)
    else
      (1152921504606846976:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 19 then
      (1024:ℤ)
    else
      (16384:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (262144:ℤ)
    else
      (if j.val < 22 then
      (4194304:ℤ)
    else
      (67108864:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (2531438691876864000:ℤ)
    else
      (40503019070029824000:ℤ))
    else
      (if j.val < 26 then
      (648048305120477184000:ℤ)
    else
      (10368772881927634944000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (165900366110842159104000:ℤ)
    else
      (if j.val < 29 then
      (2654405857773474545664000:ℤ)
    else
      (42470493724375592730624000:ℤ)))
    else
      (if j.val < 31 then
      (679527899590009483689984000:ℤ)
    else
      (if j.val < 32 then
      (10872446393440151739039744000:ℤ)
    else
      (173959142295042427824635904000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (2783346276720678845194174464000:ℤ)
    else
      (if j.val < 35 then
      (44533540427530861523106791424000:ℤ)
    else
      (712536646840493784369708662784000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (11400586349447900549915338604544000:ℤ)
    else
      (182409381591166408798645417672704000:ℤ))
    else
      (if j.val < 39 then
      (10125754767507456000:ℤ)
    else
      (162012076280119296000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (2592193220481908736000:ℤ)
    else
      (if j.val < 42 then
      (41475091527710539776000:ℤ)
    else
      (663601464443368636416000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (10617623431093898182656000:ℤ)
    else
      (6408181850731248394458938474496000000:ℤ))
    else
      (if j.val < 46 then
      (102530909611699974311343015591936000000:ℤ)
    else
      (1640494553787199588981488249470976000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (26247912860595193423703811991535616000000:ℤ)
    else
      (if j.val < 49 then
      (419966605769523094779260991864569856000000:ℤ)
    else
      (6719465692312369516468175869833117696000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (107511451076997912263490813917329883136000000:ℤ)
    else
      (1720183217231966596215853022677278130176000000:ℤ))
    else
      (if j.val < 53 then
      (27522931475711465539453648362836450082816000000:ℤ)
    else
      (440366903611383448631258373805383201325056000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (7045870457782135178100133980886131221200896000000:ℤ)
    else
      (if j.val < 56 then
      (112733927324514162849602143694178099539214336000000:ℤ)
    else
      (1803742837192226605593634299106849592627429376000000:ℤ)))
    else
      (if j.val < 58 then
      (28859885395075625689498148785709593482038870016000000:ℤ)
    else
      (if j.val < 59 then
      (25632727402924993577835753897984000000:ℤ)
    else
      (410123638446799897245372062367744000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (6561978215148798355925952997883904000000:ℤ)
    else
      (if j.val < 62 then
      (104991651442380773694815247966142464000000:ℤ)
    else
      (1679866423078092379117043967458279424000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (16221919481524172798824592257286533751236460544000000000:ℤ)
    else
      (259550711704386764781193476116584540019783368704000000000:ℤ))
    else
      (if j.val < 66 then
      (4152811387270188236499095617865352640316533899264000000000:ℤ)
    else
      (66444982196323011783985529885845642245064542388224000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (1063119715141168188543768478173530275921032678211584000000000:ℤ)
    else
      (if j.val < 69 then
      (17009915442258691016700295650776484414736522851385344000000000:ℤ)
    else
      (272158647076139056267204730412423750635784365622165504000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (4354538353218224900275275686598780010172549849954648064000000000:ℤ)
    else
      (69672613651491598404404410985580480162760797599274369024000000000:ℤ))
    else
      (if j.val < 73 then
      (1114761818423865574470470575769287682604172761588389904384000000000:ℤ)
    else
      (17836189094781849191527529212308602921666764185414238470144000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (285379025516509587064440467396937646746668226966627815522304000000000:ℤ)
    else
      (if j.val < 76 then
      (4566064408264153393031047478351002347946691631466045048356864000000000:ℤ)
    else
      (64887677926096691195298369029146135004945842176000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (1038202846817547059124773904466338160079133474816000000000:ℤ)
    else
      (16611245549080752945996382471461410561266135597056000000000:ℤ))
    else
      (if j.val < 80 then
      (265779928785292047135942119543382568980258169552896000000000:ℤ)
    else
      (41064794632041367878961544419462685476250644442220715642454016000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (657036714112661886063384710711402967620010311075531450279264256000000000000:ℤ)
    else
      (if j.val < 83 then
      (10512587425802590177014155371382447481920164977208503204468228096000000000000:ℤ)
    else
      (168201398812841442832226485942119159710722639635336051271491649536000000000000:ℤ)))
    else
      (if j.val < 85 then
      (2691222381005463085315623775073906555371562234165376820343866392576000000000000:ℤ)
    else
      (if j.val < 86 then
      (43059558096087409365049980401182504885944995746646029125501862281216000000000000:ℤ)
    else
      (688952929537398549840799686418920078175119931946336466008029796499456000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (11023246872598376797452794982702721250801918911141383456128476743991296000000000000:ℤ)
    else
      (if j.val < 89 then
      (176371949961574028759244719723243540012830702578262135298055627903860736000000000000:ℤ)
    else
      (2821951199385184460147915515571896640205291241252194164768890046461771776000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (45151219190162951362366648249150346243284659860035106636302240743388348416000000000000:ℤ)
    else
      (722419507042607221797866371986405539892554557760561706180835851894213574656000000000000:ℤ))
    else
      (if j.val < 93 then
      (164259178528165471515846177677850741905002577768882862569816064000000000000:ℤ)
    else
      (2628146856450647544253538842845611870480041244302125801117057024000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (42050349703210360708056621485529789927680659908834012817872912384000000000000:ℤ)
    else
      (if j.val < 96 then
      (103953010005526867041598180448360711131172371192168678627200443891837854285824000000000000000:ℤ)
    else
      (1663248160088429872665570887173771378098757939074698858035207102269405668573184000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (26611970561414877962649134194780342049580127025195181728563313636310490697170944000000000000000:ℤ)
    else
      (425791528982638047402386147116485472793282032403122907657013018180967851154735104000000000000000:ℤ))
    else
      (if j.val < 100 then
      (6812664463722208758438178353863767564692512518449966522512208290895485618475761664000000000000000:ℤ)
    else
      (109002631419555340135010853661820281035080200295199464360195332654327769895612186624000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (1744042102712885442160173658589124496561283204723191429763125322469244318329794985984000000000000000:ℤ)
    else
      (if j.val < 103 then
      (27904673643406167074562778537425991944980531275571062876210005159507909093276719775744000000000000000:ℤ)
    else
      (446474778294498673193004456598815871119688500409137006019360082552126545492427516411904000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (7143596452711978771088071305581053937915016006546192096309761320834024727878840262590464000000000000000:ℤ)
    else
      (114297543243391660337409140889296863006640256104739073540956181133344395646061444201447424000000000000000:ℤ))
    else
      (if j.val < 107 then
      (415812040022107468166392721793442844524689484768674714508801775567351417143296000000000000000:ℤ)
    else
      (6652992640353719490662283548695085512395031756298795432140828409077622674292736000000000000000:ℤ))))))))
def rowRow20 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 26 then
      (256:ℤ)
    else
      (4096:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (65536:ℤ)
    else
      (if j.val < 29 then
      (1048576:ℤ)
    else
      (16777216:ℤ)))
    else
      (if j.val < 31 then
      (268435456:ℤ)
    else
      (if j.val < 32 then
      (4294967296:ℤ)
    else
      (68719476736:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (1099511627776:ℤ)
    else
      (if j.val < 35 then
      (17592186044416:ℤ)
    else
      (281474976710656:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (4503599627370496:ℤ)
    else
      (72057594037927936:ℤ))
    else
      (if j.val < 39 then
      (4:ℤ)
    else
      (64:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (1024:ℤ)
    else
      (if j.val < 42 then
      (16384:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4194304:ℤ)
    else
      (5062877383753728000:ℤ))
    else
      (if j.val < 46 then
      (81006038140059648000:ℤ)
    else
      (1296096610240954368000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (20737545763855269888000:ℤ)
    else
      (if j.val < 49 then
      (331800732221684318208000:ℤ)
    else
      (5308811715546949091328000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (84940987448751185461248000:ℤ)
    else
      (1359055799180018967379968000:ℤ))
    else
      (if j.val < 53 then
      (21744892786880303478079488000:ℤ)
    else
      (347918284590084855649271808000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (5566692553441357690388348928000:ℤ)
    else
      (if j.val < 56 then
      (89067080855061723046213582848000:ℤ)
    else
      (1425073293680987568739417325568000:ℤ)))
    else
      (if j.val < 58 then
      (22801172698895801099830677209088000:ℤ)
    else
      (if j.val < 59 then
      (20251509535014912000:ℤ)
    else
      (324024152560238592000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (5184386440963817472000:ℤ)
    else
      (if j.val < 62 then
      (82950183055421079552000:ℤ)
    else
      (1327202928886737272832000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (19224545552193745183376815423488000000:ℤ)
    else
      (307592728835099922934029046775808000000:ℤ))
    else
      (if j.val < 66 then
      (4921483661361598766944464748412928000000:ℤ)
    else
      (78743738581785580271111435974606848000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (1259899817308569284337782975593709568000000:ℤ)
    else
      (if j.val < 69 then
      (20158397076937108549404527609499353088000000:ℤ)
    else
      (322534353230993736790472441751989649408000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (5160549651695899788647559068031834390528000000:ℤ)
    else
      (82568794427134396618360945088509350248448000000:ℤ))
    else
      (if j.val < 73 then
      (1321100710834150345893775121416149603975168000000:ℤ)
    else
      (21137611373346405534300401942658393663602688000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (338201781973542488548806431082534298617643008000000:ℤ)
    else
      (if j.val < 76 then
      (5411228511576679816780902897320548777882288128000000:ℤ)
    else
      (76898182208774980733507261693952000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (1230370915340399691736116187103232000000:ℤ)
    else
      (19685934645446395067777858993651712000000:ℤ))
    else
      (if j.val < 80 then
      (314974954327142321084445743898427392000000:ℤ)
    else
      (64887677926096691195298369029146135004945842176000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (1038202846817547059124773904466338160079133474816000000000:ℤ)
    else
      (if j.val < 83 then
      (16611245549080752945996382471461410561266135597056000000000:ℤ)
    else
      (265779928785292047135942119543382568980258169552896000000000:ℤ)))
    else
      (if j.val < 85 then
      (4252478860564672754175073912694121103684130712846336000000000:ℤ)
    else
      (if j.val < 86 then
      (68039661769034764066801182603105937658946091405541376000000000:ℤ)
    else
      (1088634588304556225068818921649695002543137462488662016000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (17418153412872899601101102746395120040690199399818592256000000000:ℤ)
    else
      (if j.val < 89 then
      (278690454605966393617617643942321920651043190397097476096000000000:ℤ)
    else
      (4459047273695462297881882303077150730416691046353559617536000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (71344756379127396766110116849234411686667056741656953880576000000000:ℤ)
    else
      (1141516102066038348257761869587750586986672907866511262089216000000000:ℤ))
    else
      (if j.val < 93 then
      (259550711704386764781193476116584540019783368704000000000:ℤ)
    else
      (4152811387270188236499095617865352640316533899264000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (66444982196323011783985529885845642245064542388224000000000:ℤ)
    else
      (if j.val < 96 then
      (205323973160206839394807722097313427381253222211103578212270080000000000000:ℤ)
    else
      (3285183570563309430316923553557014838100051555377657251396321280000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (52562937129012950885070776856912237409600824886042516022341140480000000000000:ℤ)
    else
      (841006994064207214161132429710595798553613198176680256357458247680000000000000:ℤ))
    else
      (if j.val < 100 then
      (13456111905027315426578118875369532776857811170826884101719331962880000000000000:ℤ)
    else
      (215297790480437046825249902005912524429724978733230145627509311406080000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (3444764647686992749203998432094600390875599659731682330040148982497280000000000000:ℤ)
    else
      (if j.val < 103 then
      (55116234362991883987263974913513606254009594555706917280642383719956480000000000000:ℤ)
    else
      (881859749807870143796223598616217700064153512891310676490278139519303680000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (14109755996925922300739577577859483201026456206260970823844450232308858880000000000000:ℤ)
    else
      (225756095950814756811833241245751731216423299300175533181511203716941742080000000000000:ℤ))
    else
      (if j.val < 107 then
      (821295892640827357579230888389253709525012888844414312849080320000000000000:ℤ)
    else
      (13140734282253237721267694214228059352400206221510629005585285120000000000000:ℤ))))))))
def rowRow21 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (if j.val < 15 then
      (72057594037927936:ℤ)
    else
      (1152921504606846976:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 19 then
      (1024:ℤ)
    else
      (16384:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (262144:ℤ)
    else
      (if j.val < 22 then
      (4194304:ℤ)
    else
      (67108864:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (5062877383753728000:ℤ)
    else
      (81006038140059648000:ℤ))
    else
      (if j.val < 26 then
      (1296096610240954368000:ℤ)
    else
      (20737545763855269888000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (331800732221684318208000:ℤ)
    else
      (if j.val < 29 then
      (5308811715546949091328000:ℤ)
    else
      (84940987448751185461248000:ℤ)))
    else
      (if j.val < 31 then
      (1359055799180018967379968000:ℤ)
    else
      (if j.val < 32 then
      (21744892786880303478079488000:ℤ)
    else
      (347918284590084855649271808000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (5566692553441357690388348928000:ℤ)
    else
      (if j.val < 35 then
      (89067080855061723046213582848000:ℤ)
    else
      (1425073293680987568739417325568000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (22801172698895801099830677209088000:ℤ)
    else
      (364818763182332817597290835345408000:ℤ))
    else
      (if j.val < 39 then
      (20251509535014912000:ℤ)
    else
      (324024152560238592000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (5184386440963817472000:ℤ)
    else
      (if j.val < 42 then
      (82950183055421079552000:ℤ)
    else
      (1327202928886737272832000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (21235246862187796365312000:ℤ)
    else
      (25632727402924993577835753897984000000:ℤ))
    else
      (if j.val < 46 then
      (410123638446799897245372062367744000000:ℤ)
    else
      (6561978215148798355925952997883904000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (104991651442380773694815247966142464000000:ℤ)
    else
      (if j.val < 49 then
      (1679866423078092379117043967458279424000000:ℤ)
    else
      (26877862769249478065872703479332470784000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (430045804307991649053963255669319532544000000:ℤ)
    else
      (6880732868927866384863412090709112520704000000:ℤ))
    else
      (if j.val < 53 then
      (110091725902845862157814593451345800331264000000:ℤ)
    else
      (1761467614445533794525033495221532805300224000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (28183481831128540712400535923544524884803584000000:ℤ)
    else
      (if j.val < 56 then
      (450935709298056651398408574776712398156857344000000:ℤ)
    else
      (7214971348768906422374537196427398370509717504000000:ℤ)))
    else
      (if j.val < 58 then
      (115439541580302502757992595142838373928155480064000000:ℤ)
    else
      (if j.val < 59 then
      (102530909611699974311343015591936000000:ℤ)
    else
      (1640494553787199588981488249470976000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (26247912860595193423703811991535616000000:ℤ)
    else
      (if j.val < 62 then
      (419966605769523094779260991864569856000000:ℤ)
    else
      (6719465692312369516468175869833117696000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (129775355852193382390596738058292270009891684352000000000:ℤ)
    else
      (2076405693635094118249547808932676320158266949632000000000:ℤ))
    else
      (if j.val < 66 then
      (33222491098161505891992764942922821122532271194112000000000:ℤ)
    else
      (531559857570584094271884239086765137960516339105792000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (8504957721129345508350147825388242207368261425692672000000000:ℤ)
    else
      (if j.val < 69 then
      (136079323538069528133602365206211875317892182811082752000000000:ℤ)
    else
      (2177269176609112450137637843299390005086274924977324032000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (34836306825745799202202205492790240081380398799637184512000000000:ℤ)
    else
      (557380909211932787235235287884643841302086380794194952192000000000:ℤ))
    else
      (if j.val < 73 then
      (8918094547390924595763764606154301460833382092707119235072000000000:ℤ)
    else
      (142689512758254793532220233698468823373334113483313907761152000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (2283032204132076696515523739175501173973345815733022524178432000000000:ℤ)
    else
      (if j.val < 76 then
      (36528515266113227144248379826808018783573533051728360386854912000000000:ℤ)
    else
      (519101423408773529562386952233169080039566737408000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (8305622774540376472998191235730705280633067798528000000000:ℤ)
    else
      (132889964392646023567971059771691284490129084776448000000000:ℤ))
    else
      (if j.val < 80 then
      (2126239430282336377087536956347060551842065356423168000000000:ℤ)
    else
      (657036714112661886063384710711402967620010311075531450279264256000000000000:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (10512587425802590177014155371382447481920164977208503204468228096000000000000:ℤ)
    else
      (if j.val < 83 then
      (168201398812841442832226485942119159710722639635336051271491649536000000000000:ℤ)
    else
      (2691222381005463085315623775073906555371562234165376820343866392576000000000000:ℤ)))
    else
      (if j.val < 85 then
      (43059558096087409365049980401182504885944995746646029125501862281216000000000000:ℤ)
    else
      (if j.val < 86 then
      (688952929537398549840799686418920078175119931946336466008029796499456000000000000:ℤ)
    else
      (11023246872598376797452794982702721250801918911141383456128476743991296000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (176371949961574028759244719723243540012830702578262135298055627903860736000000000000:ℤ)
    else
      (if j.val < 89 then
      (2821951199385184460147915515571896640205291241252194164768890046461771776000000000000:ℤ)
    else
      (45151219190162951362366648249150346243284659860035106636302240743388348416000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (722419507042607221797866371986405539892554557760561706180835851894213574656000000000000:ℤ)
    else
      (11558712112681715548765861951782488638280872924168987298893373630307417194496000000000000:ℤ))
    else
      (if j.val < 93 then
      (2628146856450647544253538842845611870480041244302125801117057024000000000000:ℤ)
    else
      (42050349703210360708056621485529789927680659908834012817872912384000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (672805595251365771328905943768476638842890558541344205085966598144000000000000:ℤ)
    else
      (if j.val < 96 then
      (3326496320176859745331141774347542756197515878149397716070414204538811337146368000000000000000:ℤ)
    else
      (53223941122829755925298268389560684099160254050390363457126627272620981394341888000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (851583057965276094804772294232970945586564064806245815314026036361935702309470208000000000000000:ℤ)
    else
      (13625328927444417516876356707727535129385025036899933045024416581790971236951523328000000000000000:ℤ))
    else
      (if j.val < 100 then
      (218005262839110680270021707323640562070160400590398928720390665308655539791224373248000000000000000:ℤ)
    else
      (3488084205425770884320347317178248993122566409446382859526250644938488636659589971968000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (55809347286812334149125557074851983889961062551142125752420010319015818186553439551488000000000000000:ℤ)
    else
      (if j.val < 103 then
      (892949556588997346386008913197631742239377000818274012038720165104253090984855032823808000000000000000:ℤ)
    else
      (14287192905423957542176142611162107875830032013092384192619522641668049455757680525180928000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (228595086486783320674818281778593726013280512209478147081912362266688791292122888402894848000000000000000:ℤ)
    else
      (3657521383788533130797092508457499616212488195351650353310597796267020660673966214446317568000000000000000:ℤ))
    else
      (if j.val < 107 then
      (13305985280707438981324567097390171024790063512597590864281656818155245348585472000000000000000:ℤ)
    else
      (212895764491319023701193073558242736396641016201561453828506509090483925577367552000000000000000:ℤ))))))))
def rowRow22 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 19 then
      (1024:ℤ)
    else
      (16384:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (262144:ℤ)
    else
      (if j.val < 22 then
      (4194304:ℤ)
    else
      (67108864:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (10125754767507456000:ℤ)
    else
      (162012076280119296000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (2592193220481908736000:ℤ)
    else
      (if j.val < 42 then
      (41475091527710539776000:ℤ)
    else
      (663601464443368636416000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (10617623431093898182656000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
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
      (0:ℤ)
    else
      (if j.val < 59 then
      (25632727402924993577835753897984000000:ℤ)
    else
      (410123638446799897245372062367744000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (6561978215148798355925952997883904000000:ℤ)
    else
      (if j.val < 62 then
      (104991651442380773694815247966142464000000:ℤ)
    else
      (1679866423078092379117043967458279424000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (0:ℤ)
    else
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (0:ℤ)
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (64887677926096691195298369029146135004945842176000000000:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (1038202846817547059124773904466338160079133474816000000000:ℤ)
    else
      (16611245549080752945996382471461410561266135597056000000000:ℤ))
    else
      (if j.val < 80 then
      (265779928785292047135942119543382568980258169552896000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 85 then
      (0:ℤ)
    else
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (0:ℤ)
    else
      (if j.val < 89 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 93 then
      (164259178528165471515846177677850741905002577768882862569816064000000000000:ℤ)
    else
      (2628146856450647544253538842845611870480041244302125801117057024000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (42050349703210360708056621485529789927680659908834012817872912384000000000000:ℤ)
    else
      (if j.val < 96 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 100 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (0:ℤ)
    else
      (if j.val < 103 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 107 then
      (415812040022107468166392721793442844524689484768674714508801775567351417143296000000000000000:ℤ)
    else
      (6652992640353719490662283548695085512395031756298795432140828409077622674292736000000000000000:ℤ))))))))
def rowRow23 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (8:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 4 then
      (6144:ℤ)
    else
      (if j.val < 5 then
      (131072:ℤ)
    else
      (2621440:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (50331648:ℤ)
    else
      (if j.val < 8 then
      (939524096:ℤ)
    else
      (17179869184:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (309237645312:ℤ)
    else
      (5497558138880:ℤ))
    else
      (if j.val < 12 then
      (96757023244288:ℤ)
    else
      (1688849860263936:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (29273397577908224:ℤ)
    else
      (if j.val < 15 then
      (504403158265495552:ℤ)
    else
      (8646911284551352320:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (-40503019070029824000:ℤ))
    else
      (if j.val < 26 then
      (-1296096610240954368000:ℤ)
    else
      (-31106318645782904832000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-663601464443368636416000:ℤ)
    else
      (if j.val < 29 then
      (-13272029288867372728320000:ℤ)
    else
      (-254822962346253556383744000:ℤ)))
    else
      (if j.val < 31 then
      (-4756695297130066385829888000:ℤ)
    else
      (if j.val < 32 then
      (-86979571147521213912317952000:ℤ)
    else
      (-1565632280655381850421723136000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-27833462767206788451941744640000:ℤ)
    else
      (if j.val < 35 then
      (-489868944702839476754174705664000:ℤ)
    else
      (-8550439762085925412436503953408000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-148207622542822707148899401859072000:ℤ)
    else
      (-2553731342276329723181035847417856000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (205061819223399948622686031183872000000:ℤ)
    else
      (6561978215148798355925952997883904000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (157487477163571160542222871949213696000000:ℤ)
    else
      (if j.val < 49 then
      (3359732846156184758234087934916558848000000:ℤ)
    else
      (67194656923123695164681758698331176960000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (1290137412923974947161889767007958597632000000:ℤ)
    else
      (24082565041247532347021942317481893822464000000:ℤ))
    else
      (if j.val < 53 then
      (440366903611383448631258373805383201325056000000:ℤ)
    else
      (7926604265004902075362650728496897623851008000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (140917409155642703562002679617722624424017920000000:ℤ)
    else
      (if j.val < 56 then
      (2480146401139311582691247161271918189862715392000000:ℤ)
    else
      (43289828092613438534247223178564390223058305024000000:ℤ)))
    else
      (if j.val < 58 then
      (750357020271966267926951868428449430533010620416000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (-1038202846817547059124773904466338160079133474816000000000:ℤ))
    else
      (if j.val < 66 then
      (-33222491098161505891992764942922821122532271194112000000000:ℤ)
    else
      (-797339786355876141407826358630147706940774508658688000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (-17009915442258691016700295650776484414736522851385344000000000:ℤ)
    else
      (if j.val < 69 then
      (-340198308845173820334005913015529688294730457027706880000000000:ℤ)
    else
      (-6531807529827337350412913529898170015258824774931972096000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (-121927073890110297207707719224765840284831395798730145792000000000:ℤ)
    else
      (-2229523636847731148940941151538575365208345523176779808768000000000:ℤ))
    else
      (if j.val < 73 then
      (-40131425463259160680936940727694356573750219417182036557824000000000:ℤ)
    else
      (-713447563791273967661101168492344116866670567416569538805760000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (-12556677122726421830835380565465256456853401986531623882981376000000000:ℤ)
    else
      (if j.val < 76 then
      (-219171091596679362865490278960848112701441198310370162321129472000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (5256293712901295088507077685691223740960082488604251602234114048000000000000:ℤ)
    else
      (if j.val < 83 then
      (168201398812841442832226485942119159710722639635336051271491649536000000000000:ℤ)
    else
      (4036833571508194627973435662610859833057343351248065230515799588864000000000000:ℤ)))
    else
      (if j.val < 85 then
      (86119116192174818730099960802365009771889991493292058251003724562432000000000000:ℤ)
    else
      (if j.val < 86 then
      (1722382323843496374601999216047300195437799829865841165020074491248640000000000000:ℤ)
    else
      (33069740617795130392358384948108163752405756733424150368385430231973888000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (617301824865509100657356519031352390044907459023917473543194697663512576000000000000:ℤ)
    else
      (if j.val < 89 then
      (11287804797540737840591662062287586560821164965008776659075560185847087104000000000000:ℤ)
    else
      (203180486355733281130649917121176558094780969370157979863360083345247567872000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (3612097535213036108989331859932027699462772788802808530904179259471067873280000000000000:ℤ)
    else
      (63572916619749435518212240734803687510544801082929430143913554966690794569728000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (0:ℤ)
    else
      (if j.val < 96 then
      (0:ℤ)
    else
      (-26611970561414877962649134194780342049580127025195181728563313636310490697170944000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (-851583057965276094804772294232970945586564064806245815314026036361935702309470208000000000000000:ℤ)
    else
      (-20437993391166626275314535061591302694077537555349899567536624872686456855427284992000000000000000:ℤ))
    else
      (if j.val < 100 then
      (-436010525678221360540043414647281124140320801180797857440781330617311079582448746496000000000000000:ℤ)
    else
      (-8720210513564427210800868292945622482806416023615957148815626612346221591648974929920000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (-167428041860437002447376671224555951669883187653426377257260030957047454559660318654464000000000000000:ℤ)
    else
      (if j.val < 103 then
      (-3125323448061490712351031196191711097837819502863959042135520577864885818446992614883328000000000000000:ℤ)
    else
      (-57148771621695830168704570444648431503320128052369536770478090566672197823030722100723712000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (-1028677889190524943036682268003671767059762304942651661868605630200099560814552997813026816000000000000000:ℤ)
    else
      (-18287606918942665653985462542287498081062440976758251766552988981335103303369831072231587840000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow24 (j : Fin 108) : ℤ :=
  (if j.val < 54 then
      (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (8:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 4 then
      (6144:ℤ)
    else
      (if j.val < 5 then
      (131072:ℤ)
    else
      (2621440:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (50331648:ℤ)
    else
      (if j.val < 8 then
      (939524096:ℤ)
    else
      (17179869184:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (309237645312:ℤ)
    else
      (5497558138880:ℤ))
    else
      (if j.val < 12 then
      (96757023244288:ℤ)
    else
      (1688849860263936:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (29273397577908224:ℤ)
    else
      (if j.val < 15 then
      (504403158265495552:ℤ)
    else
      (8646911284551352320:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (32:ℤ))
    else
      (if j.val < 19 then
      (1024:ℤ)
    else
      (24576:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (524288:ℤ)
    else
      (if j.val < 22 then
      (10485760:ℤ)
    else
      (201326592:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (20251509535014912000:ℤ))
    else
      (if j.val < 26 then
      (648048305120477184000:ℤ)
    else
      (15553159322891452416000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (331800732221684318208000:ℤ)
    else
      (if j.val < 29 then
      (6636014644433686364160000:ℤ)
    else
      (127411481173126778191872000:ℤ)))
    else
      (if j.val < 31 then
      (2378347648565033192914944000:ℤ)
    else
      (if j.val < 32 then
      (43489785573760606956158976000:ℤ)
    else
      (782816140327690925210861568000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (13916731383603394225970872320000:ℤ)
    else
      (if j.val < 35 then
      (244934472351419738377087352832000:ℤ)
    else
      (4275219881042962706218251976704000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (74103811271411353574449700929536000:ℤ)
    else
      (1276865671138164861590517923708928000:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (81006038140059648000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (2592193220481908736000:ℤ)
    else
      (if j.val < 42 then
      (62212637291565809664000:ℤ)
    else
      (1327202928886737272832000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (26544058577734745456640000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (51265454805849987155671507795968000000:ℤ)
    else
      (1640494553787199588981488249470976000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (39371869290892790135555717987303424000000:ℤ)
    else
      (if j.val < 49 then
      (839933211539046189558521983729139712000000:ℤ)
    else
      (16798664230780923791170439674582794240000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (322534353230993736790472441751989649408000000:ℤ)
    else
      (6020641260311883086755485579370473455616000000:ℤ))
    else
      (if j.val < 53 then
      (110091725902845862157814593451345800331264000000:ℤ)
    else
      (1981651066251225518840662682124224405962752000000:ℤ)))))))
    else
      (if j.val < 81 then
      (if j.val < 67 then
      (if j.val < 60 then
      (if j.val < 57 then
      (if j.val < 55 then
      (35229352288910675890500669904430656106004480000000:ℤ)
    else
      (if j.val < 56 then
      (620036600284827895672811790317979547465678848000000:ℤ)
    else
      (10822457023153359633561805794641097555764576256000000:ℤ)))
    else
      (if j.val < 58 then
      (187589255067991566981737967107112357633252655104000000:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (205061819223399948622686031183872000000:ℤ))))
    else
      (if j.val < 63 then
      (if j.val < 61 then
      (6561978215148798355925952997883904000000:ℤ)
    else
      (if j.val < 62 then
      (157487477163571160542222871949213696000000:ℤ)
    else
      (3359732846156184758234087934916558848000000:ℤ)))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (129775355852193382390596738058292270009891684352000000000:ℤ))
    else
      (if j.val < 66 then
      (4152811387270188236499095617865352640316533899264000000000:ℤ)
    else
      (99667473294484517675978294828768463367596813582336000000000:ℤ)))))
    else
      (if j.val < 74 then
      (if j.val < 70 then
      (if j.val < 68 then
      (2126239430282336377087536956347060551842065356423168000000000:ℤ)
    else
      (if j.val < 69 then
      (42524788605646727541750739126941211036841307128463360000000000:ℤ)
    else
      (816475941228417168801614191237271251907353096866496512000000000:ℤ)))
    else
      (if j.val < 72 then
      (if j.val < 71 then
      (15240884236263787150963464903095730035603924474841268224000000000:ℤ)
    else
      (278690454605966393617617643942321920651043190397097476096000000000:ℤ))
    else
      (if j.val < 73 then
      (5016428182907395085117117590961794571718777427147754569728000000000:ℤ)
    else
      (89180945473909245957637646061543014608333820927071192350720000000000:ℤ))))
    else
      (if j.val < 77 then
      (if j.val < 75 then
      (1569584640340802728854422570683157057106675248316452985372672000000000:ℤ)
    else
      (if j.val < 76 then
      (27396386449584920358186284870106014087680149788796270290141184000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 79 then
      (if j.val < 78 then
      (519101423408773529562386952233169080039566737408000000000:ℤ)
    else
      (16611245549080752945996382471461410561266135597056000000000:ℤ))
    else
      (if j.val < 80 then
      (398669893177938070703913179315073853470387254329344000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 94 then
      (if j.val < 87 then
      (if j.val < 84 then
      (if j.val < 82 then
      (328518357056330943031692355355701483810005155537765725139632128000000000000:ℤ)
    else
      (if j.val < 83 then
      (10512587425802590177014155371382447481920164977208503204468228096000000000000:ℤ)
    else
      (252302098219262164248339728913178739566083959453004076907237474304000000000000:ℤ)))
    else
      (if j.val < 85 then
      (5382444762010926170631247550147813110743124468330753640687732785152000000000000:ℤ)
    else
      (if j.val < 86 then
      (107648895240218523412624951002956262214862489366615072813754655703040000000000000:ℤ)
    else
      (2066858788612195649522399059256760234525359795839009398024089389498368000000000000:ℤ))))
    else
      (if j.val < 90 then
      (if j.val < 88 then
      (38581364054094318791084782439459524377806716188994842096449668603969536000000000000:ℤ)
    else
      (if j.val < 89 then
      (705487799846296115036978878892974160051322810313048541192222511615442944000000000000:ℤ)
    else
      (12698780397233330070665619820073534880923810585634873741460005209077972992000000000000:ℤ)))
    else
      (if j.val < 92 then
      (if j.val < 91 then
      (225756095950814756811833241245751731216423299300175533181511203716941742080000000000000:ℤ)
    else
      (3973307288734339719888265045925230469409050067683089383994597185418174660608000000000000:ℤ))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (1314073428225323772126769421422805935240020622151062900558528512000000000000:ℤ)))))
    else
      (if j.val < 101 then
      (if j.val < 97 then
      (if j.val < 95 then
      (42050349703210360708056621485529789927680659908834012817872912384000000000000:ℤ)
    else
      (if j.val < 96 then
      (0:ℤ)
    else
      (831624080044214936332785443586885689049378969537349429017603551134702834286592000000000000000:ℤ)))
    else
      (if j.val < 99 then
      (if j.val < 98 then
      (26611970561414877962649134194780342049580127025195181728563313636310490697170944000000000000000:ℤ)
    else
      (638687293473957071103579220674728209189923048604684361485519527271451776732102656000000000000000:ℤ))
    else
      (if j.val < 100 then
      (13625328927444417516876356707727535129385025036899933045024416581790971236951523328000000000000000:ℤ)
    else
      (272506578548888350337527134154550702587700500737998660900488331635819424739030466560000000000000000:ℤ))))
    else
      (if j.val < 104 then
      (if j.val < 102 then
      (5232126308138656326480520975767373489683849614169574289289375967407732954989384957952000000000000000:ℤ)
    else
      (if j.val < 103 then
      (97666357751921584760969724880990971807431859464498720066735018058277681826468519215104000000000000000:ℤ)
    else
      (1785899113177994692772017826395263484478754001636548024077440330208506181969710065647616000000000000000:ℤ)))
    else
      (if j.val < 106 then
      (if j.val < 105 then
      (32146184037203904469896320875114742720617572029457864433393925943753111275454781181657088000000000000000:ℤ)
    else
      (571487716216958301687045704446484315033201280523695367704780905666721978230307221007237120000000000000000:ℤ))
    else
      (if j.val < 107 then
      (0:ℤ)
    else
      (3326496320176859745331141774347542756197515878149397716070414204538811337146368000000000000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK21L3D9
