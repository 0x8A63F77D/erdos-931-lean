module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 17+3, integer slope 7: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK17L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 84→Col 5 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      ⟨0,0,0,by decide⟩
    else
      ⟨2,0,0,by decide⟩)
    else
      (if i.val < 3 then
      ⟨4,0,0,by decide⟩
    else
      (if i.val < 4 then
      ⟨6,0,0,by decide⟩
    else
      ⟨8,0,0,by decide⟩)))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      ⟨10,0,0,by decide⟩
    else
      ⟨12,0,0,by decide⟩)
    else
      (if i.val < 8 then
      ⟨14,0,0,by decide⟩
    else
      (if i.val < 9 then
      ⟨16,0,0,by decide⟩
    else
      ⟨18,0,0,by decide⟩))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      ⟨20,0,0,by decide⟩
    else
      ⟨22,0,0,by decide⟩)
    else
      (if i.val < 13 then
      ⟨24,0,0,by decide⟩
    else
      (if i.val < 14 then
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩)))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      ⟨4,2,0,by decide⟩
    else
      (if i.val < 17 then
      ⟨6,2,0,by decide⟩
    else
      ⟨8,2,0,by decide⟩))
    else
      (if i.val < 19 then
      ⟨10,2,0,by decide⟩
    else
      (if i.val < 20 then
      ⟨0,0,1,by decide⟩
    else
      ⟨2,0,1,by decide⟩)))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      ⟨4,0,1,by decide⟩
    else
      ⟨6,0,1,by decide⟩)
    else
      (if i.val < 24 then
      ⟨8,0,1,by decide⟩
    else
      (if i.val < 25 then
      ⟨10,0,1,by decide⟩
    else
      ⟨12,0,1,by decide⟩)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      ⟨14,0,1,by decide⟩
    else
      ⟨16,0,1,by decide⟩)
    else
      (if i.val < 29 then
      ⟨18,0,1,by decide⟩
    else
      (if i.val < 30 then
      ⟨20,0,1,by decide⟩
    else
      ⟨22,0,1,by decide⟩))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      ⟨0,2,1,by decide⟩
    else
      ⟨2,2,1,by decide⟩)
    else
      (if i.val < 34 then
      ⟨4,2,1,by decide⟩
    else
      (if i.val < 35 then
      ⟨6,2,1,by decide⟩
    else
      ⟨8,2,1,by decide⟩)))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      ⟨0,0,2,by decide⟩
    else
      (if i.val < 38 then
      ⟨2,0,2,by decide⟩
    else
      ⟨4,0,2,by decide⟩))
    else
      (if i.val < 40 then
      ⟨6,0,2,by decide⟩
    else
      (if i.val < 41 then
      ⟨8,0,2,by decide⟩
    else
      ⟨10,0,2,by decide⟩))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      ⟨12,0,2,by decide⟩
    else
      ⟨14,0,2,by decide⟩)
    else
      (if i.val < 45 then
      ⟨16,0,2,by decide⟩
    else
      (if i.val < 46 then
      ⟨18,0,2,by decide⟩
    else
      ⟨20,0,2,by decide⟩)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      ⟨0,2,2,by decide⟩
    else
      ⟨2,2,2,by decide⟩)
    else
      (if i.val < 50 then
      ⟨4,2,2,by decide⟩
    else
      (if i.val < 51 then
      ⟨6,2,2,by decide⟩
    else
      ⟨0,0,3,by decide⟩))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      ⟨2,0,3,by decide⟩
    else
      ⟨4,0,3,by decide⟩)
    else
      (if i.val < 55 then
      ⟨6,0,3,by decide⟩
    else
      (if i.val < 56 then
      ⟨8,0,3,by decide⟩
    else
      ⟨10,0,3,by decide⟩)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      ⟨12,0,3,by decide⟩
    else
      (if i.val < 59 then
      ⟨14,0,3,by decide⟩
    else
      ⟨16,0,3,by decide⟩))
    else
      (if i.val < 61 then
      ⟨18,0,3,by decide⟩
    else
      (if i.val < 62 then
      ⟨0,2,3,by decide⟩
    else
      ⟨2,2,3,by decide⟩)))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      ⟨4,2,3,by decide⟩
    else
      ⟨0,0,4,by decide⟩)
    else
      (if i.val < 66 then
      ⟨2,0,4,by decide⟩
    else
      (if i.val < 67 then
      ⟨4,0,4,by decide⟩
    else
      ⟨6,0,4,by decide⟩)))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      ⟨8,0,4,by decide⟩
    else
      ⟨10,0,4,by decide⟩)
    else
      (if i.val < 71 then
      ⟨12,0,4,by decide⟩
    else
      (if i.val < 72 then
      ⟨14,0,4,by decide⟩
    else
      ⟨16,0,4,by decide⟩))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      ⟨0,2,4,by decide⟩
    else
      ⟨2,2,4,by decide⟩)
    else
      (if i.val < 76 then
      ⟨0,0,5,by decide⟩
    else
      (if i.val < 77 then
      ⟨2,0,5,by decide⟩
    else
      ⟨4,0,5,by decide⟩)))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      ⟨6,0,5,by decide⟩
    else
      (if i.val < 80 then
      ⟨8,0,5,by decide⟩
    else
      ⟨10,0,5,by decide⟩))
    else
      (if i.val < 82 then
      ⟨12,0,5,by decide⟩
    else
      (if i.val < 83 then
      ⟨14,0,5,by decide⟩
    else
      ⟨0,2,5,by decide⟩)))))))
def rowRow0 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (-26635508121600:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (709450292895819560386560000:ℤ)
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (-18896569038298100683364360515485696000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (503319718089964162193605934522209618376628633600000000:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (-13406176438946662881560730540556272105848328577879910645760000000000:ℤ)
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
      (0:ℤ))))))))
def rowRow1 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (-53271016243200:ℤ)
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (2128350878687458681159680000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (-75586276153192402733457442061942784000000:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (2516598590449820810968029672611048091883143168000000000:ℤ)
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
      (0:ℤ))))))))
def rowRow2 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (-53271016243200:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (2837801171583278241546240000:ℤ)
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (-151172552306384805466914884123885568000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (8053115489439426595097694952355353894026058137600000000:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (-428997646046293212209943377297800707387146514492157140664320000000000:ℤ)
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
      (0:ℤ))))))))
def rowRow3 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (13317754060800:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (53271016243200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (177362573223954890096640000:ℤ)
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (709450292895819560386560000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (2362071129787262585420545064435712000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (9448284519149050341682180257742848000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (31457482380622760137100370907638101148539289600000000:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (125829929522491040548401483630552404594157158400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (418943013717083215048772829392383503307760268058747207680000000000:ℤ)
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
      (1675772054868332860195091317569534013231041072234988830720000000000:ℤ))))))))
def rowRow4 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (4:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (26635508121600:ℤ)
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (106542032486400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (532087719671864670289920000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (2128350878687458681159680000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (9448284519149050341682180257742848000000:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (37793138076596201366728721030971392000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (157287411903113800685501854538190505742696448000000000:ℤ)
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
      (629149647612455202742007418152762022970785792000000000:ℤ))))))))
def rowRow5 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (26635508121600:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (106542032486400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (709450292895819560386560000:ℤ)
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (2837801171583278241546240000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (18896569038298100683364360515485696000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (75586276153192402733457442061942784000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (503319718089964162193605934522209618376628633600000000:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (2013278872359856648774423738088838473506514534400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (13406176438946662881560730540556272105848328577879910645760000000000:ℤ)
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
      (53624705755786651526242922162225088423393314311519642583040000000000:ℤ))))))))
def rowRow6 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (53271016243200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (709450292895819560386560000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (9448284519149050341682180257742848000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (125829929522491040548401483630552404594157158400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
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
      (1675772054868332860195091317569534013231041072234988830720000000000:ℤ))))))))
def rowRow7 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1024:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (if j.val < 9 then
      (65536:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (29964946636800:ℤ)
    else
      (119859786547200:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (479439146188800:ℤ)
    else
      (1917756584755200:ℤ))
    else
      (if j.val < 24 then
      (7671026339020800:ℤ)
    else
      (if j.val < 25 then
      (30684105356083200:ℤ)
    else
      (122736421424332800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (490945685697331200:ℤ)
    else
      (1963782742789324800:ℤ))
    else
      (if j.val < 29 then
      (7855130971157299200:ℤ)
    else
      (if j.val < 30 then
      (31420523884629196800:ℤ)
    else
      (125682095538516787200:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (897898026946271631114240000:ℤ)
    else
      (if j.val < 38 then
      (3591592107785086524456960000:ℤ)
    else
      (14366368431140346097827840000:ℤ)))
    else
      (if j.val < 40 then
      (57465473724561384391311360000:ℤ)
    else
      (if j.val < 41 then
      (229861894898245537565245440000:ℤ)
    else
      (919447579592982150260981760000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (3677790318371928601043927040000:ℤ)
    else
      (14711161273487714404175708160000:ℤ))
    else
      (if j.val < 45 then
      (58844645093950857616702832640000:ℤ)
    else
      (if j.val < 46 then
      (235378580375803430466811330560000:ℤ)
    else
      (941514321503213721867245322240000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (26905466462733037887055896124588032000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (107621865850932151548223584498352128000000:ℤ)
    else
      (430487463403728606192894337993408512000000:ℤ))
    else
      (if j.val < 55 then
      (1721949853614914424771577351973634048000000:ℤ)
    else
      (if j.val < 56 then
      (6887799414459657699086309407894536192000000:ℤ)
    else
      (27551197657838630796345237631578144768000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (110204790631354523185380950526312579072000000:ℤ)
    else
      (if j.val < 59 then
      (440819162525418092741523802105250316288000000:ℤ)
    else
      (1763276650101672370966095208421001265152000000:ℤ)))
    else
      (if j.val < 61 then
      (7053106600406689483864380833684005060608000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (806220866794007536169982552832084303263930777600000000:ℤ))
    else
      (if j.val < 66 then
      (3224883467176030144679930211328337213055723110400000000:ℤ)
    else
      (if j.val < 67 then
      (12899533868704120578719720845313348852222892441600000000:ℤ)
    else
      (51598135474816482314878883381253395408891569766400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (206392541899265929259515533525013581635566279065600000000:ℤ)
    else
      (825570167597063717038062134100054326542265116262400000000:ℤ))
    else
      (if j.val < 71 then
      (3302280670388254868152248536400217306169060465049600000000:ℤ)
    else
      (if j.val < 72 then
      (13209122681553019472608994145600869224676241860198400000000:ℤ)
    else
      (52836490726212077890435976582403476898704967440793600000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (24158365250957076919350573049600442858222593816993128775680000000000:ℤ)
    else
      (if j.val < 77 then
      (96633461003828307677402292198401771432890375267972515102720000000000:ℤ)
    else
      (386533844015313230709609168793607085731561501071890060410880000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (1546135376061252922838436675174428342926246004287560241643520000000000:ℤ)
    else
      (if j.val < 80 then
      (6184541504245011691353746700697713371704984017150240966574080000000000:ℤ)
    else
      (24738166016980046765414986802790853486819936068600963866296320000000000:ℤ)))
    else
      (if j.val < 82 then
      (98952664067920187061659947211163413947279744274403855465185280000000000:ℤ)
    else
      (if j.val < 83 then
      (395810656271680748246639788844653655789118977097615421860741120000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow8 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (4:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (16:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 24 then
      (256:ℤ)
    else
      (if j.val < 25 then
      (1024:ℤ)
    else
      (4096:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (16384:ℤ)
    else
      (65536:ℤ))
    else
      (if j.val < 29 then
      (262144:ℤ)
    else
      (if j.val < 30 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (59929893273600:ℤ)
    else
      (if j.val < 38 then
      (239719573094400:ℤ)
    else
      (958878292377600:ℤ)))
    else
      (if j.val < 40 then
      (3835513169510400:ℤ)
    else
      (if j.val < 41 then
      (15342052678041600:ℤ)
    else
      (61368210712166400:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (245472842848665600:ℤ)
    else
      (981891371394662400:ℤ))
    else
      (if j.val < 45 then
      (3927565485578649600:ℤ)
    else
      (if j.val < 46 then
      (15710261942314598400:ℤ)
    else
      (62841047769258393600:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (2693694080838814893342720000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (10774776323355259573370880000:ℤ)
    else
      (43099105293421038293483520000:ℤ))
    else
      (if j.val < 55 then
      (172396421173684153173934080000:ℤ)
    else
      (if j.val < 56 then
      (689585684694736612695736320000:ℤ)
    else
      (2758342738778946450782945280000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (11033370955115785803131781120000:ℤ)
    else
      (if j.val < 59 then
      (44133483820463143212527124480000:ℤ)
    else
      (176533935281852572850108497920000:ℤ)))
    else
      (if j.val < 61 then
      (706135741127410291400433991680000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (107621865850932151548223584498352128000000:ℤ))
    else
      (if j.val < 66 then
      (430487463403728606192894337993408512000000:ℤ)
    else
      (if j.val < 67 then
      (1721949853614914424771577351973634048000000:ℤ)
    else
      (6887799414459657699086309407894536192000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (27551197657838630796345237631578144768000000:ℤ)
    else
      (110204790631354523185380950526312579072000000:ℤ))
    else
      (if j.val < 71 then
      (440819162525418092741523802105250316288000000:ℤ)
    else
      (if j.val < 72 then
      (1763276650101672370966095208421001265152000000:ℤ)
    else
      (7053106600406689483864380833684005060608000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (4031104333970037680849912764160421516319653888000000000:ℤ)
    else
      (if j.val < 77 then
      (16124417335880150723399651056641686065278615552000000000:ℤ)
    else
      (64497669343520602893598604226566744261114462208000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (257990677374082411574394416906266977044457848832000000000:ℤ)
    else
      (if j.val < 80 then
      (1031962709496329646297577667625067908177831395328000000000:ℤ)
    else
      (4127850837985318585190310670500271632711325581312000000000:ℤ)))
    else
      (if j.val < 82 then
      (16511403351941274340761242682001086530845302325248000000000:ℤ)
    else
      (if j.val < 83 then
      (66045613407765097363044970728004346123381209300992000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow9 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1024:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (if j.val < 9 then
      (65536:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (59929893273600:ℤ)
    else
      (239719573094400:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (958878292377600:ℤ)
    else
      (3835513169510400:ℤ))
    else
      (if j.val < 24 then
      (15342052678041600:ℤ)
    else
      (if j.val < 25 then
      (61368210712166400:ℤ)
    else
      (245472842848665600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (981891371394662400:ℤ)
    else
      (3927565485578649600:ℤ))
    else
      (if j.val < 29 then
      (15710261942314598400:ℤ)
    else
      (if j.val < 30 then
      (62841047769258393600:ℤ)
    else
      (251364191077033574400:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (3591592107785086524456960000:ℤ)
    else
      (if j.val < 38 then
      (14366368431140346097827840000:ℤ)
    else
      (57465473724561384391311360000:ℤ)))
    else
      (if j.val < 40 then
      (229861894898245537565245440000:ℤ)
    else
      (if j.val < 41 then
      (919447579592982150260981760000:ℤ)
    else
      (3677790318371928601043927040000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (14711161273487714404175708160000:ℤ)
    else
      (58844645093950857616702832640000:ℤ))
    else
      (if j.val < 45 then
      (235378580375803430466811330560000:ℤ)
    else
      (if j.val < 46 then
      (941514321503213721867245322240000:ℤ)
    else
      (3766057286012854887468981288960000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (215243731701864303096447168996704256000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (860974926807457212385788675986817024000000:ℤ)
    else
      (3443899707229828849543154703947268096000000:ℤ))
    else
      (if j.val < 55 then
      (13775598828919315398172618815789072384000000:ℤ)
    else
      (if j.val < 56 then
      (55102395315677261592690475263156289536000000:ℤ)
    else
      (220409581262709046370761901052625158144000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (881638325050836185483047604210500632576000000:ℤ)
    else
      (if j.val < 59 then
      (3526553300203344741932190416842002530304000000:ℤ)
    else
      (14106213200813378967728761667368010121216000000:ℤ)))
    else
      (if j.val < 61 then
      (56424852803253515870915046669472040484864000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (12899533868704120578719720845313348852222892441600000000:ℤ))
    else
      (if j.val < 66 then
      (51598135474816482314878883381253395408891569766400000000:ℤ)
    else
      (if j.val < 67 then
      (206392541899265929259515533525013581635566279065600000000:ℤ)
    else
      (825570167597063717038062134100054326542265116262400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (3302280670388254868152248536400217306169060465049600000000:ℤ)
    else
      (13209122681553019472608994145600869224676241860198400000000:ℤ))
    else
      (if j.val < 71 then
      (52836490726212077890435976582403476898704967440793600000000:ℤ)
    else
      (if j.val < 72 then
      (211345962904848311561743906329613907594819869763174400000000:ℤ)
    else
      (845383851619393246246975625318455630379279479052697600000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (773067688030626461419218337587214171463123002143780120821760000000000:ℤ)
    else
      (if j.val < 77 then
      (3092270752122505845676873350348856685852492008575120483287040000000000:ℤ)
    else
      (12369083008490023382707493401395426743409968034300481933148160000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (49476332033960093530829973605581706973639872137201927732592640000000000:ℤ)
    else
      (if j.val < 80 then
      (197905328135840374123319894422326827894559488548807710930370560000000000:ℤ)
    else
      (791621312543361496493279577689307311578237954195230843721482240000000000:ℤ)))
    else
      (if j.val < 82 then
      (3166485250173445985973118310757229246312951816780923374885928960000000000:ℤ)
    else
      (if j.val < 83 then
      (12665941000693783943892473243028916985251807267123693499543715840000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow10 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1024:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (if j.val < 9 then
      (65536:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (64:ℤ)
    else
      (if j.val < 17 then
      (256:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 19 then
      (4096:ℤ)
    else
      (if j.val < 20 then
      (-14982473318400:ℤ)
    else
      (-59929893273600:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-239719573094400:ℤ)
    else
      (-958878292377600:ℤ))
    else
      (if j.val < 24 then
      (-3835513169510400:ℤ)
    else
      (if j.val < 25 then
      (-15342052678041600:ℤ)
    else
      (-61368210712166400:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-245472842848665600:ℤ)
    else
      (-981891371394662400:ℤ))
    else
      (if j.val < 29 then
      (-3927565485578649600:ℤ)
    else
      (if j.val < 30 then
      (-15710261942314598400:ℤ)
    else
      (-62841047769258393600:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-59929893273600:ℤ)
    else
      (-239719573094400:ℤ))
    else
      (if j.val < 34 then
      (-958878292377600:ℤ)
    else
      (if j.val < 35 then
      (-3835513169510400:ℤ)
    else
      (-15342052678041600:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (224474506736567907778560000:ℤ)
    else
      (if j.val < 38 then
      (897898026946271631114240000:ℤ)
    else
      (3591592107785086524456960000:ℤ)))
    else
      (if j.val < 40 then
      (14366368431140346097827840000:ℤ)
    else
      (if j.val < 41 then
      (57465473724561384391311360000:ℤ)
    else
      (229861894898245537565245440000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (919447579592982150260981760000:ℤ)
    else
      (3677790318371928601043927040000:ℤ))
    else
      (if j.val < 45 then
      (14711161273487714404175708160000:ℤ)
    else
      (if j.val < 46 then
      (58844645093950857616702832640000:ℤ)
    else
      (235378580375803430466811330560000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (897898026946271631114240000:ℤ)
    else
      (3591592107785086524456960000:ℤ))
    else
      (if j.val < 50 then
      (14366368431140346097827840000:ℤ)
    else
      (if j.val < 51 then
      (57465473724561384391311360000:ℤ)
    else
      (-3363183307841629735881987015573504000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-13452733231366518943527948062294016000000:ℤ)
    else
      (-53810932925466075774111792249176064000000:ℤ))
    else
      (if j.val < 55 then
      (-215243731701864303096447168996704256000000:ℤ)
    else
      (if j.val < 56 then
      (-860974926807457212385788675986817024000000:ℤ)
    else
      (-3443899707229828849543154703947268096000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-13775598828919315398172618815789072384000000:ℤ)
    else
      (if j.val < 59 then
      (-55102395315677261592690475263156289536000000:ℤ)
    else
      (-220409581262709046370761901052625158144000000:ℤ)))
    else
      (if j.val < 61 then
      (-881638325050836185483047604210500632576000000:ℤ)
    else
      (if j.val < 62 then
      (-13452733231366518943527948062294016000000:ℤ)
    else
      (-53810932925466075774111792249176064000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (-215243731701864303096447168996704256000000:ℤ)
    else
      (50388804174625471010623909552005268953995673600000000:ℤ))
    else
      (if j.val < 66 then
      (201555216698501884042495638208021075815982694400000000:ℤ)
    else
      (if j.val < 67 then
      (806220866794007536169982552832084303263930777600000000:ℤ)
    else
      (3224883467176030144679930211328337213055723110400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (12899533868704120578719720845313348852222892441600000000:ℤ)
    else
      (51598135474816482314878883381253395408891569766400000000:ℤ))
    else
      (if j.val < 71 then
      (206392541899265929259515533525013581635566279065600000000:ℤ)
    else
      (if j.val < 72 then
      (825570167597063717038062134100054326542265116262400000000:ℤ)
    else
      (3302280670388254868152248536400217306169060465049600000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (201555216698501884042495638208021075815982694400000000:ℤ)
    else
      (806220866794007536169982552832084303263930777600000000:ℤ))
    else
      (if j.val < 76 then
      (-754948914092408653729705407800013839319456056781035274240000000000:ℤ)
    else
      (if j.val < 77 then
      (-3019795656369634614918821631200055357277824227124141096960000000000:ℤ)
    else
      (-12079182625478538459675286524800221429111296908496564387840000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-48316730501914153838701146099200885716445187633986257551360000000000:ℤ)
    else
      (if j.val < 80 then
      (-193266922007656615354804584396803542865780750535945030205440000000000:ℤ)
    else
      (-773067688030626461419218337587214171463123002143780120821760000000000:ℤ)))
    else
      (if j.val < 82 then
      (-3092270752122505845676873350348856685852492008575120483287040000000000:ℤ)
    else
      (if j.val < 83 then
      (-12369083008490023382707493401395426743409968034300481933148160000000000:ℤ)
    else
      (-3019795656369634614918821631200055357277824227124141096960000000000:ℤ))))))))
def rowRow11 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (4:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (16:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 24 then
      (256:ℤ)
    else
      (if j.val < 25 then
      (1024:ℤ)
    else
      (4096:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (16384:ℤ)
    else
      (65536:ℤ))
    else
      (if j.val < 29 then
      (262144:ℤ)
    else
      (if j.val < 30 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 34 then
      (64:ℤ)
    else
      (if j.val < 35 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (-29964946636800:ℤ)
    else
      (if j.val < 38 then
      (-119859786547200:ℤ)
    else
      (-479439146188800:ℤ)))
    else
      (if j.val < 40 then
      (-1917756584755200:ℤ)
    else
      (if j.val < 41 then
      (-7671026339020800:ℤ)
    else
      (-30684105356083200:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (-122736421424332800:ℤ)
    else
      (-490945685697331200:ℤ))
    else
      (if j.val < 45 then
      (-1963782742789324800:ℤ)
    else
      (if j.val < 46 then
      (-7855130971157299200:ℤ)
    else
      (-31420523884629196800:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-119859786547200:ℤ)
    else
      (-479439146188800:ℤ))
    else
      (if j.val < 50 then
      (-1917756584755200:ℤ)
    else
      (if j.val < 51 then
      (-7671026339020800:ℤ)
    else
      (673423520209703723335680000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2693694080838814893342720000:ℤ)
    else
      (10774776323355259573370880000:ℤ))
    else
      (if j.val < 55 then
      (43099105293421038293483520000:ℤ)
    else
      (if j.val < 56 then
      (172396421173684153173934080000:ℤ)
    else
      (689585684694736612695736320000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (2758342738778946450782945280000:ℤ)
    else
      (if j.val < 59 then
      (11033370955115785803131781120000:ℤ)
    else
      (44133483820463143212527124480000:ℤ)))
    else
      (if j.val < 61 then
      (176533935281852572850108497920000:ℤ)
    else
      (if j.val < 62 then
      (2693694080838814893342720000:ℤ)
    else
      (10774776323355259573370880000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (43099105293421038293483520000:ℤ)
    else
      (-13452733231366518943527948062294016000000:ℤ))
    else
      (if j.val < 66 then
      (-53810932925466075774111792249176064000000:ℤ)
    else
      (if j.val < 67 then
      (-215243731701864303096447168996704256000000:ℤ)
    else
      (-860974926807457212385788675986817024000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (-3443899707229828849543154703947268096000000:ℤ)
    else
      (-13775598828919315398172618815789072384000000:ℤ))
    else
      (if j.val < 71 then
      (-55102395315677261592690475263156289536000000:ℤ)
    else
      (if j.val < 72 then
      (-220409581262709046370761901052625158144000000:ℤ)
    else
      (-881638325050836185483047604210500632576000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-53810932925466075774111792249176064000000:ℤ)
    else
      (-215243731701864303096447168996704256000000:ℤ))
    else
      (if j.val < 76 then
      (251944020873127355053119547760026344769978368000000000:ℤ)
    else
      (if j.val < 77 then
      (1007776083492509420212478191040105379079913472000000000:ℤ)
    else
      (4031104333970037680849912764160421516319653888000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (16124417335880150723399651056641686065278615552000000000:ℤ)
    else
      (if j.val < 80 then
      (64497669343520602893598604226566744261114462208000000000:ℤ)
    else
      (257990677374082411574394416906266977044457848832000000000:ℤ)))
    else
      (if j.val < 82 then
      (1031962709496329646297577667625067908177831395328000000000:ℤ)
    else
      (if j.val < 83 then
      (4127850837985318585190310670500271632711325581312000000000:ℤ)
    else
      (1007776083492509420212478191040105379079913472000000000:ℤ))))))))
def rowRow12 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (if j.val < 4 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1024:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (if j.val < 9 then
      (65536:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (64:ℤ)
    else
      (if j.val < 17 then
      (256:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 19 then
      (4096:ℤ)
    else
      (if j.val < 20 then
      (-29964946636800:ℤ)
    else
      (-119859786547200:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-479439146188800:ℤ)
    else
      (-1917756584755200:ℤ))
    else
      (if j.val < 24 then
      (-7671026339020800:ℤ)
    else
      (if j.val < 25 then
      (-30684105356083200:ℤ)
    else
      (-122736421424332800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-490945685697331200:ℤ)
    else
      (-1963782742789324800:ℤ))
    else
      (if j.val < 29 then
      (-7855130971157299200:ℤ)
    else
      (if j.val < 30 then
      (-31420523884629196800:ℤ)
    else
      (-125682095538516787200:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-119859786547200:ℤ)
    else
      (-479439146188800:ℤ))
    else
      (if j.val < 34 then
      (-1917756584755200:ℤ)
    else
      (if j.val < 35 then
      (-7671026339020800:ℤ)
    else
      (-30684105356083200:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (897898026946271631114240000:ℤ)
    else
      (if j.val < 38 then
      (3591592107785086524456960000:ℤ)
    else
      (14366368431140346097827840000:ℤ)))
    else
      (if j.val < 40 then
      (57465473724561384391311360000:ℤ)
    else
      (if j.val < 41 then
      (229861894898245537565245440000:ℤ)
    else
      (919447579592982150260981760000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (3677790318371928601043927040000:ℤ)
    else
      (14711161273487714404175708160000:ℤ))
    else
      (if j.val < 45 then
      (58844645093950857616702832640000:ℤ)
    else
      (if j.val < 46 then
      (235378580375803430466811330560000:ℤ)
    else
      (941514321503213721867245322240000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (3591592107785086524456960000:ℤ)
    else
      (14366368431140346097827840000:ℤ))
    else
      (if j.val < 50 then
      (57465473724561384391311360000:ℤ)
    else
      (if j.val < 51 then
      (229861894898245537565245440000:ℤ)
    else
      (-26905466462733037887055896124588032000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-107621865850932151548223584498352128000000:ℤ)
    else
      (-430487463403728606192894337993408512000000:ℤ))
    else
      (if j.val < 55 then
      (-1721949853614914424771577351973634048000000:ℤ)
    else
      (if j.val < 56 then
      (-6887799414459657699086309407894536192000000:ℤ)
    else
      (-27551197657838630796345237631578144768000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-110204790631354523185380950526312579072000000:ℤ)
    else
      (if j.val < 59 then
      (-440819162525418092741523802105250316288000000:ℤ)
    else
      (-1763276650101672370966095208421001265152000000:ℤ)))
    else
      (if j.val < 61 then
      (-7053106600406689483864380833684005060608000000:ℤ)
    else
      (if j.val < 62 then
      (-107621865850932151548223584498352128000000:ℤ)
    else
      (-430487463403728606192894337993408512000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (-1721949853614914424771577351973634048000000:ℤ)
    else
      (806220866794007536169982552832084303263930777600000000:ℤ))
    else
      (if j.val < 66 then
      (3224883467176030144679930211328337213055723110400000000:ℤ)
    else
      (if j.val < 67 then
      (12899533868704120578719720845313348852222892441600000000:ℤ)
    else
      (51598135474816482314878883381253395408891569766400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (206392541899265929259515533525013581635566279065600000000:ℤ)
    else
      (825570167597063717038062134100054326542265116262400000000:ℤ))
    else
      (if j.val < 71 then
      (3302280670388254868152248536400217306169060465049600000000:ℤ)
    else
      (if j.val < 72 then
      (13209122681553019472608994145600869224676241860198400000000:ℤ)
    else
      (52836490726212077890435976582403476898704967440793600000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (3224883467176030144679930211328337213055723110400000000:ℤ)
    else
      (12899533868704120578719720845313348852222892441600000000:ℤ))
    else
      (if j.val < 76 then
      (-24158365250957076919350573049600442858222593816993128775680000000000:ℤ)
    else
      (if j.val < 77 then
      (-96633461003828307677402292198401771432890375267972515102720000000000:ℤ)
    else
      (-386533844015313230709609168793607085731561501071890060410880000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-1546135376061252922838436675174428342926246004287560241643520000000000:ℤ)
    else
      (if j.val < 80 then
      (-6184541504245011691353746700697713371704984017150240966574080000000000:ℤ)
    else
      (-24738166016980046765414986802790853486819936068600963866296320000000000:ℤ)))
    else
      (if j.val < 82 then
      (-98952664067920187061659947211163413947279744274403855465185280000000000:ℤ)
    else
      (if j.val < 83 then
      (-395810656271680748246639788844653655789118977097615421860741120000000000:ℤ)
    else
      (-96633461003828307677402292198401771432890375267972515102720000000000:ℤ))))))))
def rowRow13 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (64:ℤ)
    else
      (if j.val < 17 then
      (256:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 19 then
      (4096:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-59929893273600:ℤ)
    else
      (-239719573094400:ℤ))
    else
      (if j.val < 34 then
      (-958878292377600:ℤ)
    else
      (if j.val < 35 then
      (-3835513169510400:ℤ)
    else
      (-15342052678041600:ℤ))))
    else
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (897898026946271631114240000:ℤ)
    else
      (3591592107785086524456960000:ℤ))
    else
      (if j.val < 50 then
      (14366368431140346097827840000:ℤ)
    else
      (if j.val < 51 then
      (57465473724561384391311360000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (-13452733231366518943527948062294016000000:ℤ)
    else
      (-53810932925466075774111792249176064000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (-215243731701864303096447168996704256000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (201555216698501884042495638208021075815982694400000000:ℤ)
    else
      (806220866794007536169982552832084303263930777600000000:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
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
      (-3019795656369634614918821631200055357277824227124141096960000000000:ℤ))))))))
def rowRow14 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (if j.val < 4 then
      (192:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (5120:ℤ)
    else
      (24576:ℤ))
    else
      (if j.val < 8 then
      (114688:ℤ)
    else
      (if j.val < 9 then
      (524288:ℤ)
    else
      (2359296:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (10485760:ℤ)
    else
      (46137344:ℤ))
    else
      (if j.val < 13 then
      (201326592:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (119859786547200:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (958878292377600:ℤ)
    else
      (5753269754265600:ℤ))
    else
      (if j.val < 24 then
      (30684105356083200:ℤ)
    else
      (if j.val < 25 then
      (153420526780416000:ℤ)
    else
      (736418528545996800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (3436619799881318400:ℤ)
    else
      (15710261942314598400:ℤ))
    else
      (if j.val < 29 then
      (70696178740415692800:ℤ)
    else
      (if j.val < 30 then
      (314205238846291968000:ℤ)
    else
      (1382503050923684659200:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (3591592107785086524456960000:ℤ)
    else
      (28732736862280692195655680000:ℤ)))
    else
      (if j.val < 40 then
      (172396421173684153173934080000:ℤ)
    else
      (if j.val < 41 then
      (919447579592982150260981760000:ℤ)
    else
      (4597237897964910751304908800000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (22066741910231571606263562240000:ℤ)
    else
      (102978128914414000829229957120000:ℤ))
    else
      (if j.val < 45 then
      (470757160751606860933622661120000:ℤ)
    else
      (if j.val < 46 then
      (2118407223382230874201301975040000:ℤ)
    else
      (9415143215032137218672453222400000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (107621865850932151548223584498352128000000:ℤ)
    else
      (860974926807457212385788675986817024000000:ℤ))
    else
      (if j.val < 55 then
      (5165849560844743274314732055920902144000000:ℤ)
    else
      (if j.val < 56 then
      (27551197657838630796345237631578144768000000:ℤ)
    else
      (137755988289193153981726188157890723840000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (661228743788127139112285703157875474432000000:ℤ)
    else
      (if j.val < 59 then
      (3085734137677926649190666614736752214016000000:ℤ)
    else
      (14106213200813378967728761667368010121216000000:ℤ)))
    else
      (if j.val < 61 then
      (63477959403660205354779427503156045545472000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (3224883467176030144679930211328337213055723110400000000:ℤ)
    else
      (if j.val < 67 then
      (25799067737408241157439441690626697704445784883200000000:ℤ)
    else
      (154794406424449446944636650143760186226674709299200000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (825570167597063717038062134100054326542265116262400000000:ℤ)
    else
      (4127850837985318585190310670500271632711325581312000000000:ℤ))
    else
      (if j.val < 71 then
      (19813684022329529208913491218401303837014362790297600000000:ℤ)
    else
      (if j.val < 72 then
      (92463858770871136308262959019206084572733693021388800000000:ℤ)
    else
      (422691925809696623123487812659227815189639739526348800000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (96633461003828307677402292198401771432890375267972515102720000000000:ℤ)
    else
      (773067688030626461419218337587214171463123002143780120821760000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (4638406128183758768515310025523285028778738012862680724930560000000000:ℤ)
    else
      (if j.val < 80 then
      (24738166016980046765414986802790853486819936068600963866296320000000000:ℤ)
    else
      (123690830084900233827074934013954267434099680343004819331481600000000000:ℤ)))
    else
      (if j.val < 82 then
      (593715984407521122369959683266980483683678465646423132791111680000000000:ℤ)
    else
      (if j.val < 83 then
      (2770674593901765237726478521912575590523832839683307953025187840000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow15 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (if j.val < 4 then
      (192:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (5120:ℤ)
    else
      (24576:ℤ))
    else
      (if j.val < 8 then
      (114688:ℤ)
    else
      (if j.val < 9 then
      (524288:ℤ)
    else
      (2359296:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (10485760:ℤ)
    else
      (46137344:ℤ))
    else
      (if j.val < 13 then
      (201326592:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (128:ℤ)
    else
      (if j.val < 17 then
      (768:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 19 then
      (20480:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (-59929893273600:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-479439146188800:ℤ)
    else
      (-2876634877132800:ℤ))
    else
      (if j.val < 24 then
      (-15342052678041600:ℤ)
    else
      (if j.val < 25 then
      (-76710263390208000:ℤ)
    else
      (-368209264272998400:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-1718309899940659200:ℤ)
    else
      (-7855130971157299200:ℤ))
    else
      (if j.val < 29 then
      (-35348089370207846400:ℤ)
    else
      (if j.val < 30 then
      (-157102619423145984000:ℤ)
    else
      (-691251525461842329600:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (-239719573094400:ℤ))
    else
      (if j.val < 34 then
      (-1917756584755200:ℤ)
    else
      (if j.val < 35 then
      (-11506539508531200:ℤ)
    else
      (-61368210712166400:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (897898026946271631114240000:ℤ)
    else
      (7183184215570173048913920000:ℤ)))
    else
      (if j.val < 40 then
      (43099105293421038293483520000:ℤ)
    else
      (if j.val < 41 then
      (229861894898245537565245440000:ℤ)
    else
      (1149309474491227687826227200000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (5516685477557892901565890560000:ℤ)
    else
      (25744532228603500207307489280000:ℤ))
    else
      (if j.val < 45 then
      (117689290187901715233405665280000:ℤ)
    else
      (if j.val < 46 then
      (529601805845557718550325493760000:ℤ)
    else
      (2353785803758034304668113305600000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (3591592107785086524456960000:ℤ))
    else
      (if j.val < 50 then
      (28732736862280692195655680000:ℤ)
    else
      (if j.val < 51 then
      (172396421173684153173934080000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-13452733231366518943527948062294016000000:ℤ)
    else
      (-107621865850932151548223584498352128000000:ℤ))
    else
      (if j.val < 55 then
      (-645731195105592909289341506990112768000000:ℤ)
    else
      (if j.val < 56 then
      (-3443899707229828849543154703947268096000000:ℤ)
    else
      (-17219498536149144247715773519736340480000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-82653592973515892389035712894734434304000000:ℤ)
    else
      (if j.val < 59 then
      (-385716767209740831148833326842094026752000000:ℤ)
    else
      (-1763276650101672370966095208421001265152000000:ℤ)))
    else
      (if j.val < 61 then
      (-7934744925457525669347428437894505693184000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (-53810932925466075774111792249176064000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (-430487463403728606192894337993408512000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (201555216698501884042495638208021075815982694400000000:ℤ)
    else
      (if j.val < 67 then
      (1612441733588015072339965105664168606527861555200000000:ℤ)
    else
      (9674650401528090434039790633985011639167169331200000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (51598135474816482314878883381253395408891569766400000000:ℤ)
    else
      (257990677374082411574394416906266977044457848832000000000:ℤ))
    else
      (if j.val < 71 then
      (1238355251395595575557093201150081489813397674393600000000:ℤ)
    else
      (if j.val < 72 then
      (5778991173179446019266434938700380285795855813836800000000:ℤ)
    else
      (26418245363106038945217988291201738449352483720396800000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (806220866794007536169982552832084303263930777600000000:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (-3019795656369634614918821631200055357277824227124141096960000000000:ℤ)
    else
      (-24158365250957076919350573049600442858222593816993128775680000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-144950191505742461516103438297602657149335562901958772654080000000000:ℤ)
    else
      (if j.val < 80 then
      (-773067688030626461419218337587214171463123002143780120821760000000000:ℤ)
    else
      (-3865338440153132307096091687936070857315615010718900604108800000000000:ℤ)))
    else
      (if j.val < 82 then
      (-18553624512735035074061240102093140115114952051450722899722240000000000:ℤ)
    else
      (if j.val < 83 then
      (-86583581059430163678952453809767987203869776240103373532037120000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow16 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (65536:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1048576:ℤ)
    else
      (16777216:ℤ))
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (if j.val < 9 then
      (4294967296:ℤ)
    else
      (68719476736:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ))
    else
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (-42807066624000:ℤ)
    else
      (-684913065984000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-10958609055744000:ℤ)
    else
      (-175337744891904000:ℤ))
    else
      (if j.val < 24 then
      (-2805403918270464000:ℤ)
    else
      (if j.val < 25 then
      (-44886462692327424000:ℤ)
    else
      (-718183403077238784000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-11490934449235820544000:ℤ)
    else
      (-183854951187773128704000:ℤ))
    else
      (if j.val < 29 then
      (-2941679219004370059264000:ℤ)
    else
      (if j.val < 30 then
      (-47066867504069920948224000:ℤ)
    else
      (-753069880065118735171584000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (1832444952951574757376000000:ℤ)
    else
      (if j.val < 38 then
      (29319119247225196118016000000:ℤ)
    else
      (469105907955603137888256000000:ℤ)))
    else
      (if j.val < 40 then
      (7505694527289650206212096000000:ℤ)
    else
      (if j.val < 41 then
      (120091112436634403299393536000000:ℤ)
    else
      (1921457798986150452790296576000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (30743324783778407244644745216000000:ℤ)
    else
      (491893196540454515914315923456000000:ℤ))
    else
      (if j.val < 45 then
      (7870291144647272254629054775296000000:ℤ)
    else
      (if j.val < 46 then
      (125924658314356356074064876404736000000:ℤ)
    else
      (2014794533029701697185038022475776000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (-78441593185810606084711067418624000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-1255065490972969697355377078697984000000000:ℤ)
    else
      (-20081047855567515157686033259167744000000000:ℤ))
    else
      (if j.val < 55 then
      (-321296765689080242522976532146683904000000000:ℤ)
    else
      (if j.val < 56 then
      (-5140748251025283880367624514346942464000000000:ℤ)
    else
      (-82251972016404542085881992229551079424000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-1316031552262472673374111875672817270784000000000:ℤ)
    else
      (if j.val < 59 then
      (-21056504836199562773985790010765076332544000000000:ℤ)
    else
      (-336904077379193004383772640172241221320704000000000:ℤ)))
    else
      (if j.val < 61 then
      (-5390465238067088070140362242755859541131264000000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (3357854505597699026114046450779193266405376000000000000:ℤ))
    else
      (if j.val < 66 then
      (53725672089563184417824743212467092262486016000000000000:ℤ)
    else
      (if j.val < 67 then
      (859610753433010950685195891399473476199776256000000000000:ℤ)
    else
      (13753772054928175210963134262391575619196420096000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (220060352878850803375410148198265209907142721536000000000000:ℤ)
    else
      (3520965646061612854006562371172243358514283544576000000000000:ℤ))
    else
      (if j.val < 71 then
      (56335450336985805664104997938755893736228536713216000000000000:ℤ)
    else
      (if j.val < 72 then
      (901367205391772890625679967020094299779656587411456000000000000:ℤ)
    else
      (14421875286268366250010879472321508796474505398583296000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (-143739901534819283151963902240735662867987111423770624000000000000000:ℤ)
    else
      (if j.val < 77 then
      (-2299838424557108530431422435851770605887793782780329984000000000000000:ℤ)
    else
      (-36797414792913736486902758973628329694204700524485279744000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-588758636686619783790444143578053275107275208391764475904000000000000000:ℤ)
    else
      (if j.val < 80 then
      (-9420138186985916540647106297248852401716403334268231614464000000000000000:ℤ)
    else
      (-150722210991774664650353700755981638427462453348291705831424000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (-2411555375868394634405659212095706214839399253572667293302784000000000000000:ℤ)
    else
      (if j.val < 83 then
      (-38584886013894314150490547393531299437430388057162676692844544000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow17 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (16:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (256:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 24 then
      (65536:ℤ)
    else
      (if j.val < 25 then
      (1048576:ℤ)
    else
      (16777216:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (268435456:ℤ)
    else
      (4294967296:ℤ))
    else
      (if j.val < 29 then
      (68719476736:ℤ)
    else
      (if j.val < 30 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (-85614133248000:ℤ)
    else
      (if j.val < 38 then
      (-1369826131968000:ℤ)
    else
      (-21917218111488000:ℤ)))
    else
      (if j.val < 40 then
      (-350675489783808000:ℤ)
    else
      (if j.val < 41 then
      (-5610807836540928000:ℤ)
    else
      (-89772925384654848000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (-1436366806154477568000:ℤ)
    else
      (-22981868898471641088000:ℤ))
    else
      (if j.val < 45 then
      (-367709902375546257408000:ℤ)
    else
      (if j.val < 46 then
      (-5883358438008740118528000:ℤ)
    else
      (-94133735008139841896448000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (5497334858854724272128000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (87957357741675588354048000000:ℤ)
    else
      (1407317723866809413664768000000:ℤ))
    else
      (if j.val < 55 then
      (22517083581868950618636288000000:ℤ)
    else
      (if j.val < 56 then
      (360273337309903209898180608000000:ℤ)
    else
      (5764373396958451358370889728000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (92229974351335221733934235648000000:ℤ)
    else
      (if j.val < 59 then
      (1475679589621363547742947770368000000:ℤ)
    else
      (23610873433941816763887164325888000000:ℤ)))
    else
      (if j.val < 61 then
      (377773974943069068222194629214208000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (-313766372743242424338844269674496000000000:ℤ))
    else
      (if j.val < 66 then
      (-5020261963891878789421508314791936000000000:ℤ)
    else
      (if j.val < 67 then
      (-80324191422270060630744133036670976000000000:ℤ)
    else
      (-1285187062756320970091906128586735616000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (-20562993004101135521470498057387769856000000000:ℤ)
    else
      (-329007888065618168343527968918204317696000000000:ℤ))
    else
      (if j.val < 71 then
      (-5264126209049890693496447502691269083136000000000:ℤ)
    else
      (if j.val < 72 then
      (-84226019344798251095943160043060305330176000000000:ℤ)
    else
      (-1347616309516772017535090560688964885282816000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (16789272527988495130570232253895966332026880000000000000:ℤ)
    else
      (if j.val < 77 then
      (268628360447815922089123716062335461312430080000000000000:ℤ)
    else
      (4298053767165054753425979456997367380998881280000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (68768860274640876054815671311957878095982100480000000000000:ℤ)
    else
      (if j.val < 80 then
      (1100301764394254016877050740991326049535713607680000000000000:ℤ)
    else
      (17604828230308064270032811855861216792571417722880000000000000:ℤ)))
    else
      (if j.val < 82 then
      (281677251684929028320524989693779468681142683566080000000000000:ℤ)
    else
      (if j.val < 83 then
      (4506836026958864453128399835100471498898282937057280000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow18 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (65536:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1048576:ℤ)
    else
      (16777216:ℤ))
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (if j.val < 9 then
      (4294967296:ℤ)
    else
      (68719476736:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ))
    else
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (-85614133248000:ℤ)
    else
      (-1369826131968000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-21917218111488000:ℤ)
    else
      (-350675489783808000:ℤ))
    else
      (if j.val < 24 then
      (-5610807836540928000:ℤ)
    else
      (if j.val < 25 then
      (-89772925384654848000:ℤ)
    else
      (-1436366806154477568000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-22981868898471641088000:ℤ)
    else
      (-367709902375546257408000:ℤ))
    else
      (if j.val < 29 then
      (-5883358438008740118528000:ℤ)
    else
      (if j.val < 30 then
      (-94133735008139841896448000:ℤ)
    else
      (-1506139760130237470343168000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (7329779811806299029504000000:ℤ)
    else
      (if j.val < 38 then
      (117276476988900784472064000000:ℤ)
    else
      (1876423631822412551553024000000:ℤ)))
    else
      (if j.val < 40 then
      (30022778109158600824848384000000:ℤ)
    else
      (if j.val < 41 then
      (480364449746537613197574144000000:ℤ)
    else
      (7685831195944601811161186304000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (122973299135113628978578980864000000:ℤ)
    else
      (1967572786161818063657263693824000000:ℤ))
    else
      (if j.val < 45 then
      (31481164578589089018516219101184000000:ℤ)
    else
      (if j.val < 46 then
      (503698633257425424296259505618944000000:ℤ)
    else
      (8059178132118806788740152089903104000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (-627532745486484848677688539348992000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-10040523927783757578843016629583872000000000:ℤ)
    else
      (-160648382844540121261488266073341952000000000:ℤ))
    else
      (if j.val < 55 then
      (-2570374125512641940183812257173471232000000000:ℤ)
    else
      (if j.val < 56 then
      (-41125986008202271042940996114775539712000000000:ℤ)
    else
      (-658015776131236336687055937836408635392000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-10528252418099781386992895005382538166272000000000:ℤ)
    else
      (if j.val < 59 then
      (-168452038689596502191886320086120610660352000000000:ℤ)
    else
      (-2695232619033544035070181121377929770565632000000000:ℤ)))
    else
      (if j.val < 61 then
      (-43123721904536704561122897942046876329050112000000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (53725672089563184417824743212467092262486016000000000000:ℤ))
    else
      (if j.val < 66 then
      (859610753433010950685195891399473476199776256000000000000:ℤ)
    else
      (if j.val < 67 then
      (13753772054928175210963134262391575619196420096000000000000:ℤ)
    else
      (220060352878850803375410148198265209907142721536000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (3520965646061612854006562371172243358514283544576000000000000:ℤ)
    else
      (56335450336985805664104997938755893736228536713216000000000000:ℤ))
    else
      (if j.val < 71 then
      (901367205391772890625679967020094299779656587411456000000000000:ℤ)
    else
      (if j.val < 72 then
      (14421875286268366250010879472321508796474505398583296000000000000:ℤ)
    else
      (230750004580293860000174071557144140743592086377332736000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (-4599676849114217060862844871703541211775587565560659968000000000000000:ℤ)
    else
      (if j.val < 77 then
      (-73594829585827472973805517947256659388409401048970559488000000000000000:ℤ)
    else
      (-1177517273373239567580888287156106550214550416783528951808000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-18840276373971833081294212594497704803432806668536463228928000000000000000:ℤ)
    else
      (if j.val < 80 then
      (-301444421983549329300707401511963276854924906696583411662848000000000000000:ℤ)
    else
      (-4823110751736789268811318424191412429678798507145334586605568000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (-77169772027788628300981094787062598874860776114325353385689088000000000000000:ℤ)
    else
      (if j.val < 83 then
      (-1234716352444618052815697516593001581997772417829205654171025408000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow19 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (65536:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1048576:ℤ)
    else
      (16777216:ℤ))
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (if j.val < 9 then
      (4294967296:ℤ)
    else
      (68719476736:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ))
    else
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (1024:ℤ)
    else
      (if j.val < 17 then
      (16384:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 19 then
      (4194304:ℤ)
    else
      (if j.val < 20 then
      (21403533312000:ℤ)
    else
      (342456532992000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (5479304527872000:ℤ)
    else
      (87668872445952000:ℤ))
    else
      (if j.val < 24 then
      (1402701959135232000:ℤ)
    else
      (if j.val < 25 then
      (22443231346163712000:ℤ)
    else
      (359091701538619392000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (5745467224617910272000:ℤ)
    else
      (91927475593886564352000:ℤ))
    else
      (if j.val < 29 then
      (1470839609502185029632000:ℤ)
    else
      (if j.val < 30 then
      (23533433752034960474112000:ℤ)
    else
      (376534940032559367585792000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (85614133248000:ℤ)
    else
      (1369826131968000:ℤ))
    else
      (if j.val < 34 then
      (21917218111488000:ℤ)
    else
      (if j.val < 35 then
      (350675489783808000:ℤ)
    else
      (5610807836540928000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (458111238237893689344000000:ℤ)
    else
      (if j.val < 38 then
      (7329779811806299029504000000:ℤ)
    else
      (117276476988900784472064000000:ℤ)))
    else
      (if j.val < 40 then
      (1876423631822412551553024000000:ℤ)
    else
      (if j.val < 41 then
      (30022778109158600824848384000000:ℤ)
    else
      (480364449746537613197574144000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (7685831195944601811161186304000000:ℤ)
    else
      (122973299135113628978578980864000000:ℤ))
    else
      (if j.val < 45 then
      (1967572786161818063657263693824000000:ℤ)
    else
      (if j.val < 46 then
      (31481164578589089018516219101184000000:ℤ)
    else
      (503698633257425424296259505618944000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (1832444952951574757376000000:ℤ)
    else
      (29319119247225196118016000000:ℤ))
    else
      (if j.val < 50 then
      (469105907955603137888256000000:ℤ)
    else
      (if j.val < 51 then
      (7505694527289650206212096000000:ℤ)
    else
      (9805199148226325760588883427328000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (156883186371621212169422134837248000000000:ℤ)
    else
      (2510130981945939394710754157395968000000000:ℤ))
    else
      (if j.val < 55 then
      (40162095711135030315372066518335488000000000:ℤ)
    else
      (if j.val < 56 then
      (642593531378160485045953064293367808000000000:ℤ)
    else
      (10281496502050567760735249028693884928000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (164503944032809084171763984459102158848000000000:ℤ)
    else
      (if j.val < 59 then
      (2632063104524945346748223751345634541568000000000:ℤ)
    else
      (42113009672399125547971580021530152665088000000000:ℤ)))
    else
      (if j.val < 61 then
      (673808154758386008767545280344482442641408000000000:ℤ)
    else
      (if j.val < 62 then
      (39220796592905303042355533709312000000000:ℤ)
    else
      (627532745486484848677688539348992000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (10040523927783757578843016629583872000000000:ℤ)
    else
      (209865906599856189132127903173699579150336000000000000:ℤ))
    else
      (if j.val < 66 then
      (3357854505597699026114046450779193266405376000000000000:ℤ)
    else
      (if j.val < 67 then
      (53725672089563184417824743212467092262486016000000000000:ℤ)
    else
      (859610753433010950685195891399473476199776256000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (13753772054928175210963134262391575619196420096000000000000:ℤ)
    else
      (220060352878850803375410148198265209907142721536000000000000:ℤ))
    else
      (if j.val < 71 then
      (3520965646061612854006562371172243358514283544576000000000000:ℤ)
    else
      (if j.val < 72 then
      (56335450336985805664104997938755893736228536713216000000000000:ℤ)
    else
      (901367205391772890625679967020094299779656587411456000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (839463626399424756528511612694798316601344000000000000:ℤ)
    else
      (13431418022390796104456185803116773065621504000000000000:ℤ))
    else
      (if j.val < 76 then
      (4491871922963102598498871945022989464624597231992832000000000000000:ℤ)
    else
      (if j.val < 77 then
      (71869950767409641575981951120367831433993555711885312000000000000000:ℤ)
    else
      (1149919212278554265215711217925885302943896891390164992000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (18398707396456868243451379486814164847102350262242639872000000000000000:ℤ)
    else
      (if j.val < 80 then
      (294379318343309891895222071789026637553637604195882237952000000000000000:ℤ)
    else
      (4710069093492958270323553148624426200858201667134115807232000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (75361105495887332325176850377990819213731226674145852915712000000000000000:ℤ)
    else
      (if j.val < 83 then
      (1205777687934197317202829606047853107419699626786333646651392000000000000000:ℤ)
    else
      (17967487691852410393995487780091957858498388927971328000000000000000:ℤ))))))))
def rowRow20 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (16:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (256:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 24 then
      (65536:ℤ)
    else
      (if j.val < 25 then
      (1048576:ℤ)
    else
      (16777216:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (268435456:ℤ)
    else
      (4294967296:ℤ))
    else
      (if j.val < 29 then
      (68719476736:ℤ)
    else
      (if j.val < 30 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 34 then
      (1024:ℤ)
    else
      (if j.val < 35 then
      (16384:ℤ)
    else
      (262144:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (42807066624000:ℤ)
    else
      (if j.val < 38 then
      (684913065984000:ℤ)
    else
      (10958609055744000:ℤ)))
    else
      (if j.val < 40 then
      (175337744891904000:ℤ)
    else
      (if j.val < 41 then
      (2805403918270464000:ℤ)
    else
      (44886462692327424000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (718183403077238784000:ℤ)
    else
      (11490934449235820544000:ℤ))
    else
      (if j.val < 45 then
      (183854951187773128704000:ℤ)
    else
      (if j.val < 46 then
      (2941679219004370059264000:ℤ)
    else
      (47066867504069920948224000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (171228266496000:ℤ)
    else
      (2739652263936000:ℤ))
    else
      (if j.val < 50 then
      (43834436222976000:ℤ)
    else
      (if j.val < 51 then
      (701350979567616000:ℤ)
    else
      (1374333714713681068032000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (21989339435418897088512000000:ℤ)
    else
      (351829430966702353416192000000:ℤ))
    else
      (if j.val < 55 then
      (5629270895467237654659072000000:ℤ)
    else
      (if j.val < 56 then
      (90068334327475802474545152000000:ℤ)
    else
      (1441093349239612839592722432000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (23057493587833805433483558912000000:ℤ)
    else
      (if j.val < 59 then
      (368919897405340886935736942592000000:ℤ)
    else
      (5902718358485454190971791081472000000:ℤ)))
    else
      (if j.val < 61 then
      (94443493735767267055548657303552000000:ℤ)
    else
      (if j.val < 62 then
      (5497334858854724272128000000:ℤ)
    else
      (87957357741675588354048000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (1407317723866809413664768000000:ℤ)
    else
      (39220796592905303042355533709312000000000:ℤ))
    else
      (if j.val < 66 then
      (627532745486484848677688539348992000000000:ℤ)
    else
      (if j.val < 67 then
      (10040523927783757578843016629583872000000000:ℤ)
    else
      (160648382844540121261488266073341952000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (2570374125512641940183812257173471232000000000:ℤ)
    else
      (41125986008202271042940996114775539712000000000:ℤ))
    else
      (if j.val < 71 then
      (658015776131236336687055937836408635392000000000:ℤ)
    else
      (if j.val < 72 then
      (10528252418099781386992895005382538166272000000000:ℤ)
    else
      (168452038689596502191886320086120610660352000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (156883186371621212169422134837248000000000:ℤ)
    else
      (2510130981945939394710754157395968000000000:ℤ))
    else
      (if j.val < 76 then
      (1049329532999280945660639515868497895751680000000000000:ℤ)
    else
      (if j.val < 77 then
      (16789272527988495130570232253895966332026880000000000000:ℤ)
    else
      (268628360447815922089123716062335461312430080000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (4298053767165054753425979456997367380998881280000000000000:ℤ)
    else
      (if j.val < 80 then
      (68768860274640876054815671311957878095982100480000000000000:ℤ)
    else
      (1100301764394254016877050740991326049535713607680000000000000:ℤ)))
    else
      (if j.val < 82 then
      (17604828230308064270032811855861216792571417722880000000000000:ℤ)
    else
      (if j.val < 83 then
      (281677251684929028320524989693779468681142683566080000000000000:ℤ)
    else
      (4197318131997123782642558063473991583006720000000000000:ℤ))))))))
def rowRow21 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (if j.val < 4 then
      (4096:ℤ)
    else
      (65536:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1048576:ℤ)
    else
      (16777216:ℤ))
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (if j.val < 9 then
      (4294967296:ℤ)
    else
      (68719476736:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ))
    else
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (1024:ℤ)
    else
      (if j.val < 17 then
      (16384:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 19 then
      (4194304:ℤ)
    else
      (if j.val < 20 then
      (42807066624000:ℤ)
    else
      (684913065984000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (10958609055744000:ℤ)
    else
      (175337744891904000:ℤ))
    else
      (if j.val < 24 then
      (2805403918270464000:ℤ)
    else
      (if j.val < 25 then
      (44886462692327424000:ℤ)
    else
      (718183403077238784000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (11490934449235820544000:ℤ)
    else
      (183854951187773128704000:ℤ))
    else
      (if j.val < 29 then
      (2941679219004370059264000:ℤ)
    else
      (if j.val < 30 then
      (47066867504069920948224000:ℤ)
    else
      (753069880065118735171584000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (171228266496000:ℤ)
    else
      (2739652263936000:ℤ))
    else
      (if j.val < 34 then
      (43834436222976000:ℤ)
    else
      (if j.val < 35 then
      (701350979567616000:ℤ)
    else
      (11221615673081856000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (1832444952951574757376000000:ℤ)
    else
      (if j.val < 38 then
      (29319119247225196118016000000:ℤ)
    else
      (469105907955603137888256000000:ℤ)))
    else
      (if j.val < 40 then
      (7505694527289650206212096000000:ℤ)
    else
      (if j.val < 41 then
      (120091112436634403299393536000000:ℤ)
    else
      (1921457798986150452790296576000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (30743324783778407244644745216000000:ℤ)
    else
      (491893196540454515914315923456000000:ℤ))
    else
      (if j.val < 45 then
      (7870291144647272254629054775296000000:ℤ)
    else
      (if j.val < 46 then
      (125924658314356356074064876404736000000:ℤ)
    else
      (2014794533029701697185038022475776000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (7329779811806299029504000000:ℤ)
    else
      (117276476988900784472064000000:ℤ))
    else
      (if j.val < 50 then
      (1876423631822412551553024000000:ℤ)
    else
      (if j.val < 51 then
      (30022778109158600824848384000000:ℤ)
    else
      (78441593185810606084711067418624000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (1255065490972969697355377078697984000000000:ℤ)
    else
      (20081047855567515157686033259167744000000000:ℤ))
    else
      (if j.val < 55 then
      (321296765689080242522976532146683904000000000:ℤ)
    else
      (if j.val < 56 then
      (5140748251025283880367624514346942464000000000:ℤ)
    else
      (82251972016404542085881992229551079424000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1316031552262472673374111875672817270784000000000:ℤ)
    else
      (if j.val < 59 then
      (21056504836199562773985790010765076332544000000000:ℤ)
    else
      (336904077379193004383772640172241221320704000000000:ℤ)))
    else
      (if j.val < 61 then
      (5390465238067088070140362242755859541131264000000000:ℤ)
    else
      (if j.val < 62 then
      (313766372743242424338844269674496000000000:ℤ)
    else
      (5020261963891878789421508314791936000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (80324191422270060630744133036670976000000000:ℤ)
    else
      (3357854505597699026114046450779193266405376000000000000:ℤ))
    else
      (if j.val < 66 then
      (53725672089563184417824743212467092262486016000000000000:ℤ)
    else
      (if j.val < 67 then
      (859610753433010950685195891399473476199776256000000000000:ℤ)
    else
      (13753772054928175210963134262391575619196420096000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (220060352878850803375410148198265209907142721536000000000000:ℤ)
    else
      (3520965646061612854006562371172243358514283544576000000000000:ℤ))
    else
      (if j.val < 71 then
      (56335450336985805664104997938755893736228536713216000000000000:ℤ)
    else
      (if j.val < 72 then
      (901367205391772890625679967020094299779656587411456000000000000:ℤ)
    else
      (14421875286268366250010879472321508796474505398583296000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (13431418022390796104456185803116773065621504000000000000:ℤ)
    else
      (214902688358252737671298972849868369049944064000000000000:ℤ))
    else
      (if j.val < 76 then
      (143739901534819283151963902240735662867987111423770624000000000000000:ℤ)
    else
      (if j.val < 77 then
      (2299838424557108530431422435851770605887793782780329984000000000000000:ℤ)
    else
      (36797414792913736486902758973628329694204700524485279744000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (588758636686619783790444143578053275107275208391764475904000000000000000:ℤ)
    else
      (if j.val < 80 then
      (9420138186985916540647106297248852401716403334268231614464000000000000000:ℤ)
    else
      (150722210991774664650353700755981638427462453348291705831424000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (2411555375868394634405659212095706214839399253572667293302784000000000000000:ℤ)
    else
      (if j.val < 83 then
      (38584886013894314150490547393531299437430388057162676692844544000000000000000:ℤ)
    else
      (574959606139277132607855608962942651471948445695082496000000000000000:ℤ))))))))
def rowRow22 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (1024:ℤ)
    else
      (if j.val < 17 then
      (16384:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 19 then
      (4194304:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (85614133248000:ℤ)
    else
      (1369826131968000:ℤ))
    else
      (if j.val < 34 then
      (21917218111488000:ℤ)
    else
      (if j.val < 35 then
      (350675489783808000:ℤ)
    else
      (5610807836540928000:ℤ))))
    else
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
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (1832444952951574757376000000:ℤ)
    else
      (29319119247225196118016000000:ℤ))
    else
      (if j.val < 50 then
      (469105907955603137888256000000:ℤ)
    else
      (if j.val < 51 then
      (7505694527289650206212096000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (39220796592905303042355533709312000000000:ℤ)
    else
      (627532745486484848677688539348992000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (10040523927783757578843016629583872000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (839463626399424756528511612694798316601344000000000000:ℤ)
    else
      (13431418022390796104456185803116773065621504000000000000:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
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
      (17967487691852410393995487780091957858498388927971328000000000000000:ℤ))))))))
def rowRow23 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (if j.val < 4 then
      (6144:ℤ)
    else
      (131072:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (2621440:ℤ)
    else
      (50331648:ℤ))
    else
      (if j.val < 8 then
      (939524096:ℤ)
    else
      (if j.val < 9 then
      (17179869184:ℤ)
    else
      (309237645312:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (5497558138880:ℤ)
    else
      (96757023244288:ℤ))
    else
      (if j.val < 13 then
      (1688849860263936:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (-342456532992000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-10958609055744000:ℤ)
    else
      (-263006617337856000:ℤ))
    else
      (if j.val < 24 then
      (-5610807836540928000:ℤ)
    else
      (if j.val < 25 then
      (-112216156730818560000:ℤ)
    else
      (-2154550209231716352000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-40218270572325371904000:ℤ)
    else
      (-735419804751092514816000:ℤ))
    else
      (if j.val < 29 then
      (-13237556485519665266688000:ℤ)
    else
      (if j.val < 30 then
      (-235334337520349604741120000:ℤ)
    else
      (-4141884340358153043443712000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (14659559623612598059008000000:ℤ)
    else
      (469105907955603137888256000000:ℤ)))
    else
      (if j.val < 40 then
      (11258541790934475309318144000000:ℤ)
    else
      (if j.val < 41 then
      (240182224873268806598787072000000:ℤ)
    else
      (4803644497465376131975741440000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (92229974351335221733934235648000000:ℤ)
    else
      (1721626187891590805700105732096000000:ℤ))
    else
      (if j.val < 45 then
      (31481164578589089018516219101184000000:ℤ)
    else
      (if j.val < 46 then
      (566660962414603602333291943821312000000:ℤ)
    else
      (10073972665148508485925190112378880000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-627532745486484848677688539348992000000000:ℤ)
    else
      (-20081047855567515157686033259167744000000000:ℤ))
    else
      (if j.val < 55 then
      (-481945148533620363784464798220025856000000000:ℤ)
    else
      (if j.val < 56 then
      (-10281496502050567760735249028693884928000000000:ℤ)
    else
      (-205629930041011355214704980573877698560000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-3948094656787418020122335627018451812352000000000:ℤ)
    else
      (if j.val < 59 then
      (-73697766926698469708950265037677767163904000000000:ℤ)
    else
      (-1347616309516772017535090560688964885282816000000000:ℤ)))
    else
      (if j.val < 61 then
      (-24257093571301896315631630092401367935090688000000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (26862836044781592208912371606233546131243008000000000000:ℤ)
    else
      (if j.val < 67 then
      (859610753433010950685195891399473476199776256000000000000:ℤ)
    else
      (20630658082392262816444701393587363428794630144000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (440120705757701606750820296396530419814285443072000000000000:ℤ)
    else
      (8802414115154032135016405927930608396285708861440000000000000:ℤ))
    else
      (if j.val < 71 then
      (169006351010957416992314993816267681208685610139648000000000000:ℤ)
    else
      (if j.val < 72 then
      (3154785218871205117189879884570330049228798055940096000000000000:ℤ)
    else
      (57687501145073465000043517889286035185898021594333184000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (-1149919212278554265215711217925885302943896891390164992000000000000000:ℤ)
    else
      (-36797414792913736486902758973628329694204700524485279744000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-883137955029929675685666215367079912660912812587646713856000000000000000:ℤ)
    else
      (if j.val < 80 then
      (-18840276373971833081294212594497704803432806668536463228928000000000000000:ℤ)
    else
      (-376805527479436661625884251889954096068656133370729264578560000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (-7234666127605183903216977636287118644518197760718001879908352000000000000000:ℤ)
    else
      (if j.val < 83 then
      (-135047101048630099526716915877359548031006358200069368424955904000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow24 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (if j.val < 4 then
      (6144:ℤ)
    else
      (131072:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (2621440:ℤ)
    else
      (50331648:ℤ))
    else
      (if j.val < 8 then
      (939524096:ℤ)
    else
      (if j.val < 9 then
      (17179869184:ℤ)
    else
      (309237645312:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (5497558138880:ℤ)
    else
      (96757023244288:ℤ))
    else
      (if j.val < 13 then
      (1688849860263936:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (32:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (1024:ℤ)
    else
      (if j.val < 17 then
      (24576:ℤ)
    else
      (524288:ℤ)))
    else
      (if j.val < 19 then
      (10485760:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (171228266496000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (5479304527872000:ℤ)
    else
      (131503308668928000:ℤ))
    else
      (if j.val < 24 then
      (2805403918270464000:ℤ)
    else
      (if j.val < 25 then
      (56108078365409280000:ℤ)
    else
      (1077275104615858176000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (20109135286162685952000:ℤ)
    else
      (367709902375546257408000:ℤ))
    else
      (if j.val < 29 then
      (6618778242759832633344000:ℤ)
    else
      (if j.val < 30 then
      (117667168760174802370560000:ℤ)
    else
      (2070942170179076521721856000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (684913065984000:ℤ))
    else
      (if j.val < 34 then
      (21917218111488000:ℤ)
    else
      (if j.val < 35 then
      (526013234675712000:ℤ)
    else
      (11221615673081856000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (3664889905903149514752000000:ℤ)
    else
      (117276476988900784472064000000:ℤ)))
    else
      (if j.val < 40 then
      (2814635447733618827329536000000:ℤ)
    else
      (if j.val < 41 then
      (60045556218317201649696768000000:ℤ)
    else
      (1200911124366344032993935360000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (23057493587833805433483558912000000:ℤ)
    else
      (430406546972897701425026433024000000:ℤ))
    else
      (if j.val < 45 then
      (7870291144647272254629054775296000000:ℤ)
    else
      (if j.val < 46 then
      (141665240603650900583322985955328000000:ℤ)
    else
      (2518493166287127121481297528094720000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (14659559623612598059008000000:ℤ))
    else
      (if j.val < 50 then
      (469105907955603137888256000000:ℤ)
    else
      (if j.val < 51 then
      (11258541790934475309318144000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (78441593185810606084711067418624000000000:ℤ)
    else
      (2510130981945939394710754157395968000000000:ℤ))
    else
      (if j.val < 55 then
      (60243143566702545473058099777503232000000000:ℤ)
    else
      (if j.val < 56 then
      (1285187062756320970091906128586735616000000000:ℤ)
    else
      (25703741255126419401838122571734712320000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (493511832098427252515291953377306476544000000000:ℤ)
    else
      (if j.val < 59 then
      (9212220865837308713618783129709720895488000000000:ℤ)
    else
      (168452038689596502191886320086120610660352000000000:ℤ)))
    else
      (if j.val < 61 then
      (3032136696412737039453953761550170991886336000000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (313766372743242424338844269674496000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (10040523927783757578843016629583872000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (1678927252798849513057023225389596633202688000000000000:ℤ)
    else
      (if j.val < 67 then
      (53725672089563184417824743212467092262486016000000000000:ℤ)
    else
      (1289416130149516426027793837099210214299664384000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (27507544109856350421926268524783151238392840192000000000000:ℤ)
    else
      (550150882197127008438525370495663024767856803840000000000000:ℤ))
    else
      (if j.val < 71 then
      (10562896938184838562019687113516730075542850633728000000000000:ℤ)
    else
      (if j.val < 72 then
      (197174076179450319824367492785645628076799878496256000000000000:ℤ)
    else
      (3605468821567091562502719868080377199118626349645824000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (6715709011195398052228092901558386532810752000000000000:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (35934975383704820787990975560183915716996777855942656000000000000000:ℤ)
    else
      (1149919212278554265215711217925885302943896891390164992000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (27598061094685302365177069230221247270653525393363959808000000000000000:ℤ)
    else
      (if j.val < 80 then
      (588758636686619783790444143578053275107275208391764475904000000000000000:ℤ)
    else
      (11775172733732395675808882871561065502145504167835289518080000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (226083316487661996975530551133972457641193680022437558747136000000000000000:ℤ)
    else
      (if j.val < 83 then
      (4220221907769690610209903621167485875968948693752167763279872000000000000000:ℤ)
    else
      (0:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK17L3D7
