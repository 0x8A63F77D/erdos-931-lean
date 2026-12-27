module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 19+3, integer slope 8: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 102→Col 5 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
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
      ⟨0,2,0,by decide⟩
    else
      (if i.val < 17 then
      ⟨2,2,0,by decide⟩
    else
      ⟨4,2,0,by decide⟩)))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      ⟨6,2,0,by decide⟩
    else
      (if i.val < 20 then
      ⟨8,2,0,by decide⟩
    else
      ⟨10,2,0,by decide⟩))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      ⟨12,2,0,by decide⟩
    else
      ⟨0,0,1,by decide⟩)
    else
      (if i.val < 24 then
      ⟨2,0,1,by decide⟩
    else
      ⟨4,0,1,by decide⟩)))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      ⟨6,0,1,by decide⟩
    else
      (if i.val < 27 then
      ⟨8,0,1,by decide⟩
    else
      ⟨10,0,1,by decide⟩))
    else
      (if i.val < 29 then
      ⟨12,0,1,by decide⟩
    else
      (if i.val < 30 then
      ⟨14,0,1,by decide⟩
    else
      ⟨16,0,1,by decide⟩)))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      ⟨18,0,1,by decide⟩
    else
      (if i.val < 33 then
      ⟨20,0,1,by decide⟩
    else
      ⟨22,0,1,by decide⟩))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      ⟨24,0,1,by decide⟩
    else
      ⟨26,0,1,by decide⟩)
    else
      (if i.val < 37 then
      ⟨0,2,1,by decide⟩
    else
      ⟨2,2,1,by decide⟩))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      ⟨4,2,1,by decide⟩
    else
      (if i.val < 40 then
      ⟨6,2,1,by decide⟩
    else
      ⟨8,2,1,by decide⟩))
    else
      (if i.val < 42 then
      ⟨10,2,1,by decide⟩
    else
      (if i.val < 43 then
      ⟨0,0,2,by decide⟩
    else
      ⟨2,0,2,by decide⟩)))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      ⟨4,0,2,by decide⟩
    else
      (if i.val < 46 then
      ⟨6,0,2,by decide⟩
    else
      ⟨8,0,2,by decide⟩))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      ⟨10,0,2,by decide⟩
    else
      ⟨12,0,2,by decide⟩)
    else
      (if i.val < 50 then
      ⟨14,0,2,by decide⟩
    else
      ⟨16,0,2,by decide⟩))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      ⟨18,0,2,by decide⟩
    else
      (if i.val < 53 then
      ⟨20,0,2,by decide⟩
    else
      ⟨22,0,2,by decide⟩))
    else
      (if i.val < 55 then
      ⟨24,0,2,by decide⟩
    else
      (if i.val < 56 then
      ⟨0,2,2,by decide⟩
    else
      ⟨2,2,2,by decide⟩)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      ⟨4,2,2,by decide⟩
    else
      (if i.val < 59 then
      ⟨6,2,2,by decide⟩
    else
      ⟨8,2,2,by decide⟩))
    else
      (if i.val < 61 then
      ⟨0,0,3,by decide⟩
    else
      (if i.val < 62 then
      ⟨2,0,3,by decide⟩
    else
      ⟨4,0,3,by decide⟩))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      ⟨6,0,3,by decide⟩
    else
      (if i.val < 65 then
      ⟨8,0,3,by decide⟩
    else
      ⟨10,0,3,by decide⟩))
    else
      (if i.val < 67 then
      ⟨12,0,3,by decide⟩
    else
      (if i.val < 68 then
      ⟨14,0,3,by decide⟩
    else
      ⟨16,0,3,by decide⟩)))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      ⟨18,0,3,by decide⟩
    else
      (if i.val < 71 then
      ⟨20,0,3,by decide⟩
    else
      ⟨22,0,3,by decide⟩))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      ⟨0,2,3,by decide⟩
    else
      ⟨2,2,3,by decide⟩)
    else
      (if i.val < 75 then
      ⟨4,2,3,by decide⟩
    else
      ⟨6,2,3,by decide⟩)))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      ⟨0,0,4,by decide⟩
    else
      (if i.val < 78 then
      ⟨2,0,4,by decide⟩
    else
      ⟨4,0,4,by decide⟩))
    else
      (if i.val < 80 then
      ⟨6,0,4,by decide⟩
    else
      (if i.val < 81 then
      ⟨8,0,4,by decide⟩
    else
      ⟨10,0,4,by decide⟩)))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      ⟨12,0,4,by decide⟩
    else
      (if i.val < 84 then
      ⟨14,0,4,by decide⟩
    else
      ⟨16,0,4,by decide⟩))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      ⟨18,0,4,by decide⟩
    else
      ⟨20,0,4,by decide⟩)
    else
      (if i.val < 88 then
      ⟨0,2,4,by decide⟩
    else
      ⟨2,2,4,by decide⟩))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      ⟨4,2,4,by decide⟩
    else
      (if i.val < 91 then
      ⟨0,0,5,by decide⟩
    else
      ⟨2,0,5,by decide⟩))
    else
      (if i.val < 93 then
      ⟨4,0,5,by decide⟩
    else
      (if i.val < 94 then
      ⟨6,0,5,by decide⟩
    else
      ⟨8,0,5,by decide⟩)))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      ⟨10,0,5,by decide⟩
    else
      (if i.val < 97 then
      ⟨12,0,5,by decide⟩
    else
      ⟨14,0,5,by decide⟩))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      ⟨16,0,5,by decide⟩
    else
      ⟨18,0,5,by decide⟩)
    else
      (if i.val < 101 then
      ⟨0,2,5,by decide⟩
    else
      ⟨2,2,5,by decide⟩)))))))
def rowRow0 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (8629904631398400:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (74475253947031554171139522560000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (642714338962059579217141703469454961147904000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (5546563450474839088626407077714387390918452662064748953600000000:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (47866313609597903878586025761767329219976573908248766557091640104714240000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow1 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (17259809262796800:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (223425761841094662513418567680000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (2570857355848238316868566813877819844591616000000:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (27732817252374195443132035388571936954592263310323744768000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow2 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (17259809262796800:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (297901015788126216684558090240000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (5141714711696476633737133627755639689183232000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (88745015207597425418022513243430198254695242593035983257600000000:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (1531722035507132924114752824376554535039250365063960529826932483350855680000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow3 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (4:ℤ)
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (-4314952315699200:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (-17259809262796800:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (18618813486757888542784880640000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (74475253947031554171139522560000:ℤ)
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
      (-80339292370257447402142712933681870143488000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-321357169481029789608570851734727480573952000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (346660215654677443039150442357149211932403291379046809600000000:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (1386640862618709772156601769428596847729613165516187238400000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (-1495822300299934496205813305055229038124267934632773954909113753272320000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (-5983289201199737984823253220220916152497071738531095819636455013089280000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow4 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (4:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (-8629904631398400:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (-34519618525593600:ℤ)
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
      (55856440460273665628354641920000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (223425761841094662513418567680000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-321357169481029789608570851734727480573952000000:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (-1285428677924119158434283406938909922295808000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (1733301078273387215195752211785746059662016456895234048000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (6933204313093548860783008847142984238648065827580936192000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow5 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (4:ℤ)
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (-8629904631398400:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (-34519618525593600:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (74475253947031554171139522560000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (297901015788126216684558090240000:ℤ)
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
      (-642714338962059579217141703469454961147904000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-2570857355848238316868566813877819844591616000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (5546563450474839088626407077714387390918452662064748953600000000:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (22186253801899356354505628310857549563673810648258995814400000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (-47866313609597903878586025761767329219976573908248766557091640104714240000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (-191465254438391615514344103047069316879906295632995066228366560418856960000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow6 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (4:ℤ)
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (-17259809262796800:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (74475253947031554171139522560000:ℤ)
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
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-321357169481029789608570851734727480573952000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (0:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (1386640862618709772156601769428596847729613165516187238400000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (-5983289201199737984823253220220916152497071738531095819636455013089280000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow7 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (262144:ℤ)
    else
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (268435456:ℤ)))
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (-9588782923776000:ℤ))
    else
      (if j.val < 24 then
      (-38355131695104000:ℤ)
    else
      (-153420526780416000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-613682107121664000:ℤ)
    else
      (if j.val < 27 then
      (-2454728428486656000:ℤ)
    else
      (-9818913713946624000:ℤ)))
    else
      (if j.val < 29 then
      (-39275654855786496000:ℤ)
    else
      (if j.val < 30 then
      (-157102619423145984000:ℤ)
    else
      (-628410477692583936000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-2513641910770335744000:ℤ)
    else
      (if j.val < 33 then
      (-10054567643081342976000:ℤ)
    else
      (-40218270572325371904000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-160873082289301487616000:ℤ)
    else
      (-643492329157205950464000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (91944757959298215026098176000000:ℤ)
    else
      (367779031837192860104392704000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1471116127348771440417570816000000:ℤ)
    else
      (if j.val < 46 then
      (5884464509395085761670283264000000:ℤ)
    else
      (23537858037580343046681133056000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (94151432150321372186724532224000000:ℤ)
    else
      (376605728601285488746898128896000000:ℤ))
    else
      (if j.val < 50 then
      (1506422914405141954987592515584000000:ℤ)
    else
      (6025691657620567819950370062336000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (24102766630482271279801480249344000000:ℤ)
    else
      (if j.val < 53 then
      (96411066521929085119205920997376000000:ℤ)
    else
      (385644266087716340476823683989504000000:ℤ)))
    else
      (if j.val < 55 then
      (1542577064350865361907294735958016000000:ℤ)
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
      (-881638325050836185483047604210500632576000000000:ℤ)
    else
      (if j.val < 62 then
      (-3526553300203344741932190416842002530304000000000:ℤ)
    else
      (-14106213200813378967728761667368010121216000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-56424852803253515870915046669472040484864000000000:ℤ)
    else
      (if j.val < 65 then
      (-225699411213014063483660186677888161939456000000000:ℤ)
    else
      (-902797644852056253934640746711552647757824000000000:ℤ)))
    else
      (if j.val < 67 then
      (-3611190579408225015738562986846210591031296000000000:ℤ)
    else
      (if j.val < 68 then
      (-14444762317632900062954251947384842364125184000000000:ℤ)
    else
      (-57779049270531600251817007789539369456500736000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-231116197082126401007268031158157477826002944000000000:ℤ)
    else
      (if j.val < 71 then
      (-924464788328505604029072124632629911304011776000000000:ℤ)
    else
      (-3697859153314022416116288498530519645216047104000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (8453838516193932462469756253184556303792794790526976000000000000:ℤ)
    else
      (if j.val < 78 then
      (33815354064775729849879025012738225215171179162107904000000000000:ℤ)
    else
      (135261416259102919399516100050952900860684716648431616000000000000:ℤ)))
    else
      (if j.val < 80 then
      (541045665036411677598064400203811603442738866593726464000000000000:ℤ)
    else
      (if j.val < 81 then
      (2164182660145646710392257600815246413770955466374905856000000000000:ℤ)
    else
      (8656730640582586841569030403260985655083821865499623424000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (34626922562330347366276121613043942620335287461998493696000000000000:ℤ)
    else
      (if j.val < 84 then
      (138507690249321389465104486452175770481341149847993974784000000000000:ℤ)
    else
      (554030760997285557860417945808703081925364599391975899136000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (2216123043989142231441671783234812327701458397567903596544000000000000:ℤ)
    else
      (8864492175956568925766687132939249310805833590271614386176000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (-81062022404440217240911828755385068705611566509591638397079781376000000000000000:ℤ)
    else
      (-324248089617760868963647315021540274822446266038366553588319125504000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (-1296992358471043475854589260086161099289785064153466214353276502016000000000000000:ℤ)
    else
      (if j.val < 94 then
      (-5187969433884173903418357040344644397159140256613864857413106008064000000000000000:ℤ)
    else
      (-20751877735536695613673428161378577588636561026455459429652424032256000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-83007510942146782454693712645514310354546244105821837718609696129024000000000000000:ℤ)
    else
      (if j.val < 97 then
      (-332030043768587129818774850582057241418184976423287350874438784516096000000000000000:ℤ)
    else
      (-1328120175074348519275099402328228965672739905693149403497755138064384000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-5312480700297394077100397609312915862690959622772597613991020552257536000000000000000:ℤ)
    else
      (-21249922801189576308401590437251663450763838491090390455964082209030144000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow8 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (4:ℤ)
    else
      (16:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (64:ℤ)
    else
      (if j.val < 27 then
      (256:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 29 then
      (4096:ℤ)
    else
      (if j.val < 30 then
      (16384:ℤ)
    else
      (65536:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (262144:ℤ)
    else
      (if j.val < 33 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (16777216:ℤ)
    else
      (67108864:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (-19177565847552000:ℤ)
    else
      (-76710263390208000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (-306841053560832000:ℤ)
    else
      (if j.val < 46 then
      (-1227364214243328000:ℤ)
    else
      (-4909456856973312000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-19637827427893248000:ℤ)
    else
      (-78551309711572992000:ℤ))
    else
      (if j.val < 50 then
      (-314205238846291968000:ℤ)
    else
      (-1256820955385167872000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (-5027283821540671488000:ℤ)
    else
      (if j.val < 53 then
      (-20109135286162685952000:ℤ)
    else
      (-80436541144650743808000:ℤ)))
    else
      (if j.val < 55 then
      (-321746164578602975232000:ℤ)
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
      (275834273877894645078294528000000:ℤ)
    else
      (if j.val < 62 then
      (1103337095511578580313178112000000:ℤ)
    else
      (4413348382046314321252712448000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (17653393528185257285010849792000000:ℤ)
    else
      (if j.val < 65 then
      (70613574112741029140043399168000000:ℤ)
    else
      (282454296450964116560173596672000000:ℤ)))
    else
      (if j.val < 67 then
      (1129817185803856466240694386688000000:ℤ)
    else
      (if j.val < 68 then
      (4519268743215425864962777546752000000:ℤ)
    else
      (18077074972861703459851110187008000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (72308299891446813839404440748032000000:ℤ)
    else
      (if j.val < 71 then
      (289233199565787255357617762992128000000:ℤ)
    else
      (1156932798263149021430471051968512000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-3526553300203344741932190416842002530304000000000:ℤ)
    else
      (if j.val < 78 then
      (-14106213200813378967728761667368010121216000000000:ℤ)
    else
      (-56424852803253515870915046669472040484864000000000:ℤ)))
    else
      (if j.val < 80 then
      (-225699411213014063483660186677888161939456000000000:ℤ)
    else
      (if j.val < 81 then
      (-902797644852056253934640746711552647757824000000000:ℤ)
    else
      (-3611190579408225015738562986846210591031296000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (-14444762317632900062954251947384842364125184000000000:ℤ)
    else
      (if j.val < 84 then
      (-57779049270531600251817007789539369456500736000000000:ℤ)
    else
      (-231116197082126401007268031158157477826002944000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (-924464788328505604029072124632629911304011776000000000:ℤ)
    else
      (-3697859153314022416116288498530519645216047104000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (42269192580969662312348781265922781518963973952634880000000000000:ℤ)
    else
      (169076770323878649249395125063691126075855895810539520000000000000:ℤ)))
    else
      (if j.val < 93 then
      (676307081295514596997580500254764504303423583242158080000000000000:ℤ)
    else
      (if j.val < 94 then
      (2705228325182058387990322001019058017213694332968632320000000000000:ℤ)
    else
      (10820913300728233551961288004076232068854777331874529280000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (43283653202912934207845152016304928275419109327498117120000000000000:ℤ)
    else
      (if j.val < 97 then
      (173134612811651736831380608065219713101676437309992468480000000000000:ℤ)
    else
      (692538451246606947325522432260878852406705749239969873920000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (2770153804986427789302089729043515409626822996959879495680000000000000:ℤ)
    else
      (11080615219945711157208358916174061638507291987839517982720000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow9 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (262144:ℤ)
    else
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (268435456:ℤ)))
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (-19177565847552000:ℤ))
    else
      (if j.val < 24 then
      (-76710263390208000:ℤ)
    else
      (-306841053560832000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-1227364214243328000:ℤ)
    else
      (if j.val < 27 then
      (-4909456856973312000:ℤ)
    else
      (-19637827427893248000:ℤ)))
    else
      (if j.val < 29 then
      (-78551309711572992000:ℤ)
    else
      (if j.val < 30 then
      (-314205238846291968000:ℤ)
    else
      (-1256820955385167872000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-5027283821540671488000:ℤ)
    else
      (if j.val < 33 then
      (-20109135286162685952000:ℤ)
    else
      (-80436541144650743808000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-321746164578602975232000:ℤ)
    else
      (-1286984658314411900928000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (367779031837192860104392704000000:ℤ)
    else
      (1471116127348771440417570816000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (5884464509395085761670283264000000:ℤ)
    else
      (if j.val < 46 then
      (23537858037580343046681133056000000:ℤ)
    else
      (94151432150321372186724532224000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (376605728601285488746898128896000000:ℤ)
    else
      (1506422914405141954987592515584000000:ℤ))
    else
      (if j.val < 50 then
      (6025691657620567819950370062336000000:ℤ)
    else
      (24102766630482271279801480249344000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (96411066521929085119205920997376000000:ℤ)
    else
      (if j.val < 53 then
      (385644266087716340476823683989504000000:ℤ)
    else
      (1542577064350865361907294735958016000000:ℤ)))
    else
      (if j.val < 55 then
      (6170308257403461447629178943832064000000:ℤ)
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
      (-7053106600406689483864380833684005060608000000000:ℤ)
    else
      (if j.val < 62 then
      (-28212426401626757935457523334736020242432000000000:ℤ)
    else
      (-112849705606507031741830093338944080969728000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-451398822426028126967320373355776323878912000000000:ℤ)
    else
      (if j.val < 65 then
      (-1805595289704112507869281493423105295515648000000000:ℤ)
    else
      (-7222381158816450031477125973692421182062592000000000:ℤ)))
    else
      (if j.val < 67 then
      (-28889524635265800125908503894769684728250368000000000:ℤ)
    else
      (if j.val < 68 then
      (-115558098541063200503634015579078738913001472000000000:ℤ)
    else
      (-462232394164252802014536062316314955652005888000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-1848929576657011208058144249265259822608023552000000000:ℤ)
    else
      (if j.val < 71 then
      (-7395718306628044832232576997061039290432094208000000000:ℤ)
    else
      (-29582873226512179328930307988244157161728376832000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (135261416259102919399516100050952900860684716648431616000000000000:ℤ)
    else
      (if j.val < 78 then
      (541045665036411677598064400203811603442738866593726464000000000000:ℤ)
    else
      (2164182660145646710392257600815246413770955466374905856000000000000:ℤ)))
    else
      (if j.val < 80 then
      (8656730640582586841569030403260985655083821865499623424000000000000:ℤ)
    else
      (if j.val < 81 then
      (34626922562330347366276121613043942620335287461998493696000000000000:ℤ)
    else
      (138507690249321389465104486452175770481341149847993974784000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (554030760997285557860417945808703081925364599391975899136000000000000:ℤ)
    else
      (if j.val < 84 then
      (2216123043989142231441671783234812327701458397567903596544000000000000:ℤ)
    else
      (8864492175956568925766687132939249310805833590271614386176000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (35457968703826275703066748531756997243223334361086457544704000000000000:ℤ)
    else
      (141831874815305102812266994127027988972893337444345830178816000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (-2593984716942086951709178520172322198579570128306932428706553004032000000000000000:ℤ)
    else
      (-10375938867768347806836714080689288794318280513227729714826212016128000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (-41503755471073391227346856322757155177273122052910918859304848064512000000000000000:ℤ)
    else
      (if j.val < 94 then
      (-166015021884293564909387425291028620709092488211643675437219392258048000000000000000:ℤ)
    else
      (-664060087537174259637549701164114482836369952846574701748877569032192000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-2656240350148697038550198804656457931345479811386298806995510276128768000000000000000:ℤ)
    else
      (if j.val < 97 then
      (-10624961400594788154200795218625831725381919245545195227982041104515072000000000000000:ℤ)
    else
      (-42499845602379152616803180874503326901527676982180780911928164418060288000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-169999382409516610467212723498013307606110707928723123647712657672241152000000000000000:ℤ)
    else
      (-679997529638066441868850893992053230424442831714892494590850630688964608000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow10 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (262144:ℤ)
    else
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (268435456:ℤ)))
    else
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (16:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (256:ℤ)
    else
      (if j.val < 20 then
      (1024:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (16384:ℤ)
    else
      (4794391461888000:ℤ))
    else
      (if j.val < 24 then
      (19177565847552000:ℤ)
    else
      (76710263390208000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (306841053560832000:ℤ)
    else
      (if j.val < 27 then
      (1227364214243328000:ℤ)
    else
      (4909456856973312000:ℤ)))
    else
      (if j.val < 29 then
      (19637827427893248000:ℤ)
    else
      (if j.val < 30 then
      (78551309711572992000:ℤ)
    else
      (314205238846291968000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (1256820955385167872000:ℤ)
    else
      (if j.val < 33 then
      (5027283821540671488000:ℤ)
    else
      (20109135286162685952000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (80436541144650743808000:ℤ)
    else
      (321746164578602975232000:ℤ))
    else
      (if j.val < 37 then
      (19177565847552000:ℤ)
    else
      (76710263390208000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (306841053560832000:ℤ)
    else
      (if j.val < 40 then
      (1227364214243328000:ℤ)
    else
      (4909456856973312000:ℤ)))
    else
      (if j.val < 42 then
      (19637827427893248000:ℤ)
    else
      (if j.val < 43 then
      (22986189489824553756524544000000:ℤ)
    else
      (91944757959298215026098176000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (367779031837192860104392704000000:ℤ)
    else
      (if j.val < 46 then
      (1471116127348771440417570816000000:ℤ)
    else
      (5884464509395085761670283264000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (23537858037580343046681133056000000:ℤ)
    else
      (94151432150321372186724532224000000:ℤ))
    else
      (if j.val < 50 then
      (376605728601285488746898128896000000:ℤ)
    else
      (1506422914405141954987592515584000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (6025691657620567819950370062336000000:ℤ)
    else
      (if j.val < 53 then
      (24102766630482271279801480249344000000:ℤ)
    else
      (96411066521929085119205920997376000000:ℤ)))
    else
      (if j.val < 55 then
      (385644266087716340476823683989504000000:ℤ)
    else
      (if j.val < 56 then
      (91944757959298215026098176000000:ℤ)
    else
      (367779031837192860104392704000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1471116127348771440417570816000000:ℤ)
    else
      (if j.val < 59 then
      (5884464509395085761670283264000000:ℤ)
    else
      (23537858037580343046681133056000000:ℤ)))
    else
      (if j.val < 61 then
      (110204790631354523185380950526312579072000000000:ℤ)
    else
      (if j.val < 62 then
      (440819162525418092741523802105250316288000000000:ℤ)
    else
      (1763276650101672370966095208421001265152000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (7053106600406689483864380833684005060608000000000:ℤ)
    else
      (if j.val < 65 then
      (28212426401626757935457523334736020242432000000000:ℤ)
    else
      (112849705606507031741830093338944080969728000000000:ℤ)))
    else
      (if j.val < 67 then
      (451398822426028126967320373355776323878912000000000:ℤ)
    else
      (if j.val < 68 then
      (1805595289704112507869281493423105295515648000000000:ℤ)
    else
      (7222381158816450031477125973692421182062592000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (28889524635265800125908503894769684728250368000000000:ℤ)
    else
      (if j.val < 71 then
      (115558098541063200503634015579078738913001472000000000:ℤ)
    else
      (462232394164252802014536062316314955652005888000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (440819162525418092741523802105250316288000000000:ℤ)
    else
      (1763276650101672370966095208421001265152000000000:ℤ))
    else
      (if j.val < 75 then
      (7053106600406689483864380833684005060608000000000:ℤ)
    else
      (28212426401626757935457523334736020242432000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (528364907262120778904359765824034768987049674407936000000000000:ℤ)
    else
      (if j.val < 78 then
      (2113459629048483115617439063296139075948198697631744000000000000:ℤ)
    else
      (8453838516193932462469756253184556303792794790526976000000000000:ℤ)))
    else
      (if j.val < 80 then
      (33815354064775729849879025012738225215171179162107904000000000000:ℤ)
    else
      (if j.val < 81 then
      (135261416259102919399516100050952900860684716648431616000000000000:ℤ)
    else
      (541045665036411677598064400203811603442738866593726464000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (2164182660145646710392257600815246413770955466374905856000000000000:ℤ)
    else
      (if j.val < 84 then
      (8656730640582586841569030403260985655083821865499623424000000000000:ℤ)
    else
      (34626922562330347366276121613043942620335287461998493696000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (138507690249321389465104486452175770481341149847993974784000000000000:ℤ)
    else
      (554030760997285557860417945808703081925364599391975899136000000000000:ℤ))
    else
      (if j.val < 88 then
      (2113459629048483115617439063296139075948198697631744000000000000:ℤ)
    else
      (8453838516193932462469756253184556303792794790526976000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (33815354064775729849879025012738225215171179162107904000000000000:ℤ)
    else
      (if j.val < 91 then
      (2533188200138756788778494648605783397050361453424738699908743168000000000000000:ℤ)
    else
      (10132752800555027155113978594423133588201445813698954799634972672000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (40531011202220108620455914377692534352805783254795819198539890688000000000000000:ℤ)
    else
      (if j.val < 94 then
      (162124044808880434481823657510770137411223133019183276794159562752000000000000000:ℤ)
    else
      (648496179235521737927294630043080549644892532076733107176638251008000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (2593984716942086951709178520172322198579570128306932428706553004032000000000000000:ℤ)
    else
      (if j.val < 97 then
      (10375938867768347806836714080689288794318280513227729714826212016128000000000000000:ℤ)
    else
      (41503755471073391227346856322757155177273122052910918859304848064512000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (166015021884293564909387425291028620709092488211643675437219392258048000000000000000:ℤ)
    else
      (664060087537174259637549701164114482836369952846574701748877569032192000000000000000:ℤ))
    else
      (if j.val < 101 then
      (10132752800555027155113978594423133588201445813698954799634972672000000000000000:ℤ)
    else
      (40531011202220108620455914377692534352805783254795819198539890688000000000000000:ℤ))))))))
def rowRow11 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (4:ℤ)
    else
      (16:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (64:ℤ)
    else
      (if j.val < 27 then
      (256:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 29 then
      (4096:ℤ)
    else
      (if j.val < 30 then
      (16384:ℤ)
    else
      (65536:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (262144:ℤ)
    else
      (if j.val < 33 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (16777216:ℤ)
    else
      (67108864:ℤ))
    else
      (if j.val < 37 then
      (4:ℤ)
    else
      (16:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (64:ℤ)
    else
      (if j.val < 40 then
      (256:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 42 then
      (4096:ℤ)
    else
      (if j.val < 43 then
      (9588782923776000:ℤ)
    else
      (38355131695104000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (153420526780416000:ℤ)
    else
      (if j.val < 46 then
      (613682107121664000:ℤ)
    else
      (2454728428486656000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (9818913713946624000:ℤ)
    else
      (39275654855786496000:ℤ))
    else
      (if j.val < 50 then
      (157102619423145984000:ℤ)
    else
      (628410477692583936000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (2513641910770335744000:ℤ)
    else
      (if j.val < 53 then
      (10054567643081342976000:ℤ)
    else
      (40218270572325371904000:ℤ)))
    else
      (if j.val < 55 then
      (160873082289301487616000:ℤ)
    else
      (if j.val < 56 then
      (38355131695104000:ℤ)
    else
      (153420526780416000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (613682107121664000:ℤ)
    else
      (if j.val < 59 then
      (2454728428486656000:ℤ)
    else
      (9818913713946624000:ℤ)))
    else
      (if j.val < 61 then
      (68958568469473661269573632000000:ℤ)
    else
      (if j.val < 62 then
      (275834273877894645078294528000000:ℤ)
    else
      (1103337095511578580313178112000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (4413348382046314321252712448000000:ℤ)
    else
      (if j.val < 65 then
      (17653393528185257285010849792000000:ℤ)
    else
      (70613574112741029140043399168000000:ℤ)))
    else
      (if j.val < 67 then
      (282454296450964116560173596672000000:ℤ)
    else
      (if j.val < 68 then
      (1129817185803856466240694386688000000:ℤ)
    else
      (4519268743215425864962777546752000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (18077074972861703459851110187008000000:ℤ)
    else
      (if j.val < 71 then
      (72308299891446813839404440748032000000:ℤ)
    else
      (289233199565787255357617762992128000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (275834273877894645078294528000000:ℤ)
    else
      (1103337095511578580313178112000000:ℤ))
    else
      (if j.val < 75 then
      (4413348382046314321252712448000000:ℤ)
    else
      (17653393528185257285010849792000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (440819162525418092741523802105250316288000000000:ℤ)
    else
      (if j.val < 78 then
      (1763276650101672370966095208421001265152000000000:ℤ)
    else
      (7053106600406689483864380833684005060608000000000:ℤ)))
    else
      (if j.val < 80 then
      (28212426401626757935457523334736020242432000000000:ℤ)
    else
      (if j.val < 81 then
      (112849705606507031741830093338944080969728000000000:ℤ)
    else
      (451398822426028126967320373355776323878912000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1805595289704112507869281493423105295515648000000000:ℤ)
    else
      (if j.val < 84 then
      (7222381158816450031477125973692421182062592000000000:ℤ)
    else
      (28889524635265800125908503894769684728250368000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (115558098541063200503634015579078738913001472000000000:ℤ)
    else
      (462232394164252802014536062316314955652005888000000000:ℤ))
    else
      (if j.val < 88 then
      (1763276650101672370966095208421001265152000000000:ℤ)
    else
      (7053106600406689483864380833684005060608000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (28212426401626757935457523334736020242432000000000:ℤ)
    else
      (if j.val < 91 then
      (2641824536310603894521798829120173844935248372039680000000000000:ℤ)
    else
      (10567298145242415578087195316480695379740993488158720000000000000:ℤ)))
    else
      (if j.val < 93 then
      (42269192580969662312348781265922781518963973952634880000000000000:ℤ)
    else
      (if j.val < 94 then
      (169076770323878649249395125063691126075855895810539520000000000000:ℤ)
    else
      (676307081295514596997580500254764504303423583242158080000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (2705228325182058387990322001019058017213694332968632320000000000000:ℤ)
    else
      (if j.val < 97 then
      (10820913300728233551961288004076232068854777331874529280000000000000:ℤ)
    else
      (43283653202912934207845152016304928275419109327498117120000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (173134612811651736831380608065219713101676437309992468480000000000000:ℤ)
    else
      (692538451246606947325522432260878852406705749239969873920000000000000:ℤ))
    else
      (if j.val < 101 then
      (10567298145242415578087195316480695379740993488158720000000000000:ℤ)
    else
      (42269192580969662312348781265922781518963973952634880000000000000:ℤ))))))))
def rowRow12 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (262144:ℤ)
    else
      (if j.val < 11 then
      (1048576:ℤ)
    else
      (4194304:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (67108864:ℤ)
    else
      (268435456:ℤ)))
    else
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (16:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (256:ℤ)
    else
      (if j.val < 20 then
      (1024:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (16384:ℤ)
    else
      (9588782923776000:ℤ))
    else
      (if j.val < 24 then
      (38355131695104000:ℤ)
    else
      (153420526780416000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (613682107121664000:ℤ)
    else
      (if j.val < 27 then
      (2454728428486656000:ℤ)
    else
      (9818913713946624000:ℤ)))
    else
      (if j.val < 29 then
      (39275654855786496000:ℤ)
    else
      (if j.val < 30 then
      (157102619423145984000:ℤ)
    else
      (628410477692583936000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (2513641910770335744000:ℤ)
    else
      (if j.val < 33 then
      (10054567643081342976000:ℤ)
    else
      (40218270572325371904000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (160873082289301487616000:ℤ)
    else
      (643492329157205950464000:ℤ))
    else
      (if j.val < 37 then
      (38355131695104000:ℤ)
    else
      (153420526780416000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (613682107121664000:ℤ)
    else
      (if j.val < 40 then
      (2454728428486656000:ℤ)
    else
      (9818913713946624000:ℤ)))
    else
      (if j.val < 42 then
      (39275654855786496000:ℤ)
    else
      (if j.val < 43 then
      (91944757959298215026098176000000:ℤ)
    else
      (367779031837192860104392704000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1471116127348771440417570816000000:ℤ)
    else
      (if j.val < 46 then
      (5884464509395085761670283264000000:ℤ)
    else
      (23537858037580343046681133056000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (94151432150321372186724532224000000:ℤ)
    else
      (376605728601285488746898128896000000:ℤ))
    else
      (if j.val < 50 then
      (1506422914405141954987592515584000000:ℤ)
    else
      (6025691657620567819950370062336000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (24102766630482271279801480249344000000:ℤ)
    else
      (if j.val < 53 then
      (96411066521929085119205920997376000000:ℤ)
    else
      (385644266087716340476823683989504000000:ℤ)))
    else
      (if j.val < 55 then
      (1542577064350865361907294735958016000000:ℤ)
    else
      (if j.val < 56 then
      (367779031837192860104392704000000:ℤ)
    else
      (1471116127348771440417570816000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (5884464509395085761670283264000000:ℤ)
    else
      (if j.val < 59 then
      (23537858037580343046681133056000000:ℤ)
    else
      (94151432150321372186724532224000000:ℤ)))
    else
      (if j.val < 61 then
      (881638325050836185483047604210500632576000000000:ℤ)
    else
      (if j.val < 62 then
      (3526553300203344741932190416842002530304000000000:ℤ)
    else
      (14106213200813378967728761667368010121216000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (56424852803253515870915046669472040484864000000000:ℤ)
    else
      (if j.val < 65 then
      (225699411213014063483660186677888161939456000000000:ℤ)
    else
      (902797644852056253934640746711552647757824000000000:ℤ)))
    else
      (if j.val < 67 then
      (3611190579408225015738562986846210591031296000000000:ℤ)
    else
      (if j.val < 68 then
      (14444762317632900062954251947384842364125184000000000:ℤ)
    else
      (57779049270531600251817007789539369456500736000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (231116197082126401007268031158157477826002944000000000:ℤ)
    else
      (if j.val < 71 then
      (924464788328505604029072124632629911304011776000000000:ℤ)
    else
      (3697859153314022416116288498530519645216047104000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (3526553300203344741932190416842002530304000000000:ℤ)
    else
      (14106213200813378967728761667368010121216000000000:ℤ))
    else
      (if j.val < 75 then
      (56424852803253515870915046669472040484864000000000:ℤ)
    else
      (225699411213014063483660186677888161939456000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (8453838516193932462469756253184556303792794790526976000000000000:ℤ)
    else
      (if j.val < 78 then
      (33815354064775729849879025012738225215171179162107904000000000000:ℤ)
    else
      (135261416259102919399516100050952900860684716648431616000000000000:ℤ)))
    else
      (if j.val < 80 then
      (541045665036411677598064400203811603442738866593726464000000000000:ℤ)
    else
      (if j.val < 81 then
      (2164182660145646710392257600815246413770955466374905856000000000000:ℤ)
    else
      (8656730640582586841569030403260985655083821865499623424000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (34626922562330347366276121613043942620335287461998493696000000000000:ℤ)
    else
      (if j.val < 84 then
      (138507690249321389465104486452175770481341149847993974784000000000000:ℤ)
    else
      (554030760997285557860417945808703081925364599391975899136000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (2216123043989142231441671783234812327701458397567903596544000000000000:ℤ)
    else
      (8864492175956568925766687132939249310805833590271614386176000000000000:ℤ))
    else
      (if j.val < 88 then
      (33815354064775729849879025012738225215171179162107904000000000000:ℤ)
    else
      (135261416259102919399516100050952900860684716648431616000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (541045665036411677598064400203811603442738866593726464000000000000:ℤ)
    else
      (if j.val < 91 then
      (81062022404440217240911828755385068705611566509591638397079781376000000000000000:ℤ)
    else
      (324248089617760868963647315021540274822446266038366553588319125504000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (1296992358471043475854589260086161099289785064153466214353276502016000000000000000:ℤ)
    else
      (if j.val < 94 then
      (5187969433884173903418357040344644397159140256613864857413106008064000000000000000:ℤ)
    else
      (20751877735536695613673428161378577588636561026455459429652424032256000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (83007510942146782454693712645514310354546244105821837718609696129024000000000000000:ℤ)
    else
      (if j.val < 97 then
      (332030043768587129818774850582057241418184976423287350874438784516096000000000000000:ℤ)
    else
      (1328120175074348519275099402328228965672739905693149403497755138064384000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (5312480700297394077100397609312915862690959622772597613991020552257536000000000000000:ℤ)
    else
      (21249922801189576308401590437251663450763838491090390455964082209030144000000000000000:ℤ))
    else
      (if j.val < 101 then
      (324248089617760868963647315021540274822446266038366553588319125504000000000000000:ℤ)
    else
      (1296992358471043475854589260086161099289785064153466214353276502016000000000000000:ℤ))))))))
def rowRow13 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (4:ℤ)
    else
      (if j.val < 17 then
      (16:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (256:ℤ)
    else
      (if j.val < 20 then
      (1024:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (16384:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (19177565847552000:ℤ)
    else
      (76710263390208000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (306841053560832000:ℤ)
    else
      (if j.val < 40 then
      (1227364214243328000:ℤ)
    else
      (4909456856973312000:ℤ)))
    else
      (if j.val < 42 then
      (19637827427893248000:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (91944757959298215026098176000000:ℤ)
    else
      (367779031837192860104392704000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1471116127348771440417570816000000:ℤ)
    else
      (if j.val < 59 then
      (5884464509395085761670283264000000:ℤ)
    else
      (23537858037580343046681133056000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (440819162525418092741523802105250316288000000000:ℤ)
    else
      (1763276650101672370966095208421001265152000000000:ℤ))
    else
      (if j.val < 75 then
      (7053106600406689483864380833684005060608000000000:ℤ)
    else
      (28212426401626757935457523334736020242432000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (0:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (2113459629048483115617439063296139075948198697631744000000000000:ℤ)
    else
      (8453838516193932462469756253184556303792794790526976000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (33815354064775729849879025012738225215171179162107904000000000000:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (10132752800555027155113978594423133588201445813698954799634972672000000000000000:ℤ)
    else
      (40531011202220108620455914377692534352805783254795819198539890688000000000000000:ℤ))))))))
def rowRow14 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (2359296:ℤ)
    else
      (if j.val < 11 then
      (10485760:ℤ)
    else
      (46137344:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (201326592:ℤ)
    else
      (if j.val < 14 then
      (872415232:ℤ)
    else
      (3758096384:ℤ)))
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (-38355131695104000:ℤ)
    else
      (-306841053560832000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-1841046321364992000:ℤ)
    else
      (if j.val < 27 then
      (-9818913713946624000:ℤ)
    else
      (-49094568569733120000:ℤ)))
    else
      (if j.val < 29 then
      (-235653929134718976000:ℤ)
    else
      (if j.val < 30 then
      (-1099718335962021888000:ℤ)
    else
      (-5027283821540671488000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-22622777196933021696000:ℤ)
    else
      (if j.val < 33 then
      (-100545676430813429760000:ℤ)
    else
      (-442400976295579090944000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-1930476987471617851392000:ℤ)
    else
      (-8365400279043677356032000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (367779031837192860104392704000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (2942232254697542880835141632000000:ℤ)
    else
      (if j.val < 46 then
      (17653393528185257285010849792000000:ℤ)
    else
      (94151432150321372186724532224000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (470757160751606860933622661120000000:ℤ)
    else
      (2259634371607712932481388773376000000:ℤ))
    else
      (if j.val < 50 then
      (10544960400835993684913147609088000000:ℤ)
    else
      (48205533260964542559602960498688000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (216924899674340441518213322244096000000:ℤ)
    else
      (if j.val < 53 then
      (964110665219290851192059209973760000000:ℤ)
    else
      (4242086926964879745245060523884544000000:ℤ)))
    else
      (if j.val < 55 then
      (18510924772210384342887536831496192000000:ℤ)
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
      (-3526553300203344741932190416842002530304000000000:ℤ)
    else
      (-28212426401626757935457523334736020242432000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-169274558409760547612745140008416121454592000000000:ℤ)
    else
      (if j.val < 65 then
      (-902797644852056253934640746711552647757824000000000:ℤ)
    else
      (-4513988224260281269673203733557763238789120000000000:ℤ)))
    else
      (if j.val < 67 then
      (-21667143476449350094431377921077263546187776000000000:ℤ)
    else
      (if j.val < 68 then
      (-101113336223430300440679763631693896548876288000000000:ℤ)
    else
      (-462232394164252802014536062316314955652005888000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-2080045773739137609065412280423417300434026496000000000:ℤ)
    else
      (if j.val < 71 then
      (-9244647883285056040290721246326299113040117760000000000:ℤ)
    else
      (-40676450686454246577279173483835716097376518144000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (0:ℤ)
    else
      (if j.val < 78 then
      (33815354064775729849879025012738225215171179162107904000000000000:ℤ)
    else
      (270522832518205838799032200101905801721369433296863232000000000000:ℤ)))
    else
      (if j.val < 80 then
      (1623136995109235032794193200611434810328216599781179392000000000000:ℤ)
    else
      (if j.val < 81 then
      (8656730640582586841569030403260985655083821865499623424000000000000:ℤ)
    else
      (43283653202912934207845152016304928275419109327498117120000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (207761535373982084197656729678263655722011724771990962176000000000000:ℤ)
    else
      (if j.val < 84 then
      (969553831745249726255731405165230393369388048935957823488000000000000:ℤ)
    else
      (4432246087978284462883343566469624655402916795135807193088000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (19945107395902280082975046049113310949313125578111132368896000000000000:ℤ)
    else
      (88644921759565689257666871329392493108058335902716143861760000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (-324248089617760868963647315021540274822446266038366553588319125504000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (-2593984716942086951709178520172322198579570128306932428706553004032000000000000000:ℤ)
    else
      (if j.val < 94 then
      (-15563908301652521710255071121033933191477420769841594572239318024192000000000000000:ℤ)
    else
      (-83007510942146782454693712645514310354546244105821837718609696129024000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-415037554710733912273468563227571551772731220529109188593048480645120000000000000000:ℤ)
    else
      (if j.val < 97 then
      (-1992180262611522778912649103492343448509109858539724105246632707096576000000000000000:ℤ)
    else
      (-9296841225520439634925695816297602759709179339852045824484285966450688000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-42499845602379152616803180874503326901527676982180780911928164418060288000000000000000:ℤ)
    else
      (-191249305210706186775614313935264971056874546419813514103676739881271296000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow15 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (2359296:ℤ)
    else
      (if j.val < 11 then
      (10485760:ℤ)
    else
      (46137344:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (201326592:ℤ)
    else
      (if j.val < 14 then
      (872415232:ℤ)
    else
      (3758096384:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (16:ℤ)
    else
      (128:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (768:ℤ)
    else
      (if j.val < 20 then
      (4096:ℤ)
    else
      (20480:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (98304:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (19177565847552000:ℤ)
    else
      (153420526780416000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (920523160682496000:ℤ)
    else
      (if j.val < 27 then
      (4909456856973312000:ℤ)
    else
      (24547284284866560000:ℤ)))
    else
      (if j.val < 29 then
      (117826964567359488000:ℤ)
    else
      (if j.val < 30 then
      (549859167981010944000:ℤ)
    else
      (2513641910770335744000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (11311388598466510848000:ℤ)
    else
      (if j.val < 33 then
      (50272838215406714880000:ℤ)
    else
      (221200488147789545472000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (965238493735808925696000:ℤ)
    else
      (4182700139521838678016000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (76710263390208000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (613682107121664000:ℤ)
    else
      (if j.val < 40 then
      (3682092642729984000:ℤ)
    else
      (19637827427893248000:ℤ)))
    else
      (if j.val < 42 then
      (98189137139466240000:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (91944757959298215026098176000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (735558063674385720208785408000000:ℤ)
    else
      (if j.val < 46 then
      (4413348382046314321252712448000000:ℤ)
    else
      (23537858037580343046681133056000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (117689290187901715233405665280000000:ℤ)
    else
      (564908592901928233120347193344000000:ℤ))
    else
      (if j.val < 50 then
      (2636240100208998421228286902272000000:ℤ)
    else
      (12051383315241135639900740124672000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (54231224918585110379553330561024000000:ℤ)
    else
      (if j.val < 53 then
      (241027666304822712798014802493440000000:ℤ)
    else
      (1060521731741219936311265130971136000000:ℤ)))
    else
      (if j.val < 55 then
      (4627731193052596085721884207874048000000:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (367779031837192860104392704000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (2942232254697542880835141632000000:ℤ)
    else
      (if j.val < 59 then
      (17653393528185257285010849792000000:ℤ)
    else
      (94151432150321372186724532224000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (440819162525418092741523802105250316288000000000:ℤ)
    else
      (3526553300203344741932190416842002530304000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (21159319801220068451593142501052015181824000000000:ℤ)
    else
      (if j.val < 65 then
      (112849705606507031741830093338944080969728000000000:ℤ)
    else
      (564248528032535158709150466694720404848640000000000:ℤ)))
    else
      (if j.val < 67 then
      (2708392934556168761803922240134657943273472000000000:ℤ)
    else
      (if j.val < 68 then
      (12639167027928787555084970453961737068609536000000000:ℤ)
    else
      (57779049270531600251817007789539369456500736000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (260005721717392201133176535052927162554253312000000000:ℤ)
    else
      (if j.val < 71 then
      (1155580985410632005036340155790787389130014720000000000:ℤ)
    else
      (5084556335806780822159896685479464512172064768000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (1763276650101672370966095208421001265152000000000:ℤ))
    else
      (if j.val < 75 then
      (14106213200813378967728761667368010121216000000000:ℤ)
    else
      (84637279204880273806372570004208060727296000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (0:ℤ)
    else
      (if j.val < 78 then
      (2113459629048483115617439063296139075948198697631744000000000000:ℤ)
    else
      (16907677032387864924939512506369112607585589581053952000000000000:ℤ)))
    else
      (if j.val < 80 then
      (101446062194327189549637075038214675645513537486323712000000000000:ℤ)
    else
      (if j.val < 81 then
      (541045665036411677598064400203811603442738866593726464000000000000:ℤ)
    else
      (2705228325182058387990322001019058017213694332968632320000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (12985095960873880262353545604891478482625732798249435136000000000000:ℤ)
    else
      (if j.val < 84 then
      (60597114484078107890983212822826899585586753058497363968000000000000:ℤ)
    else
      (277015380498642778930208972904351540962682299695987949568000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (1246569212243892505185940378069581934332070348631945773056000000000000:ℤ)
    else
      (5540307609972855578604179458087030819253645993919758991360000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (8453838516193932462469756253184556303792794790526976000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (67630708129551459699758050025476450430342358324215808000000000000:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (10132752800555027155113978594423133588201445813698954799634972672000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (81062022404440217240911828755385068705611566509591638397079781376000000000000000:ℤ)
    else
      (if j.val < 94 then
      (486372134426641303445470972532310412233669399057549830382478688256000000000000000:ℤ)
    else
      (2593984716942086951709178520172322198579570128306932428706553004032000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (12969923584710434758545892600861610992897850641534662143532765020160000000000000000:ℤ)
    else
      (if j.val < 97 then
      (62255633206610086841020284484135732765909683079366378288957272096768000000000000000:ℤ)
    else
      (290526288297513738591427994259300086240911854370376432015133936451584000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (1328120175074348519275099402328228965672739905693149403497755138064384000000000000000:ℤ)
    else
      (5976540787834568336737947310477030345527329575619172315739898121289728000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (40531011202220108620455914377692534352805783254795819198539890688000000000000000:ℤ))))))))
def rowRow16 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (72057594037927936:ℤ)))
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (13184576520192000:ℤ))
    else
      (if j.val < 24 then
      (210953224323072000:ℤ)
    else
      (3375251589169152000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (54004025426706432000:ℤ)
    else
      (if j.val < 27 then
      (864064406827302912000:ℤ)
    else
      (13825030509236846592000:ℤ)))
    else
      (if j.val < 29 then
      (221200488147789545472000:ℤ)
    else
      (if j.val < 30 then
      (3539207810364632727552000:ℤ)
    else
      (56627324965834123640832000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (906037199453345978253312000:ℤ)
    else
      (if j.val < 33 then
      (14496595191253535652052992000:ℤ)
    else
      (231945523060056570432847872000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3711128368960905126925565952000:ℤ)
    else
      (59378053903374482030809055232000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (173833058016798187783716864000000:ℤ)
    else
      (2781328928268771004539469824000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 46 then
      (712020205636805377162104274944000000:ℤ)
    else
      (11392323290188886034593668399104000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (182277172643022176553498694385664000000:ℤ)
    else
      (2916434762288354824855979110170624000000:ℤ))
    else
      (if j.val < 50 then
      (46662956196613677197695665762729984000000:ℤ)
    else
      (746607299145818835163130652203679744000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (11945716786333101362610090435258875904000000:ℤ)
    else
      (if j.val < 53 then
      (191131468581329621801761446964142014464000000:ℤ)
    else
      (3058103497301273948828183151426272231424000000:ℤ)))
    else
      (if j.val < 55 then
      (48929655956820383181250930422820355702784000000:ℤ)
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
      (2291915255161451099370969455476906917888000000000:ℤ)
    else
      (if j.val < 62 then
      (36670644082583217589935511287630510686208000000000:ℤ)
    else
      (586730305321331481438968180602088170979328000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (9387684885141303703023490889633410735669248000000000:ℤ)
    else
      (if j.val < 65 then
      (150202958162260859248375854234134571770707968000000000:ℤ)
    else
      (2403247330596173747974013667746153148331327488000000000:ℤ)))
    else
      (if j.val < 67 then
      (38451957289538779967584218683938450373301239808000000000:ℤ)
    else
      (if j.val < 68 then
      (615231316632620479481347498943015205972819836928000000000:ℤ)
    else
      (9843701066121927671701559983088243295565117390848000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (157499217057950842747224959729411892729041878253568000000000:ℤ)
    else
      (if j.val < 71 then
      (2519987472927213483955599355670590283664670052057088000000000:ℤ)
    else
      (40319799566835415743289589690729444538634720832913408000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (30217932059471524702885669263397238487263258917994496000000000000:ℤ)
    else
      (if j.val < 78 then
      (483486912951544395246170708214355815796212142687911936000000000000:ℤ)
    else
      (7735790607224710323938731331429693052739394283006590976000000000000:ℤ)))
    else
      (if j.val < 80 then
      (123772649715595365183019701302875088843830308528105455616000000000000:ℤ)
    else
      (if j.val < 81 then
      (1980362395449525842928315220846001421501284936449687289856000000000000:ℤ)
    else
      (31685798327192413486853043533536022744020558983194996637696000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (506972773235078615789648696536576363904328943731119946203136000000000000:ℤ)
    else
      (if j.val < 84 then
      (8111564371761257852634379144585221822469263099697919139250176000000000000:ℤ)
    else
      (129785029948180125642150066313363549159508209595166706228002816000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (2076560479170882010274401061013816786552131353522667299648045056000000000000:ℤ)
    else
      (33224967666734112164390416976221068584834101656362676794368720896000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (398410637520065351161684903957626974490583752378425383163088863232000000000000000:ℤ)
    else
      (6374570200321045618586958463322031591849340038054806130609421811712000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (101993123205136729897391335413152505469589440608876898089750748987392000000000000000:ℤ)
    else
      (if j.val < 94 then
      (1631889971282187678358261366610440087513431049742030369436011983798272000000000000000:ℤ)
    else
      (26110239540515002853732181865767041400214896795872485910976191740772352000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (417763832648240045659714909852272662403438348733959774575619067852357632000000000000000:ℤ)
    else
      (if j.val < 97 then
      (6684221322371840730555438557636362598455013579743356393209905085637722112000000000000000:ℤ)
    else
      (106947541157949451688887016922181801575280217275893702291358481370203553792000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (1711160658527191227022192270754908825204483476414299236661735701923256860672000000000000000:ℤ)
    else
      (27378570536435059632355076332078541203271735622628787786587771230772109770752000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow17 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (16:ℤ)
    else
      (256:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (4096:ℤ)
    else
      (if j.val < 27 then
      (65536:ℤ)
    else
      (1048576:ℤ)))
    else
      (if j.val < 29 then
      (16777216:ℤ)
    else
      (if j.val < 30 then
      (268435456:ℤ)
    else
      (4294967296:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (68719476736:ℤ)
    else
      (if j.val < 33 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (281474976710656:ℤ)
    else
      (4503599627370496:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (26369153040384000:ℤ)
    else
      (421906448646144000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (6750503178338304000:ℤ)
    else
      (if j.val < 46 then
      (108008050853412864000:ℤ)
    else
      (1728128813654605824000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (27650061018473693184000:ℤ)
    else
      (442400976295579090944000:ℤ))
    else
      (if j.val < 50 then
      (7078415620729265455104000:ℤ)
    else
      (113254649931668247281664000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (1812074398906691956506624000:ℤ)
    else
      (if j.val < 53 then
      (28993190382507071304105984000:ℤ)
    else
      (463891046120113140865695744000:ℤ)))
    else
      (if j.val < 55 then
      (7422256737921810253851131904000:ℤ)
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
      (521499174050394563351150592000000:ℤ)
    else
      (if j.val < 62 then
      (8343986784806313013618409472000000:ℤ)
    else
      (133503788556901008217894551552000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (2136060616910416131486312824832000000:ℤ)
    else
      (if j.val < 65 then
      (34176969870566658103781005197312000000:ℤ)
    else
      (546831517929066529660496083156992000000:ℤ)))
    else
      (if j.val < 67 then
      (8749304286865064474567937330511872000000:ℤ)
    else
      (if j.val < 68 then
      (139988868589841031593086997288189952000000:ℤ)
    else
      (2239821897437456505489391956611039232000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (35837150358999304087830271305776627712000000:ℤ)
    else
      (if j.val < 71 then
      (573394405743988865405284340892426043392000000:ℤ)
    else
      (9174310491903821846484549454278816694272000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (9167661020645804397483877821907627671552000000000:ℤ)
    else
      (if j.val < 78 then
      (146682576330332870359742045150522042744832000000000:ℤ)
    else
      (2346921221285325925755872722408352683917312000000000:ℤ)))
    else
      (if j.val < 80 then
      (37550739540565214812093963558533642942676992000000000:ℤ)
    else
      (if j.val < 81 then
      (600811832649043436993503416936538287082831872000000000:ℤ)
    else
      (9612989322384694991896054670984612593325309952000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (153807829158155119870336874735753801493204959232000000000:ℤ)
    else
      (if j.val < 84 then
      (2460925266530481917925389995772060823891279347712000000000:ℤ)
    else
      (39374804264487710686806239932352973182260469563392000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (629996868231803370988899838917647570916167513014272000000000:ℤ)
    else
      (10079949891708853935822397422682361134658680208228352000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (151089660297357623514428346316986192436316294589972480000000000000:ℤ)
    else
      (2417434564757721976230853541071779078981060713439559680000000000000:ℤ)))
    else
      (if j.val < 93 then
      (38678953036123551619693656657148465263696971415032954880000000000000:ℤ)
    else
      (if j.val < 94 then
      (618863248577976825915098506514375444219151542640527278080000000000000:ℤ)
    else
      (9901811977247629214641576104230007107506424682248436449280000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (158428991635962067434265217667680113720102794915974983188480000000000000:ℤ)
    else
      (if j.val < 97 then
      (2534863866175393078948243482682881819521644718655599731015680000000000000:ℤ)
    else
      (40557821858806289263171895722926109112346315498489595696250880000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (648925149740900628210750331566817745797541047975833531140014080000000000000:ℤ)
    else
      (10382802395854410051372005305069083932760656767613336498240225280000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow18 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (72057594037927936:ℤ)))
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (26369153040384000:ℤ))
    else
      (if j.val < 24 then
      (421906448646144000:ℤ)
    else
      (6750503178338304000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (108008050853412864000:ℤ)
    else
      (if j.val < 27 then
      (1728128813654605824000:ℤ)
    else
      (27650061018473693184000:ℤ)))
    else
      (if j.val < 29 then
      (442400976295579090944000:ℤ)
    else
      (if j.val < 30 then
      (7078415620729265455104000:ℤ)
    else
      (113254649931668247281664000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (1812074398906691956506624000:ℤ)
    else
      (if j.val < 33 then
      (28993190382507071304105984000:ℤ)
    else
      (463891046120113140865695744000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (7422256737921810253851131904000:ℤ)
    else
      (118756107806748964061618110464000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (695332232067192751134867456000000:ℤ)
    else
      (11125315713075084018157879296000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (178005051409201344290526068736000000:ℤ)
    else
      (if j.val < 46 then
      (2848080822547221508648417099776000000:ℤ)
    else
      (45569293160755544138374673596416000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (729108690572088706213994777542656000000:ℤ)
    else
      (11665739049153419299423916440682496000000:ℤ))
    else
      (if j.val < 50 then
      (186651824786454708790782663050919936000000:ℤ)
    else
      (2986429196583275340652522608814718976000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (47782867145332405450440361741035503616000000:ℤ)
    else
      (if j.val < 53 then
      (764525874325318487207045787856568057856000000:ℤ)
    else
      (12232413989205095795312732605705088925696000000:ℤ)))
    else
      (if j.val < 55 then
      (195718623827281532725003721691281422811136000000:ℤ)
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
      (18335322041291608794967755643815255343104000000000:ℤ)
    else
      (if j.val < 62 then
      (293365152660665740719484090301044085489664000000000:ℤ)
    else
      (4693842442570651851511745444816705367834624000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (75101479081130429624187927117067285885353984000000000:ℤ)
    else
      (if j.val < 65 then
      (1201623665298086873987006833873076574165663744000000000:ℤ)
    else
      (19225978644769389983792109341969225186650619904000000000:ℤ)))
    else
      (if j.val < 67 then
      (307615658316310239740673749471507602986409918464000000000:ℤ)
    else
      (if j.val < 68 then
      (4921850533060963835850779991544121647782558695424000000000:ℤ)
    else
      (78749608528975421373612479864705946364520939126784000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (1259993736463606741977799677835295141832335026028544000000000:ℤ)
    else
      (if j.val < 71 then
      (20159899783417707871644794845364722269317360416456704000000000:ℤ)
    else
      (322558396534683325946316717525835556309077766663307264000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (483486912951544395246170708214355815796212142687911936000000000000:ℤ)
    else
      (if j.val < 78 then
      (7735790607224710323938731331429693052739394283006590976000000000000:ℤ)
    else
      (123772649715595365183019701302875088843830308528105455616000000000000:ℤ)))
    else
      (if j.val < 80 then
      (1980362395449525842928315220846001421501284936449687289856000000000000:ℤ)
    else
      (if j.val < 81 then
      (31685798327192413486853043533536022744020558983194996637696000000000000:ℤ)
    else
      (506972773235078615789648696536576363904328943731119946203136000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (8111564371761257852634379144585221822469263099697919139250176000000000000:ℤ)
    else
      (if j.val < 84 then
      (129785029948180125642150066313363549159508209595166706228002816000000000000:ℤ)
    else
      (2076560479170882010274401061013816786552131353522667299648045056000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (33224967666734112164390416976221068584834101656362676794368720896000000000000:ℤ)
    else
      (531599482667745794630246671619537097357345626501802828709899534336000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (12749140400642091237173916926644063183698680076109612261218843623424000000000000000:ℤ)
    else
      (203986246410273459794782670826305010939178881217753796179501497974784000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (3263779942564375356716522733220880175026862099484060738872023967596544000000000000000:ℤ)
    else
      (if j.val < 94 then
      (52220479081030005707464363731534082800429793591744971821952383481544704000000000000000:ℤ)
    else
      (835527665296480091319429819704545324806876697467919549151238135704715264000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (13368442644743681461110877115272725196910027159486712786419810171275444224000000000000000:ℤ)
    else
      (if j.val < 97 then
      (213895082315898903377774033844363603150560434551787404582716962740407107584000000000000000:ℤ)
    else
      (3422321317054382454044384541509817650408966952828598473323471403846513721344000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (54757141072870119264710152664157082406543471245257575573175542461544219541504000000000000000:ℤ)
    else
      (876114257165921908235362442626513318504695539924121209170808679384707512664064000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow19 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (72057594037927936:ℤ)))
    else
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (64:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (16384:ℤ)
    else
      (if j.val < 20 then
      (262144:ℤ)
    else
      (4194304:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (67108864:ℤ)
    else
      (-6592288260096000:ℤ))
    else
      (if j.val < 24 then
      (-105476612161536000:ℤ)
    else
      (-1687625794584576000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-27002012713353216000:ℤ)
    else
      (if j.val < 27 then
      (-432032203413651456000:ℤ)
    else
      (-6912515254618423296000:ℤ)))
    else
      (if j.val < 29 then
      (-110600244073894772736000:ℤ)
    else
      (if j.val < 30 then
      (-1769603905182316363776000:ℤ)
    else
      (-28313662482917061820416000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-453018599726672989126656000:ℤ)
    else
      (if j.val < 33 then
      (-7248297595626767826026496000:ℤ)
    else
      (-115972761530028285216423936000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-1855564184480452563462782976000:ℤ)
    else
      (-29689026951687241015404527616000:ℤ))
    else
      (if j.val < 37 then
      (-26369153040384000:ℤ)
    else
      (-421906448646144000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-6750503178338304000:ℤ)
    else
      (if j.val < 40 then
      (-108008050853412864000:ℤ)
    else
      (-1728128813654605824000:ℤ)))
    else
      (if j.val < 42 then
      (-27650061018473693184000:ℤ)
    else
      (if j.val < 43 then
      (43458264504199546945929216000000:ℤ)
    else
      (695332232067192751134867456000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (11125315713075084018157879296000000:ℤ)
    else
      (if j.val < 46 then
      (178005051409201344290526068736000000:ℤ)
    else
      (2848080822547221508648417099776000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (45569293160755544138374673596416000000:ℤ)
    else
      (729108690572088706213994777542656000000:ℤ))
    else
      (if j.val < 50 then
      (11665739049153419299423916440682496000000:ℤ)
    else
      (186651824786454708790782663050919936000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (2986429196583275340652522608814718976000000:ℤ)
    else
      (if j.val < 53 then
      (47782867145332405450440361741035503616000000:ℤ)
    else
      (764525874325318487207045787856568057856000000:ℤ)))
    else
      (if j.val < 55 then
      (12232413989205095795312732605705088925696000000:ℤ)
    else
      (if j.val < 56 then
      (173833058016798187783716864000000:ℤ)
    else
      (2781328928268771004539469824000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 59 then
      (712020205636805377162104274944000000:ℤ)
    else
      (11392323290188886034593668399104000000:ℤ)))
    else
      (if j.val < 61 then
      (-286489406895181387421371181934613364736000000000:ℤ)
    else
      (if j.val < 62 then
      (-4583830510322902198741938910953813835776000000000:ℤ)
    else
      (-73341288165166435179871022575261021372416000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-1173460610642662962877936361204176341958656000000000:ℤ)
    else
      (if j.val < 65 then
      (-18775369770282607406046981779266821471338496000000000:ℤ)
    else
      (-300405916324521718496751708468269143541415936000000000:ℤ)))
    else
      (if j.val < 67 then
      (-4806494661192347495948027335492306296662654976000000000:ℤ)
    else
      (if j.val < 68 then
      (-76903914579077559935168437367876900746602479616000000000:ℤ)
    else
      (-1230462633265240958962694997886030411945639673856000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-19687402132243855343403119966176486591130234781696000000000:ℤ)
    else
      (if j.val < 71 then
      (-314998434115901685494449919458823785458083756507136000000000:ℤ)
    else
      (-5039974945854426967911198711341180567329340104114176000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-1145957627580725549685484727738453458944000000000:ℤ)
    else
      (-18335322041291608794967755643815255343104000000000:ℤ))
    else
      (if j.val < 75 then
      (-293365152660665740719484090301044085489664000000000:ℤ)
    else
      (-4693842442570651851511745444816705367834624000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (1888620753716970293930354328962327405453953682374656000000000000:ℤ)
    else
      (if j.val < 78 then
      (30217932059471524702885669263397238487263258917994496000000000000:ℤ)
    else
      (483486912951544395246170708214355815796212142687911936000000000000:ℤ)))
    else
      (if j.val < 80 then
      (7735790607224710323938731331429693052739394283006590976000000000000:ℤ)
    else
      (if j.val < 81 then
      (123772649715595365183019701302875088843830308528105455616000000000000:ℤ)
    else
      (1980362395449525842928315220846001421501284936449687289856000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (31685798327192413486853043533536022744020558983194996637696000000000000:ℤ)
    else
      (if j.val < 84 then
      (506972773235078615789648696536576363904328943731119946203136000000000000:ℤ)
    else
      (8111564371761257852634379144585221822469263099697919139250176000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (129785029948180125642150066313363549159508209595166706228002816000000000000:ℤ)
    else
      (2076560479170882010274401061013816786552131353522667299648045056000000000000:ℤ))
    else
      (if j.val < 88 then
      (7554483014867881175721417315849309621815814729498624000000000000:ℤ)
    else
      (120871728237886098811542677053588953949053035671977984000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1933947651806177580984682832857423263184848570751647744000000000000:ℤ)
    else
      (if j.val < 91 then
      (-12450332422502042223802653248675842952830742261825793223846526976000000000000000:ℤ)
    else
      (-199205318760032675580842451978813487245291876189212691581544431616000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (-3187285100160522809293479231661015795924670019027403065304710905856000000000000000:ℤ)
    else
      (if j.val < 94 then
      (-50996561602568364948695667706576252734794720304438449044875374493696000000000000000:ℤ)
    else
      (-815944985641093839179130683305220043756715524871015184718005991899136000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-13055119770257501426866090932883520700107448397936242955488095870386176000000000000000:ℤ)
    else
      (if j.val < 97 then
      (-208881916324120022829857454926136331201719174366979887287809533926178816000000000000000:ℤ)
    else
      (-3342110661185920365277719278818181299227506789871678196604952542818861056000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-53473770578974725844443508461090900787640108637946851145679240685101776896000000000000000:ℤ)
    else
      (-855580329263595613511096135377454412602241738207149618330867850961628430336000000000000000:ℤ))
    else
      (if j.val < 101 then
      (-49801329690008168895210612994703371811322969047303172895386107904000000000000000:ℤ)
    else
      (-796821275040130702323369807915253948981167504756850766326177726464000000000000000:ℤ))))))))
def rowRow20 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (16:ℤ)
    else
      (256:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (4096:ℤ)
    else
      (if j.val < 27 then
      (65536:ℤ)
    else
      (1048576:ℤ)))
    else
      (if j.val < 29 then
      (16777216:ℤ)
    else
      (if j.val < 30 then
      (268435456:ℤ)
    else
      (4294967296:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (68719476736:ℤ)
    else
      (if j.val < 33 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (281474976710656:ℤ)
    else
      (4503599627370496:ℤ))
    else
      (if j.val < 37 then
      (4:ℤ)
    else
      (64:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (1024:ℤ)
    else
      (if j.val < 40 then
      (16384:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 42 then
      (4194304:ℤ)
    else
      (if j.val < 43 then
      (-13184576520192000:ℤ)
    else
      (-210953224323072000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (-3375251589169152000:ℤ)
    else
      (if j.val < 46 then
      (-54004025426706432000:ℤ)
    else
      (-864064406827302912000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-13825030509236846592000:ℤ)
    else
      (-221200488147789545472000:ℤ))
    else
      (if j.val < 50 then
      (-3539207810364632727552000:ℤ)
    else
      (-56627324965834123640832000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (-906037199453345978253312000:ℤ)
    else
      (if j.val < 53 then
      (-14496595191253535652052992000:ℤ)
    else
      (-231945523060056570432847872000:ℤ)))
    else
      (if j.val < 55 then
      (-3711128368960905126925565952000:ℤ)
    else
      (if j.val < 56 then
      (-52738306080768000:ℤ)
    else
      (-843812897292288000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-13501006356676608000:ℤ)
    else
      (if j.val < 59 then
      (-216016101706825728000:ℤ)
    else
      (-3456257627309211648000:ℤ)))
    else
      (if j.val < 61 then
      (130374793512598640837787648000000:ℤ)
    else
      (if j.val < 62 then
      (2085996696201578253404602368000000:ℤ)
    else
      (33375947139225252054473637888000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (534015154227604032871578206208000000:ℤ)
    else
      (if j.val < 65 then
      (8544242467641664525945251299328000000:ℤ)
    else
      (136707879482266632415124020789248000000:ℤ)))
    else
      (if j.val < 67 then
      (2187326071716266118641984332627968000000:ℤ)
    else
      (if j.val < 68 then
      (34997217147460257898271749322047488000000:ℤ)
    else
      (559955474359364126372347989152759808000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (8959287589749826021957567826444156928000000:ℤ)
    else
      (if j.val < 71 then
      (143348601435997216351321085223106510848000000:ℤ)
    else
      (2293577622975955461621137363569704173568000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (521499174050394563351150592000000:ℤ)
    else
      (8343986784806313013618409472000000:ℤ))
    else
      (if j.val < 75 then
      (133503788556901008217894551552000000:ℤ)
    else
      (2136060616910416131486312824832000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-1145957627580725549685484727738453458944000000000:ℤ)
    else
      (if j.val < 78 then
      (-18335322041291608794967755643815255343104000000000:ℤ)
    else
      (-293365152660665740719484090301044085489664000000000:ℤ)))
    else
      (if j.val < 80 then
      (-4693842442570651851511745444816705367834624000000000:ℤ)
    else
      (if j.val < 81 then
      (-75101479081130429624187927117067285885353984000000000:ℤ)
    else
      (-1201623665298086873987006833873076574165663744000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (-19225978644769389983792109341969225186650619904000000000:ℤ)
    else
      (if j.val < 84 then
      (-307615658316310239740673749471507602986409918464000000000:ℤ)
    else
      (-4921850533060963835850779991544121647782558695424000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (-78749608528975421373612479864705946364520939126784000000000:ℤ)
    else
      (-1259993736463606741977799677835295141832335026028544000000000:ℤ))
    else
      (if j.val < 88 then
      (-4583830510322902198741938910953813835776000000000:ℤ)
    else
      (-73341288165166435179871022575261021372416000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (-1173460610642662962877936361204176341958656000000000:ℤ)
    else
      (if j.val < 91 then
      (9443103768584851469651771644811637027269768411873280000000000000:ℤ)
    else
      (151089660297357623514428346316986192436316294589972480000000000000:ℤ)))
    else
      (if j.val < 93 then
      (2417434564757721976230853541071779078981060713439559680000000000000:ℤ)
    else
      (if j.val < 94 then
      (38678953036123551619693656657148465263696971415032954880000000000000:ℤ)
    else
      (618863248577976825915098506514375444219151542640527278080000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (9901811977247629214641576104230007107506424682248436449280000000000000:ℤ)
    else
      (if j.val < 97 then
      (158428991635962067434265217667680113720102794915974983188480000000000000:ℤ)
    else
      (2534863866175393078948243482682881819521644718655599731015680000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (40557821858806289263171895722926109112346315498489595696250880000000000000:ℤ)
    else
      (648925149740900628210750331566817745797541047975833531140014080000000000000:ℤ))
    else
      (if j.val < 101 then
      (37772415074339405878607086579246548109079073647493120000000000000:ℤ)
    else
      (604358641189430494057713385267944769745265178359889920000000000000:ℤ))))))))
def rowRow21 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (if j.val < 11 then
      (1099511627776:ℤ)
    else
      (17592186044416:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (281474976710656:ℤ)
    else
      (if j.val < 14 then
      (4503599627370496:ℤ)
    else
      (72057594037927936:ℤ)))
    else
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (64:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (16384:ℤ)
    else
      (if j.val < 20 then
      (262144:ℤ)
    else
      (4194304:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (67108864:ℤ)
    else
      (-13184576520192000:ℤ))
    else
      (if j.val < 24 then
      (-210953224323072000:ℤ)
    else
      (-3375251589169152000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-54004025426706432000:ℤ)
    else
      (if j.val < 27 then
      (-864064406827302912000:ℤ)
    else
      (-13825030509236846592000:ℤ)))
    else
      (if j.val < 29 then
      (-221200488147789545472000:ℤ)
    else
      (if j.val < 30 then
      (-3539207810364632727552000:ℤ)
    else
      (-56627324965834123640832000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-906037199453345978253312000:ℤ)
    else
      (if j.val < 33 then
      (-14496595191253535652052992000:ℤ)
    else
      (-231945523060056570432847872000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-3711128368960905126925565952000:ℤ)
    else
      (-59378053903374482030809055232000:ℤ))
    else
      (if j.val < 37 then
      (-52738306080768000:ℤ)
    else
      (-843812897292288000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-13501006356676608000:ℤ)
    else
      (if j.val < 40 then
      (-216016101706825728000:ℤ)
    else
      (-3456257627309211648000:ℤ)))
    else
      (if j.val < 42 then
      (-55300122036947386368000:ℤ)
    else
      (if j.val < 43 then
      (173833058016798187783716864000000:ℤ)
    else
      (2781328928268771004539469824000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 46 then
      (712020205636805377162104274944000000:ℤ)
    else
      (11392323290188886034593668399104000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (182277172643022176553498694385664000000:ℤ)
    else
      (2916434762288354824855979110170624000000:ℤ))
    else
      (if j.val < 50 then
      (46662956196613677197695665762729984000000:ℤ)
    else
      (746607299145818835163130652203679744000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (11945716786333101362610090435258875904000000:ℤ)
    else
      (if j.val < 53 then
      (191131468581329621801761446964142014464000000:ℤ)
    else
      (3058103497301273948828183151426272231424000000:ℤ)))
    else
      (if j.val < 55 then
      (48929655956820383181250930422820355702784000000:ℤ)
    else
      (if j.val < 56 then
      (695332232067192751134867456000000:ℤ)
    else
      (11125315713075084018157879296000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (178005051409201344290526068736000000:ℤ)
    else
      (if j.val < 59 then
      (2848080822547221508648417099776000000:ℤ)
    else
      (45569293160755544138374673596416000000:ℤ)))
    else
      (if j.val < 61 then
      (-2291915255161451099370969455476906917888000000000:ℤ)
    else
      (if j.val < 62 then
      (-36670644082583217589935511287630510686208000000000:ℤ)
    else
      (-586730305321331481438968180602088170979328000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-9387684885141303703023490889633410735669248000000000:ℤ)
    else
      (if j.val < 65 then
      (-150202958162260859248375854234134571770707968000000000:ℤ)
    else
      (-2403247330596173747974013667746153148331327488000000000:ℤ)))
    else
      (if j.val < 67 then
      (-38451957289538779967584218683938450373301239808000000000:ℤ)
    else
      (if j.val < 68 then
      (-615231316632620479481347498943015205972819836928000000000:ℤ)
    else
      (-9843701066121927671701559983088243295565117390848000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-157499217057950842747224959729411892729041878253568000000000:ℤ)
    else
      (if j.val < 71 then
      (-2519987472927213483955599355670590283664670052057088000000000:ℤ)
    else
      (-40319799566835415743289589690729444538634720832913408000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-9167661020645804397483877821907627671552000000000:ℤ)
    else
      (-146682576330332870359742045150522042744832000000000:ℤ))
    else
      (if j.val < 75 then
      (-2346921221285325925755872722408352683917312000000000:ℤ)
    else
      (-37550739540565214812093963558533642942676992000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (30217932059471524702885669263397238487263258917994496000000000000:ℤ)
    else
      (if j.val < 78 then
      (483486912951544395246170708214355815796212142687911936000000000000:ℤ)
    else
      (7735790607224710323938731331429693052739394283006590976000000000000:ℤ)))
    else
      (if j.val < 80 then
      (123772649715595365183019701302875088843830308528105455616000000000000:ℤ)
    else
      (if j.val < 81 then
      (1980362395449525842928315220846001421501284936449687289856000000000000:ℤ)
    else
      (31685798327192413486853043533536022744020558983194996637696000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (506972773235078615789648696536576363904328943731119946203136000000000000:ℤ)
    else
      (if j.val < 84 then
      (8111564371761257852634379144585221822469263099697919139250176000000000000:ℤ)
    else
      (129785029948180125642150066313363549159508209595166706228002816000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (2076560479170882010274401061013816786552131353522667299648045056000000000000:ℤ)
    else
      (33224967666734112164390416976221068584834101656362676794368720896000000000000:ℤ))
    else
      (if j.val < 88 then
      (120871728237886098811542677053588953949053035671977984000000000000:ℤ)
    else
      (1933947651806177580984682832857423263184848570751647744000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (30943162428898841295754925325718772210957577132026363904000000000000:ℤ)
    else
      (if j.val < 91 then
      (-398410637520065351161684903957626974490583752378425383163088863232000000000000000:ℤ)
    else
      (-6374570200321045618586958463322031591849340038054806130609421811712000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (-101993123205136729897391335413152505469589440608876898089750748987392000000000000000:ℤ)
    else
      (if j.val < 94 then
      (-1631889971282187678358261366610440087513431049742030369436011983798272000000000000000:ℤ)
    else
      (-26110239540515002853732181865767041400214896795872485910976191740772352000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-417763832648240045659714909852272662403438348733959774575619067852357632000000000000000:ℤ)
    else
      (if j.val < 97 then
      (-6684221322371840730555438557636362598455013579743356393209905085637722112000000000000000:ℤ)
    else
      (-106947541157949451688887016922181801575280217275893702291358481370203553792000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-1711160658527191227022192270754908825204483476414299236661735701923256860672000000000000000:ℤ)
    else
      (-27378570536435059632355076332078541203271735622628787786587771230772109770752000000000000000:ℤ))
    else
      (if j.val < 101 then
      (-1593642550080261404646739615830507897962335009513701532652355452928000000000000000:ℤ)
    else
      (-25498280801284182474347833853288126367397360152219224522437687246848000000000000000:ℤ))))))))
def rowRow22 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (4:ℤ)
    else
      (if j.val < 17 then
      (64:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (16384:ℤ)
    else
      (if j.val < 20 then
      (262144:ℤ)
    else
      (4194304:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (67108864:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (0:ℤ)
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (-26369153040384000:ℤ)
    else
      (-421906448646144000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-6750503178338304000:ℤ)
    else
      (if j.val < 40 then
      (-108008050853412864000:ℤ)
    else
      (-1728128813654605824000:ℤ)))
    else
      (if j.val < 42 then
      (-27650061018473693184000:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (173833058016798187783716864000000:ℤ)
    else
      (2781328928268771004539469824000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 59 then
      (712020205636805377162104274944000000:ℤ)
    else
      (11392323290188886034593668399104000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (if j.val < 68 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (0:ℤ)
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-1145957627580725549685484727738453458944000000000:ℤ)
    else
      (-18335322041291608794967755643815255343104000000000:ℤ))
    else
      (if j.val < 75 then
      (-293365152660665740719484090301044085489664000000000:ℤ)
    else
      (-4693842442570651851511745444816705367834624000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (0:ℤ)
    else
      (if j.val < 78 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (7554483014867881175721417315849309621815814729498624000000000000:ℤ)
    else
      (120871728237886098811542677053588953949053035671977984000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1933947651806177580984682832857423263184848570751647744000000000000:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (0:ℤ)
    else
      (if j.val < 94 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (0:ℤ)
    else
      (if j.val < 97 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (-49801329690008168895210612994703371811322969047303172895386107904000000000000000:ℤ)
    else
      (-796821275040130702323369807915253948981167504756850766326177726464000000000000000:ℤ))))))))
def rowRow23 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (309237645312:ℤ)
    else
      (if j.val < 11 then
      (5497558138880:ℤ)
    else
      (96757023244288:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (1688849860263936:ℤ)
    else
      (if j.val < 14 then
      (29273397577908224:ℤ)
    else
      (504403158265495552:ℤ)))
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
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (105476612161536000:ℤ)
    else
      (3375251589169152000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (81006038140059648000:ℤ)
    else
      (if j.val < 27 then
      (1728128813654605824000:ℤ)
    else
      (34562576273092116480000:ℤ)))
    else
      (if j.val < 29 then
      (663601464443368636416000:ℤ)
    else
      (if j.val < 30 then
      (12387227336276214546432000:ℤ)
    else
      (226509299863336494563328000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (4077167397540056902139904000:ℤ)
    else
      (if j.val < 33 then
      (72482975956267678260264960000:ℤ)
    else
      (1275700376830311137380663296000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (22266770213765430761553395712000:ℤ)
    else
      (385957350371934133200258859008000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (0:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (1390664464134385502269734912000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 46 then
      (1068030308455208065743156412416000000:ℤ)
    else
      (22784646580377772069187336798208000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (455692931607555441383746735964160000000:ℤ)
    else
      (8749304286865064474567937330511872000000:ℤ))
    else
      (if j.val < 50 then
      (163320346688147870191934830169554944000000:ℤ)
    else
      (2986429196583275340652522608814718976000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (53755725538498956131745406958664941568000000:ℤ)
    else
      (if j.val < 53 then
      (955657342906648109008807234820710072320000000:ℤ)
    else
      (16819569235157006718555007332844497272832000000:ℤ)))
    else
      (if j.val < 55 then
      (293577935740922299087505582536922134216704000000:ℤ)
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
      (18335322041291608794967755643815255343104000000000:ℤ)
    else
      (586730305321331481438968180602088170979328000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (14081527327711955554535236334450116103503872000000000:ℤ)
    else
      (if j.val < 65 then
      (300405916324521718496751708468269143541415936000000000:ℤ)
    else
      (6008118326490434369935034169365382870828318720000000000:ℤ)))
    else
      (if j.val < 67 then
      (115355871868616339902752656051815351119903719424000000000:ℤ)
    else
      (if j.val < 68 then
      (2153309608214171678184716246300553220904869429248000000000:ℤ)
    else
      (39374804264487710686806239932352973182260469563392000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (708746476760778792362512318782353517280688452141056000000000:ℤ)
    else
      (if j.val < 71 then
      (12599937364636067419777996778352951418323350260285440000000000:ℤ)
    else
      (221758897617594786588092743299011944962490964581023744000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 75 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (0:ℤ)
    else
      (if j.val < 78 then
      (241743456475772197623085354107177907898106071343955968000000000000:ℤ)
    else
      (7735790607224710323938731331429693052739394283006590976000000000000:ℤ)))
    else
      (if j.val < 80 then
      (185658974573393047774529551954312633265745462792158183424000000000000:ℤ)
    else
      (if j.val < 81 then
      (3960724790899051685856630441692002843002569872899374579712000000000000:ℤ)
    else
      (79214495817981033717132608833840056860051397457987491594240000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1520918319705235847368946089609729091712986831193359838609408000000000000:ℤ)
    else
      (if j.val < 84 then
      (28390475301164402484220327006048276378642420848942716987375616000000000000:ℤ)
    else
      (519140119792720502568600265253454196638032838380666824912011264000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (9344522156268969046234804774562175539484591090852002848416202752000000000000:ℤ)
    else
      (166124838333670560821952084881105342924170508281813383971843604480000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (3187285100160522809293479231661015795924670019027403065304710905856000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (101993123205136729897391335413152505469589440608876898089750748987392000000000000000:ℤ)
    else
      (if j.val < 94 then
      (2447834956923281517537392049915660131270146574613045554154017975697408000000000000000:ℤ)
    else
      (52220479081030005707464363731534082800429793591744971821952383481544704000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1044409581620600114149287274630681656008595871834899436439047669630894080000000000000000:ℤ)
    else
      (if j.val < 97 then
      (20052663967115522191666315672909087795365040739230069179629715256913166336000000000000000:ℤ)
    else
      (374316394052823080911104559227636305513480760465627958019754684795712438272000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (6844642634108764908088769083019635300817933905657196946646942807693027442688000000000000000:ℤ)
    else
      (123203567413957768345597843494353435414722810301829545039644970538474493968384000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow24 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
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
      (if j.val < 10 then
      (309237645312:ℤ)
    else
      (if j.val < 11 then
      (5497558138880:ℤ)
    else
      (96757023244288:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (1688849860263936:ℤ)
    else
      (if j.val < 14 then
      (29273397577908224:ℤ)
    else
      (504403158265495552:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (32:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (24576:ℤ)
    else
      (if j.val < 20 then
      (524288:ℤ)
    else
      (10485760:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (201326592:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (-52738306080768000:ℤ)
    else
      (-1687625794584576000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-40503019070029824000:ℤ)
    else
      (if j.val < 27 then
      (-864064406827302912000:ℤ)
    else
      (-17281288136546058240000:ℤ)))
    else
      (if j.val < 29 then
      (-331800732221684318208000:ℤ)
    else
      (if j.val < 30 then
      (-6193613668138107273216000:ℤ)
    else
      (-113254649931668247281664000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-2038583698770028451069952000:ℤ)
    else
      (if j.val < 33 then
      (-36241487978133839130132480000:ℤ)
    else
      (-637850188415155568690331648000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-11133385106882715380776697856000:ℤ)
    else
      (-192978675185967066600129429504000:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (-210953224323072000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-6750503178338304000:ℤ)
    else
      (if j.val < 40 then
      (-162012076280119296000:ℤ)
    else
      (-3456257627309211648000:ℤ)))
    else
      (if j.val < 42 then
      (-69125152546184232960000:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (347666116033596375567433728000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (11125315713075084018157879296000000:ℤ)
    else
      (if j.val < 46 then
      (267007577113802016435789103104000000:ℤ)
    else
      (5696161645094443017296834199552000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (113923232901888860345936683991040000000:ℤ)
    else
      (2187326071716266118641984332627968000000:ℤ))
    else
      (if j.val < 50 then
      (40830086672036967547983707542388736000000:ℤ)
    else
      (746607299145818835163130652203679744000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (13438931384624739032936351739666235392000000:ℤ)
    else
      (if j.val < 53 then
      (238914335726662027252201808705177518080000000:ℤ)
    else
      (4204892308789251679638751833211124318208000000:ℤ)))
    else
      (if j.val < 55 then
      (73394483935230574771876395634230533554176000000:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (1390664464134385502269734912000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (44501262852300336072631517184000000:ℤ)
    else
      (if j.val < 59 then
      (1068030308455208065743156412416000000:ℤ)
    else
      (22784646580377772069187336798208000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (-2291915255161451099370969455476906917888000000000:ℤ)
    else
      (-73341288165166435179871022575261021372416000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-1760190915963994444316904541806264512937984000000000:ℤ)
    else
      (if j.val < 65 then
      (-37550739540565214812093963558533642942676992000000000:ℤ)
    else
      (-751014790811304296241879271170672858853539840000000000:ℤ)))
    else
      (if j.val < 67 then
      (-14419483983577042487844082006476918889987964928000000000:ℤ)
    else
      (if j.val < 68 then
      (-269163701026771459773089530787569152613108678656000000000:ℤ)
    else
      (-4921850533060963835850779991544121647782558695424000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-88593309595097349045314039847794189660086056517632000000000:ℤ)
    else
      (if j.val < 71 then
      (-1574992170579508427472249597294118927290418782535680000000000:ℤ)
    else
      (-27719862202199348323511592912376493120311370572627968000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (0:ℤ)
    else
      (-9167661020645804397483877821907627671552000000000:ℤ))
    else
      (if j.val < 75 then
      (-293365152660665740719484090301044085489664000000000:ℤ)
    else
      (-7040763663855977777267618167225058051751936000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (0:ℤ)
    else
      (if j.val < 78 then
      (15108966029735762351442834631698619243631629458997248000000000000:ℤ)
    else
      (483486912951544395246170708214355815796212142687911936000000000000:ℤ)))
    else
      (if j.val < 80 then
      (11603685910837065485908096997144539579109091424509886464000000000000:ℤ)
    else
      (if j.val < 81 then
      (247545299431190730366039402605750177687660617056210911232000000000000:ℤ)
    else
      (4950905988623814607320788052115003553753212341124218224640000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (95057394981577240460559130600608068232061676949584989913088000000000000:ℤ)
    else
      (if j.val < 84 then
      (1774404706322775155263770437878017273665151303058919811710976000000000000:ℤ)
    else
      (32446257487045031410537516578340887289877052398791676557000704000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (584032634766810565389675298410135971217786943178250178026012672000000000000:ℤ)
    else
      (10382802395854410051372005305069083932760656767613336498240225280000000000000:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (60435864118943049405771338526794476974526517835988992000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1933947651806177580984682832857423263184848570751647744000000000000:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (-99602659380016337790421225989406743622645938094606345790772215808000000000000000:ℤ)))
    else
      (if j.val < 93 then
      (-3187285100160522809293479231661015795924670019027403065304710905856000000000000000:ℤ)
    else
      (if j.val < 94 then
      (-76494842403852547423043501559864379102192080456657673567313061740544000000000000000:ℤ)
    else
      (-1631889971282187678358261366610440087513431049742030369436011983798272000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-32637799425643753567165227332208801750268620994840607388720239675965440000000000000000:ℤ)
    else
      (if j.val < 97 then
      (-626645748972360068489572364778408993605157523100939661863428601778536448000000000000000:ℤ)
    else
      (-11697387314150721278472017475863634547296273764550873688117333899866013696000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-213895082315898903377774033844363603150560434551787404582716962740407107584000000000000000:ℤ)
    else
      (-3850111481686180260799932609198544856710087821932173282488905329327327936512000000000000000:ℤ))
    else
      (if j.val < 101 then
      (0:ℤ)
    else
      (-398410637520065351161684903957626974490583752378425383163088863232000000000000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK19L3D8
