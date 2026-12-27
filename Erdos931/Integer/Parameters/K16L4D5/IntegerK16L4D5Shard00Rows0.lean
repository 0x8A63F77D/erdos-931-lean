module
public import Erdos931.Integer.IntegerPermutationChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 16+4, integer slope 5: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 102→Col 4 := fun i =>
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
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩))
    else
      (if i.val < 16 then
      ⟨4,2,0,by decide⟩
    else
      (if i.val < 17 then
      ⟨6,2,0,by decide⟩
    else
      ⟨8,2,0,by decide⟩)))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      ⟨10,2,0,by decide⟩
    else
      (if i.val < 20 then
      ⟨12,2,0,by decide⟩
    else
      ⟨14,2,0,by decide⟩))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      ⟨0,4,0,by decide⟩
    else
      ⟨2,4,0,by decide⟩)
    else
      (if i.val < 24 then
      ⟨4,4,0,by decide⟩
    else
      ⟨1,1,1,by decide⟩)))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      ⟨3,1,1,by decide⟩
    else
      (if i.val < 27 then
      ⟨5,1,1,by decide⟩
    else
      ⟨7,1,1,by decide⟩))
    else
      (if i.val < 29 then
      ⟨9,1,1,by decide⟩
    else
      (if i.val < 30 then
      ⟨11,1,1,by decide⟩
    else
      ⟨13,1,1,by decide⟩)))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      ⟨15,1,1,by decide⟩
    else
      (if i.val < 33 then
      ⟨17,1,1,by decide⟩
    else
      ⟨19,1,1,by decide⟩))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      ⟨1,3,1,by decide⟩
    else
      ⟨3,3,1,by decide⟩)
    else
      (if i.val < 37 then
      ⟨5,3,1,by decide⟩
    else
      ⟨7,3,1,by decide⟩))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      ⟨9,3,1,by decide⟩
    else
      (if i.val < 40 then
      ⟨0,0,2,by decide⟩
    else
      ⟨2,0,2,by decide⟩))
    else
      (if i.val < 42 then
      ⟨4,0,2,by decide⟩
    else
      (if i.val < 43 then
      ⟨6,0,2,by decide⟩
    else
      ⟨8,0,2,by decide⟩)))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      ⟨10,0,2,by decide⟩
    else
      (if i.val < 46 then
      ⟨12,0,2,by decide⟩
    else
      ⟨14,0,2,by decide⟩))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      ⟨16,0,2,by decide⟩
    else
      ⟨18,0,2,by decide⟩)
    else
      (if i.val < 50 then
      ⟨20,0,2,by decide⟩
    else
      ⟨22,0,2,by decide⟩))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      ⟨24,0,2,by decide⟩
    else
      (if i.val < 53 then
      ⟨0,2,2,by decide⟩
    else
      ⟨2,2,2,by decide⟩))
    else
      (if i.val < 55 then
      ⟨4,2,2,by decide⟩
    else
      (if i.val < 56 then
      ⟨6,2,2,by decide⟩
    else
      ⟨8,2,2,by decide⟩)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      ⟨10,2,2,by decide⟩
    else
      (if i.val < 59 then
      ⟨12,2,2,by decide⟩
    else
      ⟨14,2,2,by decide⟩))
    else
      (if i.val < 61 then
      ⟨0,4,2,by decide⟩
    else
      (if i.val < 62 then
      ⟨2,4,2,by decide⟩
    else
      ⟨4,4,2,by decide⟩))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      ⟨1,1,3,by decide⟩
    else
      (if i.val < 65 then
      ⟨3,1,3,by decide⟩
    else
      ⟨5,1,3,by decide⟩))
    else
      (if i.val < 67 then
      ⟨7,1,3,by decide⟩
    else
      (if i.val < 68 then
      ⟨9,1,3,by decide⟩
    else
      ⟨11,1,3,by decide⟩)))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      ⟨13,1,3,by decide⟩
    else
      (if i.val < 71 then
      ⟨15,1,3,by decide⟩
    else
      ⟨17,1,3,by decide⟩))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      ⟨19,1,3,by decide⟩
    else
      ⟨1,3,3,by decide⟩)
    else
      (if i.val < 75 then
      ⟨3,3,3,by decide⟩
    else
      ⟨5,3,3,by decide⟩)))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      ⟨7,3,3,by decide⟩
    else
      (if i.val < 78 then
      ⟨9,3,3,by decide⟩
    else
      ⟨0,0,4,by decide⟩))
    else
      (if i.val < 80 then
      ⟨2,0,4,by decide⟩
    else
      (if i.val < 81 then
      ⟨4,0,4,by decide⟩
    else
      ⟨6,0,4,by decide⟩)))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      ⟨8,0,4,by decide⟩
    else
      (if i.val < 84 then
      ⟨10,0,4,by decide⟩
    else
      ⟨12,0,4,by decide⟩))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      ⟨14,0,4,by decide⟩
    else
      ⟨16,0,4,by decide⟩)
    else
      (if i.val < 88 then
      ⟨18,0,4,by decide⟩
    else
      ⟨20,0,4,by decide⟩))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      ⟨22,0,4,by decide⟩
    else
      (if i.val < 91 then
      ⟨24,0,4,by decide⟩
    else
      ⟨0,2,4,by decide⟩))
    else
      (if i.val < 93 then
      ⟨2,2,4,by decide⟩
    else
      (if i.val < 94 then
      ⟨4,2,4,by decide⟩
    else
      ⟨6,2,4,by decide⟩)))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      ⟨8,2,4,by decide⟩
    else
      (if i.val < 97 then
      ⟨10,2,4,by decide⟩
    else
      ⟨12,2,4,by decide⟩))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      ⟨14,2,4,by decide⟩
    else
      ⟨0,4,4,by decide⟩)
    else
      (if i.val < 101 then
      ⟨2,4,4,by decide⟩
    else
      ⟨4,4,4,by decide⟩)))))))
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
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (1:ℤ)
    else
      (416179814400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (416179814400:ℤ)
    else
      (if j.val < 27 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ)))
    else
      (if j.val < 29 then
      (416179814400:ℤ)
    else
      (if j.val < 30 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (416179814400:ℤ)
    else
      (if j.val < 33 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ))
    else
      (if j.val < 37 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (416179814400:ℤ)
    else
      (if j.val < 40 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 42 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 43 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 46 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ))
    else
      (if j.val < 50 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 53 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 55 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 56 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 59 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 61 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 62 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 65 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ)))
    else
      (if j.val < 67 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 68 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 71 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ))
    else
      (if j.val < 75 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 78 then
      (72084690240089800580460969984000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ)))
    else
      (if j.val < 80 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (if j.val < 81 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (if j.val < 84 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ))
    else
      (if j.val < 88 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (if j.val < 91 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ)))
    else
      (if j.val < 93 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (if j.val < 94 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (if j.val < 97 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ))
    else
      (if j.val < 101 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ))))))))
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
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (1:ℤ)
    else
      (if j.val < 27 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 29 then
      (1:ℤ)
    else
      (if j.val < 30 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (1:ℤ)
    else
      (if j.val < 33 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 37 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (1:ℤ)
    else
      (if j.val < 40 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))
    else
      (if j.val < 42 then
      (832359628800:ℤ)
    else
      (if j.val < 43 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (832359628800:ℤ)
    else
      (if j.val < 46 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ))
    else
      (if j.val < 50 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (832359628800:ℤ)
    else
      (if j.val < 53 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))
    else
      (if j.val < 55 then
      (832359628800:ℤ)
    else
      (if j.val < 56 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (832359628800:ℤ)
    else
      (if j.val < 59 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))
    else
      (if j.val < 61 then
      (832359628800:ℤ)
    else
      (if j.val < 62 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (519616913742055342080000:ℤ)
    else
      (if j.val < 65 then
      (519616913742055342080000:ℤ)
    else
      (519616913742055342080000:ℤ)))
    else
      (if j.val < 67 then
      (519616913742055342080000:ℤ)
    else
      (if j.val < 68 then
      (519616913742055342080000:ℤ)
    else
      (519616913742055342080000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (519616913742055342080000:ℤ)
    else
      (if j.val < 71 then
      (519616913742055342080000:ℤ)
    else
      (519616913742055342080000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (519616913742055342080000:ℤ)
    else
      (519616913742055342080000:ℤ))
    else
      (if j.val < 75 then
      (519616913742055342080000:ℤ)
    else
      (519616913742055342080000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (519616913742055342080000:ℤ)
    else
      (if j.val < 78 then
      (519616913742055342080000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ)))
    else
      (if j.val < 80 then
      (288338760960359202321843879936000000:ℤ)
    else
      (if j.val < 81 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (288338760960359202321843879936000000:ℤ)
    else
      (if j.val < 84 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ))
    else
      (if j.val < 88 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (288338760960359202321843879936000000:ℤ)
    else
      (if j.val < 91 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ)))
    else
      (if j.val < 93 then
      (288338760960359202321843879936000000:ℤ)
    else
      (if j.val < 94 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (288338760960359202321843879936000000:ℤ)
    else
      (if j.val < 97 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ))
    else
      (if j.val < 101 then
      (288338760960359202321843879936000000:ℤ)
    else
      (288338760960359202321843879936000000:ℤ))))))))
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
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (1:ℤ)
    else
      (832359628800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (832359628800:ℤ)
    else
      (if j.val < 27 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))
    else
      (if j.val < 29 then
      (832359628800:ℤ)
    else
      (if j.val < 30 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (832359628800:ℤ)
    else
      (if j.val < 33 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ))
    else
      (if j.val < 37 then
      (832359628800:ℤ)
    else
      (832359628800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (832359628800:ℤ)
    else
      (if j.val < 40 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))
    else
      (if j.val < 42 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 43 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 46 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ))
    else
      (if j.val < 50 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 53 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))
    else
      (if j.val < 55 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 56 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 59 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))
    else
      (if j.val < 61 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 62 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (576677521920718404643687759872000000:ℤ)
    else
      (if j.val < 65 then
      (576677521920718404643687759872000000:ℤ)
    else
      (576677521920718404643687759872000000:ℤ)))
    else
      (if j.val < 67 then
      (576677521920718404643687759872000000:ℤ)
    else
      (if j.val < 68 then
      (576677521920718404643687759872000000:ℤ)
    else
      (576677521920718404643687759872000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (576677521920718404643687759872000000:ℤ)
    else
      (if j.val < 71 then
      (576677521920718404643687759872000000:ℤ)
    else
      (576677521920718404643687759872000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (576677521920718404643687759872000000:ℤ)
    else
      (576677521920718404643687759872000000:ℤ))
    else
      (if j.val < 75 then
      (576677521920718404643687759872000000:ℤ)
    else
      (576677521920718404643687759872000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (576677521920718404643687759872000000:ℤ)
    else
      (if j.val < 78 then
      (576677521920718404643687759872000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ)))
    else
      (if j.val < 80 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (if j.val < 81 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (if j.val < 84 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))
    else
      (if j.val < 88 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (if j.val < 91 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ)))
    else
      (if j.val < 93 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (if j.val < 94 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (if j.val < 97 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))
    else
      (if j.val < 101 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))))))))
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
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (1:ℤ)
    else
      (208089907200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (208089907200:ℤ)
    else
      (if j.val < 27 then
      (208089907200:ℤ)
    else
      (208089907200:ℤ)))
    else
      (if j.val < 29 then
      (208089907200:ℤ)
    else
      (if j.val < 30 then
      (208089907200:ℤ)
    else
      (208089907200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (208089907200:ℤ)
    else
      (if j.val < 33 then
      (208089907200:ℤ)
    else
      (208089907200:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (208089907200:ℤ)
    else
      (208089907200:ℤ))
    else
      (if j.val < 37 then
      (208089907200:ℤ)
    else
      (208089907200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (208089907200:ℤ)
    else
      (if j.val < 40 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))
    else
      (if j.val < 42 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 43 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 46 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ))
    else
      (if j.val < 50 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 53 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))
    else
      (if j.val < 55 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 56 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 59 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))
    else
      (if j.val < 61 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 62 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (9010586280011225072557621248000000:ℤ)
    else
      (if j.val < 65 then
      (9010586280011225072557621248000000:ℤ)
    else
      (9010586280011225072557621248000000:ℤ)))
    else
      (if j.val < 67 then
      (9010586280011225072557621248000000:ℤ)
    else
      (if j.val < 68 then
      (9010586280011225072557621248000000:ℤ)
    else
      (9010586280011225072557621248000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (9010586280011225072557621248000000:ℤ)
    else
      (if j.val < 71 then
      (9010586280011225072557621248000000:ℤ)
    else
      (9010586280011225072557621248000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (9010586280011225072557621248000000:ℤ)
    else
      (9010586280011225072557621248000000:ℤ))
    else
      (if j.val < 75 then
      (9010586280011225072557621248000000:ℤ)
    else
      (9010586280011225072557621248000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (9010586280011225072557621248000000:ℤ)
    else
      (if j.val < 78 then
      (9010586280011225072557621248000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ)))
    else
      (if j.val < 80 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (if j.val < 81 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (if j.val < 84 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ))
    else
      (if j.val < 88 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (if j.val < 91 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ)))
    else
      (if j.val < 93 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (if j.val < 94 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (if j.val < 97 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ))
    else
      (if j.val < 101 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ))))))))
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
      (2:ℤ)
    else
      (2:ℤ)))
    else
      (if j.val < 16 then
      (2:ℤ)
    else
      (if j.val < 17 then
      (2:ℤ)
    else
      (2:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2:ℤ)
    else
      (if j.val < 20 then
      (2:ℤ)
    else
      (2:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 24 then
      (4:ℤ)
    else
      (416179814400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (416179814400:ℤ)
    else
      (if j.val < 27 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ)))
    else
      (if j.val < 29 then
      (416179814400:ℤ)
    else
      (if j.val < 30 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (416179814400:ℤ)
    else
      (if j.val < 33 then
      (416179814400:ℤ)
    else
      (416179814400:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (1248539443200:ℤ)
    else
      (1248539443200:ℤ))
    else
      (if j.val < 37 then
      (1248539443200:ℤ)
    else
      (1248539443200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (1248539443200:ℤ)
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
      (346411275828036894720000:ℤ)
    else
      (346411275828036894720000:ℤ)))
    else
      (if j.val < 55 then
      (346411275828036894720000:ℤ)
    else
      (if j.val < 56 then
      (346411275828036894720000:ℤ)
    else
      (346411275828036894720000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (346411275828036894720000:ℤ)
    else
      (if j.val < 59 then
      (346411275828036894720000:ℤ)
    else
      (346411275828036894720000:ℤ)))
    else
      (if j.val < 61 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 62 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 65 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ)))
    else
      (if j.val < 67 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 68 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 71 then
      (72084690240089800580460969984000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (72084690240089800580460969984000000:ℤ)
    else
      (216254070720269401741382909952000000:ℤ))
    else
      (if j.val < 75 then
      (216254070720269401741382909952000000:ℤ)
    else
      (216254070720269401741382909952000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (216254070720269401741382909952000000:ℤ)
    else
      (if j.val < 78 then
      (216254070720269401741382909952000000:ℤ)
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
      (0:ℤ)
    else
      (60000386010404129289818517508770181939200000000:ℤ)))
    else
      (if j.val < 93 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (if j.val < 94 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (60000386010404129289818517508770181939200000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (if j.val < 97 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (60000386010404129289818517508770181939200000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (120000772020808258579637035017540363878400000000:ℤ))
    else
      (if j.val < 101 then
      (120000772020808258579637035017540363878400000000:ℤ)
    else
      (120000772020808258579637035017540363878400000000:ℤ))))))))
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
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 16 then
      (9:ℤ)
    else
      (if j.val < 17 then
      (9:ℤ)
    else
      (9:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (9:ℤ)
    else
      (if j.val < 20 then
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 24 then
      (81:ℤ)
    else
      (-416179814400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-416179814400:ℤ)
    else
      (if j.val < 27 then
      (-416179814400:ℤ)
    else
      (-416179814400:ℤ)))
    else
      (if j.val < 29 then
      (-416179814400:ℤ)
    else
      (if j.val < 30 then
      (-416179814400:ℤ)
    else
      (-416179814400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-416179814400:ℤ)
    else
      (if j.val < 33 then
      (-416179814400:ℤ)
    else
      (-416179814400:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-3745618329600:ℤ)
    else
      (-3745618329600:ℤ))
    else
      (if j.val < 37 then
      (-3745618329600:ℤ)
    else
      (-3745618329600:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-3745618329600:ℤ)
    else
      (if j.val < 40 then
      (19245070879335383040000:ℤ)
    else
      (19245070879335383040000:ℤ)))
    else
      (if j.val < 42 then
      (19245070879335383040000:ℤ)
    else
      (if j.val < 43 then
      (19245070879335383040000:ℤ)
    else
      (19245070879335383040000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (19245070879335383040000:ℤ)
    else
      (if j.val < 46 then
      (19245070879335383040000:ℤ)
    else
      (19245070879335383040000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (19245070879335383040000:ℤ)
    else
      (19245070879335383040000:ℤ))
    else
      (if j.val < 50 then
      (19245070879335383040000:ℤ)
    else
      (19245070879335383040000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (19245070879335383040000:ℤ)
    else
      (if j.val < 53 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 55 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 56 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 59 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 61 then
      (1558850741226166026240000:ℤ)
    else
      (if j.val < 62 then
      (1558850741226166026240000:ℤ)
    else
      (1558850741226166026240000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (if j.val < 65 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (-8009410026676644508940107776000000:ℤ)))
    else
      (if j.val < 67 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (if j.val < 68 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (-8009410026676644508940107776000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (if j.val < 71 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (-8009410026676644508940107776000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (-72084690240089800580460969984000000:ℤ))
    else
      (if j.val < 75 then
      (-72084690240089800580460969984000000:ℤ)
    else
      (-72084690240089800580460969984000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 78 then
      (-72084690240089800580460969984000000:ℤ)
    else
      (370372753150642773393941466103519641600000000:ℤ)))
    else
      (if j.val < 80 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (if j.val < 81 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (370372753150642773393941466103519641600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (if j.val < 84 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (370372753150642773393941466103519641600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (370372753150642773393941466103519641600000000:ℤ))
    else
      (if j.val < 88 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (370372753150642773393941466103519641600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (if j.val < 91 then
      (370372753150642773393941466103519641600000000:ℤ)
    else
      (3333354778355784960545473194931676774400000000:ℤ)))
    else
      (if j.val < 93 then
      (3333354778355784960545473194931676774400000000:ℤ)
    else
      (if j.val < 94 then
      (3333354778355784960545473194931676774400000000:ℤ)
    else
      (3333354778355784960545473194931676774400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (3333354778355784960545473194931676774400000000:ℤ)
    else
      (if j.val < 97 then
      (3333354778355784960545473194931676774400000000:ℤ)
    else
      (3333354778355784960545473194931676774400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (3333354778355784960545473194931676774400000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ))
    else
      (if j.val < 101 then
      (30000193005202064644909258754385090969600000000:ℤ)
    else
      (30000193005202064644909258754385090969600000000:ℤ))))))))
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
      (0:ℤ)
    else
      (3:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (3:ℤ)
    else
      (if j.val < 27 then
      (3:ℤ)
    else
      (3:ℤ)))
    else
      (if j.val < 29 then
      (3:ℤ)
    else
      (if j.val < 30 then
      (3:ℤ)
    else
      (3:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (3:ℤ)
    else
      (if j.val < 33 then
      (3:ℤ)
    else
      (3:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (27:ℤ)
    else
      (27:ℤ))
    else
      (if j.val < 37 then
      (27:ℤ)
    else
      (27:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (27:ℤ)
    else
      (if j.val < 40 then
      (-277453209600:ℤ)
    else
      (-277453209600:ℤ)))
    else
      (if j.val < 42 then
      (-277453209600:ℤ)
    else
      (if j.val < 43 then
      (-277453209600:ℤ)
    else
      (-277453209600:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (-277453209600:ℤ)
    else
      (if j.val < 46 then
      (-277453209600:ℤ)
    else
      (-277453209600:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-277453209600:ℤ)
    else
      (-277453209600:ℤ))
    else
      (if j.val < 50 then
      (-277453209600:ℤ)
    else
      (-277453209600:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (-277453209600:ℤ)
    else
      (if j.val < 53 then
      (-2497078886400:ℤ)
    else
      (-2497078886400:ℤ)))
    else
      (if j.val < 55 then
      (-2497078886400:ℤ)
    else
      (if j.val < 56 then
      (-2497078886400:ℤ)
    else
      (-2497078886400:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-2497078886400:ℤ)
    else
      (if j.val < 59 then
      (-2497078886400:ℤ)
    else
      (-2497078886400:ℤ)))
    else
      (if j.val < 61 then
      (-22473709977600:ℤ)
    else
      (if j.val < 62 then
      (-22473709977600:ℤ)
    else
      (-22473709977600:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 65 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 67 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 68 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (173205637914018447360000:ℤ)
    else
      (if j.val < 71 then
      (173205637914018447360000:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (173205637914018447360000:ℤ)
    else
      (1558850741226166026240000:ℤ))
    else
      (if j.val < 75 then
      (1558850741226166026240000:ℤ)
    else
      (1558850741226166026240000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (1558850741226166026240000:ℤ)
    else
      (if j.val < 78 then
      (1558850741226166026240000:ℤ)
    else
      (-10679213368902192678586810368000000:ℤ)))
    else
      (if j.val < 80 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (if j.val < 81 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (-10679213368902192678586810368000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (if j.val < 84 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (-10679213368902192678586810368000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (-10679213368902192678586810368000000:ℤ))
    else
      (if j.val < 88 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (-10679213368902192678586810368000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (if j.val < 91 then
      (-10679213368902192678586810368000000:ℤ)
    else
      (-96112920320119734107281293312000000:ℤ)))
    else
      (if j.val < 93 then
      (-96112920320119734107281293312000000:ℤ)
    else
      (if j.val < 94 then
      (-96112920320119734107281293312000000:ℤ)
    else
      (-96112920320119734107281293312000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-96112920320119734107281293312000000:ℤ)
    else
      (if j.val < 97 then
      (-96112920320119734107281293312000000:ℤ)
    else
      (-96112920320119734107281293312000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-96112920320119734107281293312000000:ℤ)
    else
      (-865016282881077606965531639808000000:ℤ))
    else
      (if j.val < 101 then
      (-865016282881077606965531639808000000:ℤ)
    else
      (-865016282881077606965531639808000000:ℤ))))))))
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
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 16 then
      (9:ℤ)
    else
      (if j.val < 17 then
      (9:ℤ)
    else
      (9:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (9:ℤ)
    else
      (if j.val < 20 then
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 24 then
      (81:ℤ)
    else
      (-832359628800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-832359628800:ℤ)
    else
      (if j.val < 27 then
      (-832359628800:ℤ)
    else
      (-832359628800:ℤ)))
    else
      (if j.val < 29 then
      (-832359628800:ℤ)
    else
      (if j.val < 30 then
      (-832359628800:ℤ)
    else
      (-832359628800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-832359628800:ℤ)
    else
      (if j.val < 33 then
      (-832359628800:ℤ)
    else
      (-832359628800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-7491236659200:ℤ)
    else
      (-7491236659200:ℤ))
    else
      (if j.val < 37 then
      (-7491236659200:ℤ)
    else
      (-7491236659200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-7491236659200:ℤ)
    else
      (if j.val < 40 then
      (76980283517341532160000:ℤ)
    else
      (76980283517341532160000:ℤ)))
    else
      (if j.val < 42 then
      (76980283517341532160000:ℤ)
    else
      (if j.val < 43 then
      (76980283517341532160000:ℤ)
    else
      (76980283517341532160000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (76980283517341532160000:ℤ)
    else
      (if j.val < 46 then
      (76980283517341532160000:ℤ)
    else
      (76980283517341532160000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (76980283517341532160000:ℤ)
    else
      (76980283517341532160000:ℤ))
    else
      (if j.val < 50 then
      (76980283517341532160000:ℤ)
    else
      (76980283517341532160000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (76980283517341532160000:ℤ)
    else
      (if j.val < 53 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))
    else
      (if j.val < 55 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 56 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 59 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))
    else
      (if j.val < 61 then
      (6235402964904664104960000:ℤ)
    else
      (if j.val < 62 then
      (6235402964904664104960000:ℤ)
    else
      (6235402964904664104960000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-64075280213413156071520862208000000:ℤ)
    else
      (if j.val < 65 then
      (-64075280213413156071520862208000000:ℤ)
    else
      (-64075280213413156071520862208000000:ℤ)))
    else
      (if j.val < 67 then
      (-64075280213413156071520862208000000:ℤ)
    else
      (if j.val < 68 then
      (-64075280213413156071520862208000000:ℤ)
    else
      (-64075280213413156071520862208000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-64075280213413156071520862208000000:ℤ)
    else
      (if j.val < 71 then
      (-64075280213413156071520862208000000:ℤ)
    else
      (-64075280213413156071520862208000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-64075280213413156071520862208000000:ℤ)
    else
      (-576677521920718404643687759872000000:ℤ))
    else
      (if j.val < 75 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (-576677521920718404643687759872000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (if j.val < 78 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (5925964050410284374303063457656314265600000000:ℤ)))
    else
      (if j.val < 80 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (if j.val < 81 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (5925964050410284374303063457656314265600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (if j.val < 84 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (5925964050410284374303063457656314265600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (5925964050410284374303063457656314265600000000:ℤ))
    else
      (if j.val < 88 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (5925964050410284374303063457656314265600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (if j.val < 91 then
      (5925964050410284374303063457656314265600000000:ℤ)
    else
      (53333676453692559368727571118906828390400000000:ℤ)))
    else
      (if j.val < 93 then
      (53333676453692559368727571118906828390400000000:ℤ)
    else
      (if j.val < 94 then
      (53333676453692559368727571118906828390400000000:ℤ)
    else
      (53333676453692559368727571118906828390400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (53333676453692559368727571118906828390400000000:ℤ)
    else
      (if j.val < 97 then
      (53333676453692559368727571118906828390400000000:ℤ)
    else
      (53333676453692559368727571118906828390400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (53333676453692559368727571118906828390400000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))
    else
      (if j.val < 101 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))))))))
def rowRow8 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 16 then
      (9:ℤ)
    else
      (if j.val < 17 then
      (9:ℤ)
    else
      (9:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (9:ℤ)
    else
      (if j.val < 20 then
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 24 then
      (81:ℤ)
    else
      (-208089907200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-208089907200:ℤ)
    else
      (if j.val < 27 then
      (-208089907200:ℤ)
    else
      (-208089907200:ℤ)))
    else
      (if j.val < 29 then
      (-208089907200:ℤ)
    else
      (if j.val < 30 then
      (-208089907200:ℤ)
    else
      (-208089907200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-208089907200:ℤ)
    else
      (if j.val < 33 then
      (-208089907200:ℤ)
    else
      (-208089907200:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-1872809164800:ℤ)
    else
      (-1872809164800:ℤ))
    else
      (if j.val < 37 then
      (-1872809164800:ℤ)
    else
      (-1872809164800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-1872809164800:ℤ)
    else
      (if j.val < 40 then
      (4811267719833845760000:ℤ)
    else
      (4811267719833845760000:ℤ)))
    else
      (if j.val < 42 then
      (4811267719833845760000:ℤ)
    else
      (if j.val < 43 then
      (4811267719833845760000:ℤ)
    else
      (4811267719833845760000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (4811267719833845760000:ℤ)
    else
      (if j.val < 46 then
      (4811267719833845760000:ℤ)
    else
      (4811267719833845760000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (4811267719833845760000:ℤ)
    else
      (4811267719833845760000:ℤ))
    else
      (if j.val < 50 then
      (4811267719833845760000:ℤ)
    else
      (4811267719833845760000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (4811267719833845760000:ℤ)
    else
      (if j.val < 53 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))
    else
      (if j.val < 55 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 56 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (43301409478504611840000:ℤ)
    else
      (if j.val < 59 then
      (43301409478504611840000:ℤ)
    else
      (43301409478504611840000:ℤ)))
    else
      (if j.val < 61 then
      (389712685306541506560000:ℤ)
    else
      (if j.val < 62 then
      (389712685306541506560000:ℤ)
    else
      (389712685306541506560000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-1001176253334580563617513472000000:ℤ)
    else
      (if j.val < 65 then
      (-1001176253334580563617513472000000:ℤ)
    else
      (-1001176253334580563617513472000000:ℤ)))
    else
      (if j.val < 67 then
      (-1001176253334580563617513472000000:ℤ)
    else
      (if j.val < 68 then
      (-1001176253334580563617513472000000:ℤ)
    else
      (-1001176253334580563617513472000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-1001176253334580563617513472000000:ℤ)
    else
      (if j.val < 71 then
      (-1001176253334580563617513472000000:ℤ)
    else
      (-1001176253334580563617513472000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-1001176253334580563617513472000000:ℤ)
    else
      (-9010586280011225072557621248000000:ℤ))
    else
      (if j.val < 75 then
      (-9010586280011225072557621248000000:ℤ)
    else
      (-9010586280011225072557621248000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-9010586280011225072557621248000000:ℤ)
    else
      (if j.val < 78 then
      (-9010586280011225072557621248000000:ℤ)
    else
      (23148297071915173337121341631469977600000000:ℤ)))
    else
      (if j.val < 80 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (if j.val < 81 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (23148297071915173337121341631469977600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (if j.val < 84 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (23148297071915173337121341631469977600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (23148297071915173337121341631469977600000000:ℤ))
    else
      (if j.val < 88 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (23148297071915173337121341631469977600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (if j.val < 91 then
      (23148297071915173337121341631469977600000000:ℤ)
    else
      (208334673647236560034092074683229798400000000:ℤ)))
    else
      (if j.val < 93 then
      (208334673647236560034092074683229798400000000:ℤ)
    else
      (if j.val < 94 then
      (208334673647236560034092074683229798400000000:ℤ)
    else
      (208334673647236560034092074683229798400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (208334673647236560034092074683229798400000000:ℤ)
    else
      (if j.val < 97 then
      (208334673647236560034092074683229798400000000:ℤ)
    else
      (208334673647236560034092074683229798400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (208334673647236560034092074683229798400000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ))
    else
      (if j.val < 101 then
      (1875012062825129040306828672149068185600000000:ℤ)
    else
      (1875012062825129040306828672149068185600000000:ℤ))))))))
def rowRow9 (j : Fin 102) : ℤ :=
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
      (6:ℤ)
    else
      (6:ℤ)))
    else
      (if j.val < 16 then
      (6:ℤ)
    else
      (if j.val < 17 then
      (6:ℤ)
    else
      (6:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (6:ℤ)
    else
      (if j.val < 20 then
      (6:ℤ)
    else
      (6:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (108:ℤ)
    else
      (108:ℤ))
    else
      (if j.val < 24 then
      (108:ℤ)
    else
      (-138726604800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-138726604800:ℤ)
    else
      (if j.val < 27 then
      (-138726604800:ℤ)
    else
      (-138726604800:ℤ)))
    else
      (if j.val < 29 then
      (-138726604800:ℤ)
    else
      (if j.val < 30 then
      (-138726604800:ℤ)
    else
      (-138726604800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-138726604800:ℤ)
    else
      (if j.val < 33 then
      (-138726604800:ℤ)
    else
      (-138726604800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-3745618329600:ℤ)
    else
      (-3745618329600:ℤ))
    else
      (if j.val < 37 then
      (-3745618329600:ℤ)
    else
      (-3745618329600:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-3745618329600:ℤ)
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
      (115470425276012298240000:ℤ)
    else
      (115470425276012298240000:ℤ)))
    else
      (if j.val < 55 then
      (115470425276012298240000:ℤ)
    else
      (if j.val < 56 then
      (115470425276012298240000:ℤ)
    else
      (115470425276012298240000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (115470425276012298240000:ℤ)
    else
      (if j.val < 59 then
      (115470425276012298240000:ℤ)
    else
      (115470425276012298240000:ℤ)))
    else
      (if j.val < 61 then
      (2078467654968221368320000:ℤ)
    else
      (if j.val < 62 then
      (2078467654968221368320000:ℤ)
    else
      (2078467654968221368320000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-2669803342225548169646702592000000:ℤ)
    else
      (if j.val < 65 then
      (-2669803342225548169646702592000000:ℤ)
    else
      (-2669803342225548169646702592000000:ℤ)))
    else
      (if j.val < 67 then
      (-2669803342225548169646702592000000:ℤ)
    else
      (if j.val < 68 then
      (-2669803342225548169646702592000000:ℤ)
    else
      (-2669803342225548169646702592000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-2669803342225548169646702592000000:ℤ)
    else
      (if j.val < 71 then
      (-2669803342225548169646702592000000:ℤ)
    else
      (-2669803342225548169646702592000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-2669803342225548169646702592000000:ℤ)
    else
      (-72084690240089800580460969984000000:ℤ))
    else
      (if j.val < 75 then
      (-72084690240089800580460969984000000:ℤ)
    else
      (-72084690240089800580460969984000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 78 then
      (-72084690240089800580460969984000000:ℤ)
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
      (0:ℤ)
    else
      (2222236518903856640363648796621117849600000000:ℤ)))
    else
      (if j.val < 93 then
      (2222236518903856640363648796621117849600000000:ℤ)
    else
      (if j.val < 94 then
      (2222236518903856640363648796621117849600000000:ℤ)
    else
      (2222236518903856640363648796621117849600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (2222236518903856640363648796621117849600000000:ℤ)
    else
      (if j.val < 97 then
      (2222236518903856640363648796621117849600000000:ℤ)
    else
      (2222236518903856640363648796621117849600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (2222236518903856640363648796621117849600000000:ℤ)
    else
      (40000257340269419526545678339180121292800000000:ℤ))
    else
      (if j.val < 101 then
      (40000257340269419526545678339180121292800000000:ℤ)
    else
      (40000257340269419526545678339180121292800000000:ℤ))))))))
def rowRow10 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (0:ℤ)
    else
      (2:ℤ)))
    else
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (6:ℤ)
    else
      (8:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (10:ℤ)
    else
      (if j.val < 20 then
      (12:ℤ)
    else
      (14:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 24 then
      (4:ℤ)
    else
      (416179814400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (1248539443200:ℤ)
    else
      (if j.val < 27 then
      (2080899072000:ℤ)
    else
      (2913258700800:ℤ)))
    else
      (if j.val < 29 then
      (3745618329600:ℤ)
    else
      (if j.val < 30 then
      (4577977958400:ℤ)
    else
      (5410337587200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (6242697216000:ℤ)
    else
      (if j.val < 33 then
      (7075056844800:ℤ)
    else
      (7907416473600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (416179814400:ℤ)
    else
      (1248539443200:ℤ))
    else
      (if j.val < 37 then
      (2080899072000:ℤ)
    else
      (2913258700800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (3745618329600:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (346411275828036894720000:ℤ)))
    else
      (if j.val < 42 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 43 then
      (1039233827484110684160000:ℤ)
    else
      (1385645103312147578880000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1732056379140184473600000:ℤ)
    else
      (if j.val < 46 then
      (2078467654968221368320000:ℤ)
    else
      (2424878930796258263040000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (2771290206624295157760000:ℤ)
    else
      (3117701482452332052480000:ℤ))
    else
      (if j.val < 50 then
      (3464112758280368947200000:ℤ)
    else
      (3810524034108405841920000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (4156935309936442736640000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (346411275828036894720000:ℤ)))
    else
      (if j.val < 55 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 56 then
      (1039233827484110684160000:ℤ)
    else
      (1385645103312147578880000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1732056379140184473600000:ℤ)
    else
      (if j.val < 59 then
      (2078467654968221368320000:ℤ)
    else
      (2424878930796258263040000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (346411275828036894720000:ℤ)
    else
      (692822551656073789440000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (72084690240089800580460969984000000:ℤ)
    else
      (if j.val < 65 then
      (216254070720269401741382909952000000:ℤ)
    else
      (360423451200449002902304849920000000:ℤ)))
    else
      (if j.val < 67 then
      (504592831680628604063226789888000000:ℤ)
    else
      (if j.val < 68 then
      (648762212160808205224148729856000000:ℤ)
    else
      (792931592640987806385070669824000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (937100973121167407545992609792000000:ℤ)
    else
      (if j.val < 71 then
      (1081270353601347008706914549760000000:ℤ)
    else
      (1225439734081526609867836489728000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (1369609114561706211028758429696000000:ℤ)
    else
      (72084690240089800580460969984000000:ℤ))
    else
      (if j.val < 75 then
      (216254070720269401741382909952000000:ℤ)
    else
      (360423451200449002902304849920000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (504592831680628604063226789888000000:ℤ)
    else
      (if j.val < 78 then
      (648762212160808205224148729856000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (if j.val < 81 then
      (120000772020808258579637035017540363878400000000:ℤ)
    else
      (180001158031212387869455552526310545817600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (240001544041616517159274070035080727756800000000:ℤ)
    else
      (if j.val < 84 then
      (300001930052020646449092587543850909696000000000:ℤ)
    else
      (360002316062424775738911105052621091635200000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (420002702072828905028729622561391273574400000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))
    else
      (if j.val < 88 then
      (540003474093637163608366657578931637452800000000:ℤ)
    else
      (600003860104041292898185175087701819392000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (660004246114445422188003692596472001331200000000:ℤ)
    else
      (if j.val < 91 then
      (720004632124849551477822210105242183270400000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (if j.val < 94 then
      (120000772020808258579637035017540363878400000000:ℤ)
    else
      (180001158031212387869455552526310545817600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (240001544041616517159274070035080727756800000000:ℤ)
    else
      (if j.val < 97 then
      (300001930052020646449092587543850909696000000000:ℤ)
    else
      (360002316062424775738911105052621091635200000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (420002702072828905028729622561391273574400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (120000772020808258579637035017540363878400000000:ℤ))))))))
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
      (0:ℤ)
    else
      (18:ℤ)))
    else
      (if j.val < 16 then
      (36:ℤ)
    else
      (if j.val < 17 then
      (54:ℤ)
    else
      (72:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (90:ℤ)
    else
      (if j.val < 20 then
      (108:ℤ)
    else
      (126:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (162:ℤ))
    else
      (if j.val < 24 then
      (324:ℤ)
    else
      (-416179814400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-1248539443200:ℤ)
    else
      (if j.val < 27 then
      (-2080899072000:ℤ)
    else
      (-2913258700800:ℤ)))
    else
      (if j.val < 29 then
      (-3745618329600:ℤ)
    else
      (if j.val < 30 then
      (-4577977958400:ℤ)
    else
      (-5410337587200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-6242697216000:ℤ)
    else
      (if j.val < 33 then
      (-7075056844800:ℤ)
    else
      (-7907416473600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-3745618329600:ℤ)
    else
      (-11236854988800:ℤ))
    else
      (if j.val < 37 then
      (-18728091648000:ℤ)
    else
      (-26219328307200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-33710564966400:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (38490141758670766080000:ℤ)))
    else
      (if j.val < 42 then
      (76980283517341532160000:ℤ)
    else
      (if j.val < 43 then
      (115470425276012298240000:ℤ)
    else
      (153960567034683064320000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (192450708793353830400000:ℤ)
    else
      (if j.val < 46 then
      (230940850552024596480000:ℤ)
    else
      (269430992310695362560000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (307921134069366128640000:ℤ)
    else
      (346411275828036894720000:ℤ))
    else
      (if j.val < 50 then
      (384901417586707660800000:ℤ)
    else
      (423391559345378426880000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (461881701104049192960000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (346411275828036894720000:ℤ)))
    else
      (if j.val < 55 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 56 then
      (1039233827484110684160000:ℤ)
    else
      (1385645103312147578880000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1732056379140184473600000:ℤ)
    else
      (if j.val < 59 then
      (2078467654968221368320000:ℤ)
    else
      (2424878930796258263040000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (3117701482452332052480000:ℤ)
    else
      (6235402964904664104960000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-8009410026676644508940107776000000:ℤ)
    else
      (if j.val < 65 then
      (-24028230080029933526820323328000000:ℤ)
    else
      (-40047050133383222544700538880000000:ℤ)))
    else
      (if j.val < 67 then
      (-56065870186736511562580754432000000:ℤ)
    else
      (if j.val < 68 then
      (-72084690240089800580460969984000000:ℤ)
    else
      (-88103510293443089598341185536000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-104122330346796378616221401088000000:ℤ)
    else
      (if j.val < 71 then
      (-120141150400149667634101616640000000:ℤ)
    else
      (-136159970453502956651981832192000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-152178790506856245669862047744000000:ℤ)
    else
      (-72084690240089800580460969984000000:ℤ))
    else
      (if j.val < 75 then
      (-216254070720269401741382909952000000:ℤ)
    else
      (-360423451200449002902304849920000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-504592831680628604063226789888000000:ℤ)
    else
      (if j.val < 78 then
      (-648762212160808205224148729856000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (740745506301285546787882932207039283200000000:ℤ)
    else
      (if j.val < 81 then
      (1481491012602571093575765864414078566400000000:ℤ)
    else
      (2222236518903856640363648796621117849600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (2962982025205142187151531728828157132800000000:ℤ)
    else
      (if j.val < 84 then
      (3703727531506427733939414661035196416000000000:ℤ)
    else
      (4444473037807713280727297593242235699200000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (5185218544108998827515180525449274982400000000:ℤ)
    else
      (5925964050410284374303063457656314265600000000:ℤ))
    else
      (if j.val < 88 then
      (6666709556711569921090946389863353548800000000:ℤ)
    else
      (7407455063012855467878829322070392832000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (8148200569314141014666712254277432115200000000:ℤ)
    else
      (if j.val < 91 then
      (8888946075615426561454595186484471398400000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (6666709556711569921090946389863353548800000000:ℤ)
    else
      (if j.val < 94 then
      (13333419113423139842181892779726707097600000000:ℤ)
    else
      (20000128670134709763272839169590060646400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (26666838226846279684363785559453414195200000000:ℤ)
    else
      (if j.val < 97 then
      (33333547783557849605454731949316767744000000000:ℤ)
    else
      (40000257340269419526545678339180121292800000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (46666966896980989447636624729043474841600000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (60000386010404129289818517508770181939200000000:ℤ)
    else
      (120000772020808258579637035017540363878400000000:ℤ))))))))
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
      (1:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 16 then
      (81:ℤ)
    else
      (if j.val < 17 then
      (729:ℤ)
    else
      (6561:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (59049:ℤ)
    else
      (if j.val < 20 then
      (531441:ℤ)
    else
      (4782969:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 24 then
      (81:ℤ)
    else
      (-1605264998400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-14447384985600:ℤ)
    else
      (if j.val < 27 then
      (-130026464870400:ℤ)
    else
      (-1170238183833600:ℤ)))
    else
      (if j.val < 29 then
      (-10532143654502400:ℤ)
    else
      (if j.val < 30 then
      (-94789292890521600:ℤ)
    else
      (-853103636014694400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-7677932724132249600:ℤ)
    else
      (if j.val < 33 then
      (-69101394517190246400:ℤ)
    else
      (-621912550654712217600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-1605264998400:ℤ)
    else
      (-14447384985600:ℤ))
    else
      (if j.val < 37 then
      (-130026464870400:ℤ)
    else
      (-1170238183833600:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-10532143654502400:ℤ)
    else
      (if j.val < 40 then
      (286319523898683555840000:ℤ)
    else
      (2576875715088152002560000:ℤ)))
    else
      (if j.val < 42 then
      (23191881435793368023040000:ℤ)
    else
      (if j.val < 43 then
      (208726932922140312207360000:ℤ)
    else
      (1878542396299262809866240000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (16906881566693365288796160000:ℤ)
    else
      (if j.val < 46 then
      (152161934100240287599165440000:ℤ)
    else
      (1369457406902162588392488960000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (12325116662119463295532400640000:ℤ)
    else
      (110926049959075169659791605760000:ℤ))
    else
      (if j.val < 50 then
      (998334449631676526938124451840000:ℤ)
    else
      (8985010046685088742443120066560000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (80865090420165798681988080599040000:ℤ)
    else
      (if j.val < 53 then
      (286319523898683555840000:ℤ)
    else
      (2576875715088152002560000:ℤ)))
    else
      (if j.val < 55 then
      (23191881435793368023040000:ℤ)
    else
      (if j.val < 56 then
      (208726932922140312207360000:ℤ)
    else
      (1878542396299262809866240000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (16906881566693365288796160000:ℤ)
    else
      (if j.val < 59 then
      (152161934100240287599165440000:ℤ)
    else
      (1369457406902162588392488960000:ℤ)))
    else
      (if j.val < 61 then
      (286319523898683555840000:ℤ)
    else
      (if j.val < 62 then
      (2576875715088152002560000:ℤ)
    else
      (23191881435793368023040000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-459618710073109020027603910656000000:ℤ)
    else
      (if j.val < 65 then
      (-4136568390657981180248435195904000000:ℤ)
    else
      (-37229115515921830622235916763136000000:ℤ)))
    else
      (if j.val < 67 then
      (-335062039643296475600123250868224000000:ℤ)
    else
      (if j.val < 68 then
      (-3015558356789668280401109257814016000000:ℤ)
    else
      (-27140025211107014523609983320326144000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-244260226899963130712489849882935296000000:ℤ)
    else
      (if j.val < 71 then
      (-2198342042099668176412408648946417664000000:ℤ)
    else
      (-19785078378897013587711677840517758976000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-178065705410073122289405100564659830784000000:ℤ)
    else
      (-459618710073109020027603910656000000:ℤ))
    else
      (if j.val < 75 then
      (-4136568390657981180248435195904000000:ℤ)
    else
      (-37229115515921830622235916763136000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-335062039643296475600123250868224000000:ℤ)
    else
      (if j.val < 78 then
      (-3015558356789668280401109257814016000000:ℤ)
    else
      (81978869765568823879737462177226398105600000000:ℤ)))
    else
      (if j.val < 80 then
      (737809827890119414917637159595037582950400000000:ℤ)
    else
      (if j.val < 81 then
      (6640288451011074734258734436355338246553600000000:ℤ)
    else
      (59762596059099672608328609927198044218982400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (537863364531897053474957489344782397970841600000000:ℤ)
    else
      (if j.val < 84 then
      (4840770280787073481274617404103041581737574400000000:ℤ)
    else
      (43566932527083661331471556636927374235638169600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (392102392743752951983244009732346368120743526400000000:ℤ)
    else
      (3528921534693776567849196087591117313086691737600000000:ℤ))
    else
      (if j.val < 88 then
      (31760293812243989110642764788320055817780225638400000000:ℤ)
    else
      (285842644310195901995784883094880502360022030745600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (2572583798791763117962063947853924521240198276710400000000:ℤ)
    else
      (if j.val < 91 then
      (23153254189125868061658575530685320691161784490393600000000:ℤ)
    else
      (81978869765568823879737462177226398105600000000:ℤ)))
    else
      (if j.val < 93 then
      (737809827890119414917637159595037582950400000000:ℤ)
    else
      (if j.val < 94 then
      (6640288451011074734258734436355338246553600000000:ℤ)
    else
      (59762596059099672608328609927198044218982400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (537863364531897053474957489344782397970841600000000:ℤ)
    else
      (if j.val < 97 then
      (4840770280787073481274617404103041581737574400000000:ℤ)
    else
      (43566932527083661331471556636927374235638169600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (392102392743752951983244009732346368120743526400000000:ℤ)
    else
      (81978869765568823879737462177226398105600000000:ℤ))
    else
      (if j.val < 101 then
      (737809827890119414917637159595037582950400000000:ℤ)
    else
      (6640288451011074734258734436355338246553600000000:ℤ))))))))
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
      (0:ℤ)
    else
      (3:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (27:ℤ)
    else
      (if j.val < 27 then
      (243:ℤ)
    else
      (2187:ℤ)))
    else
      (if j.val < 29 then
      (19683:ℤ)
    else
      (if j.val < 30 then
      (177147:ℤ)
    else
      (1594323:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (14348907:ℤ)
    else
      (if j.val < 33 then
      (129140163:ℤ)
    else
      (1162261467:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3:ℤ)
    else
      (27:ℤ))
    else
      (if j.val < 37 then
      (243:ℤ)
    else
      (2187:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (19683:ℤ)
    else
      (if j.val < 40 then
      (-1070176665600:ℤ)
    else
      (-9631589990400:ℤ)))
    else
      (if j.val < 42 then
      (-86684309913600:ℤ)
    else
      (if j.val < 43 then
      (-780158789222400:ℤ)
    else
      (-7021429103001600:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (-63192861927014400:ℤ)
    else
      (if j.val < 46 then
      (-568735757343129600:ℤ)
    else
      (-5118621816088166400:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-46067596344793497600:ℤ)
    else
      (-414608367103141478400:ℤ))
    else
      (if j.val < 50 then
      (-3731475303928273305600:ℤ)
    else
      (-33583277735354459750400:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (-302249499618190137753600:ℤ)
    else
      (if j.val < 53 then
      (-1070176665600:ℤ)
    else
      (-9631589990400:ℤ)))
    else
      (if j.val < 55 then
      (-86684309913600:ℤ)
    else
      (if j.val < 56 then
      (-780158789222400:ℤ)
    else
      (-7021429103001600:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-63192861927014400:ℤ)
    else
      (if j.val < 59 then
      (-568735757343129600:ℤ)
    else
      (-5118621816088166400:ℤ)))
    else
      (if j.val < 61 then
      (-1070176665600:ℤ)
    else
      (if j.val < 62 then
      (-9631589990400:ℤ)
    else
      (-86684309913600:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (2576875715088152002560000:ℤ)
    else
      (if j.val < 65 then
      (23191881435793368023040000:ℤ)
    else
      (208726932922140312207360000:ℤ)))
    else
      (if j.val < 67 then
      (1878542396299262809866240000:ℤ)
    else
      (if j.val < 68 then
      (16906881566693365288796160000:ℤ)
    else
      (152161934100240287599165440000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (1369457406902162588392488960000:ℤ)
    else
      (if j.val < 71 then
      (12325116662119463295532400640000:ℤ)
    else
      (110926049959075169659791605760000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (998334449631676526938124451840000:ℤ)
    else
      (2576875715088152002560000:ℤ))
    else
      (if j.val < 75 then
      (23191881435793368023040000:ℤ)
    else
      (208726932922140312207360000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (1878542396299262809866240000:ℤ)
    else
      (if j.val < 78 then
      (16906881566693365288796160000:ℤ)
    else
      (-612824946764145360036805214208000000:ℤ)))
    else
      (if j.val < 80 then
      (-5515424520877308240331246927872000000:ℤ)
    else
      (if j.val < 81 then
      (-49638820687895774162981222350848000000:ℤ)
    else
      (-446749386191061967466831001157632000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (-4020744475719557707201479010418688000000:ℤ)
    else
      (if j.val < 84 then
      (-36186700281476019364813311093768192000000:ℤ)
    else
      (-325680302533284174283319799843913728000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (-2931122722799557568549878198595223552000000:ℤ)
    else
      (-26380104505196018116948903787357011968000000:ℤ))
    else
      (if j.val < 88 then
      (-237420940546764163052540134086213107712000000:ℤ)
    else
      (-2136788464920877467472861206775917969408000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (-19231096184287897207255750860983261724672000000:ℤ)
    else
      (if j.val < 91 then
      (-173079865658591074865301757748849355522048000000:ℤ)
    else
      (-612824946764145360036805214208000000:ℤ)))
    else
      (if j.val < 93 then
      (-5515424520877308240331246927872000000:ℤ)
    else
      (if j.val < 94 then
      (-49638820687895774162981222350848000000:ℤ)
    else
      (-446749386191061967466831001157632000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-4020744475719557707201479010418688000000:ℤ)
    else
      (if j.val < 97 then
      (-36186700281476019364813311093768192000000:ℤ)
    else
      (-325680302533284174283319799843913728000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-2931122722799557568549878198595223552000000:ℤ)
    else
      (-612824946764145360036805214208000000:ℤ))
    else
      (if j.val < 101 then
      (-5515424520877308240331246927872000000:ℤ)
    else
      (-49638820687895774162981222350848000000:ℤ))))))))
def rowRow14 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (1:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 16 then
      (81:ℤ)
    else
      (if j.val < 17 then
      (729:ℤ)
    else
      (6561:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (59049:ℤ)
    else
      (if j.val < 20 then
      (531441:ℤ)
    else
      (4782969:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 24 then
      (81:ℤ)
    else
      (-3210529996800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-28894769971200:ℤ)
    else
      (if j.val < 27 then
      (-260052929740800:ℤ)
    else
      (-2340476367667200:ℤ)))
    else
      (if j.val < 29 then
      (-21064287309004800:ℤ)
    else
      (if j.val < 30 then
      (-189578585781043200:ℤ)
    else
      (-1706207272029388800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-15355865448264499200:ℤ)
    else
      (if j.val < 33 then
      (-138202789034380492800:ℤ)
    else
      (-1243825101309424435200:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-3210529996800:ℤ)
    else
      (-28894769971200:ℤ))
    else
      (if j.val < 37 then
      (-260052929740800:ℤ)
    else
      (-2340476367667200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-21064287309004800:ℤ)
    else
      (if j.val < 40 then
      (1145278095594734223360000:ℤ)
    else
      (10307502860352608010240000:ℤ)))
    else
      (if j.val < 42 then
      (92767525743173472092160000:ℤ)
    else
      (if j.val < 43 then
      (834907731688561248829440000:ℤ)
    else
      (7514169585197051239464960000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (67627526266773461155184640000:ℤ)
    else
      (if j.val < 46 then
      (608647736400961150396661760000:ℤ)
    else
      (5477829627608650353569955840000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (49300466648477853182129602560000:ℤ)
    else
      (443704199836300678639166423040000:ℤ))
    else
      (if j.val < 50 then
      (3993337798526706107752497807360000:ℤ)
    else
      (35940040186740354969772480266240000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (323460361680663194727952322396160000:ℤ)
    else
      (if j.val < 53 then
      (1145278095594734223360000:ℤ)
    else
      (10307502860352608010240000:ℤ)))
    else
      (if j.val < 55 then
      (92767525743173472092160000:ℤ)
    else
      (if j.val < 56 then
      (834907731688561248829440000:ℤ)
    else
      (7514169585197051239464960000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (67627526266773461155184640000:ℤ)
    else
      (if j.val < 59 then
      (608647736400961150396661760000:ℤ)
    else
      (5477829627608650353569955840000:ℤ)))
    else
      (if j.val < 61 then
      (1145278095594734223360000:ℤ)
    else
      (if j.val < 62 then
      (10307502860352608010240000:ℤ)
    else
      (92767525743173472092160000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-3676949680584872160220831285248000000:ℤ)
    else
      (if j.val < 65 then
      (-33092547125263849441987481567232000000:ℤ)
    else
      (-297832924127374644977887334105088000000:ℤ)))
    else
      (if j.val < 67 then
      (-2680496317146371804800986006945792000000:ℤ)
    else
      (if j.val < 68 then
      (-24124466854317346243208874062512128000000:ℤ)
    else
      (-217120201688856116188879866562609152000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-1954081815199705045699918799063482368000000:ℤ)
    else
      (if j.val < 71 then
      (-17586736336797345411299269191571341312000000:ℤ)
    else
      (-158280627031176108701693422724142071808000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-1424525643280584978315240804517278646272000000:ℤ)
    else
      (-3676949680584872160220831285248000000:ℤ))
    else
      (if j.val < 75 then
      (-33092547125263849441987481567232000000:ℤ)
    else
      (-297832924127374644977887334105088000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-2680496317146371804800986006945792000000:ℤ)
    else
      (if j.val < 78 then
      (-24124466854317346243208874062512128000000:ℤ)
    else
      (1311661916249101182075799394835622369689600000000:ℤ)))
    else
      (if j.val < 80 then
      (11804957246241910638682194553520601327206400000000:ℤ)
    else
      (if j.val < 81 then
      (106244615216177195748139750981685411944857600000000:ℤ)
    else
      (956201536945594761733257758835168707503718400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (8605813832510352855599319829516518367533465600000000:ℤ)
    else
      (if j.val < 84 then
      (77452324492593175700393878465648665307801190400000000:ℤ)
    else
      (697070920433338581303544906190837987770210713600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (6273638283900047231731904155717541889931896422400000000:ℤ)
    else
      (56462744555100425085587137401457877009387067801600000000:ℤ))
    else
      (if j.val < 88 then
      (508164700995903825770284236613120893084483610214400000000:ℤ)
    else
      (4573482308963134431932558129518088037760352491929600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (41161340780668209887393023165662792339843172427366400000000:ℤ)
    else
      (if j.val < 91 then
      (370452067026013888986537208490965131058588551846297600000000:ℤ)
    else
      (1311661916249101182075799394835622369689600000000:ℤ)))
    else
      (if j.val < 93 then
      (11804957246241910638682194553520601327206400000000:ℤ)
    else
      (if j.val < 94 then
      (106244615216177195748139750981685411944857600000000:ℤ)
    else
      (956201536945594761733257758835168707503718400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (8605813832510352855599319829516518367533465600000000:ℤ)
    else
      (if j.val < 97 then
      (77452324492593175700393878465648665307801190400000000:ℤ)
    else
      (697070920433338581303544906190837987770210713600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (6273638283900047231731904155717541889931896422400000000:ℤ)
    else
      (1311661916249101182075799394835622369689600000000:ℤ))
    else
      (if j.val < 101 then
      (11804957246241910638682194553520601327206400000000:ℤ)
    else
      (106244615216177195748139750981685411944857600000000:ℤ))))))))
def rowRow15 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (1:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 16 then
      (81:ℤ)
    else
      (if j.val < 17 then
      (729:ℤ)
    else
      (6561:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (59049:ℤ)
    else
      (if j.val < 20 then
      (531441:ℤ)
    else
      (4782969:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 24 then
      (81:ℤ)
    else
      (-802632499200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-7223692492800:ℤ)
    else
      (if j.val < 27 then
      (-65013232435200:ℤ)
    else
      (-585119091916800:ℤ)))
    else
      (if j.val < 29 then
      (-5266071827251200:ℤ)
    else
      (if j.val < 30 then
      (-47394646445260800:ℤ)
    else
      (-426551818007347200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-3838966362066124800:ℤ)
    else
      (if j.val < 33 then
      (-34550697258595123200:ℤ)
    else
      (-310956275327356108800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-802632499200:ℤ)
    else
      (-7223692492800:ℤ))
    else
      (if j.val < 37 then
      (-65013232435200:ℤ)
    else
      (-585119091916800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-5266071827251200:ℤ)
    else
      (if j.val < 40 then
      (71579880974670888960000:ℤ)
    else
      (644218928772038000640000:ℤ)))
    else
      (if j.val < 42 then
      (5797970358948342005760000:ℤ)
    else
      (if j.val < 43 then
      (52181733230535078051840000:ℤ)
    else
      (469635599074815702466560000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (4226720391673341322199040000:ℤ)
    else
      (if j.val < 46 then
      (38040483525060071899791360000:ℤ)
    else
      (342364351725540647098122240000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (3081279165529865823883100160000:ℤ)
    else
      (27731512489768792414947901440000:ℤ))
    else
      (if j.val < 50 then
      (249583612407919131734531112960000:ℤ)
    else
      (2246252511671272185610780016640000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (20216272605041449670497020149760000:ℤ)
    else
      (if j.val < 53 then
      (71579880974670888960000:ℤ)
    else
      (644218928772038000640000:ℤ)))
    else
      (if j.val < 55 then
      (5797970358948342005760000:ℤ)
    else
      (if j.val < 56 then
      (52181733230535078051840000:ℤ)
    else
      (469635599074815702466560000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (4226720391673341322199040000:ℤ)
    else
      (if j.val < 59 then
      (38040483525060071899791360000:ℤ)
    else
      (342364351725540647098122240000:ℤ)))
    else
      (if j.val < 61 then
      (71579880974670888960000:ℤ)
    else
      (if j.val < 62 then
      (644218928772038000640000:ℤ)
    else
      (5797970358948342005760000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-57452338759138627503450488832000000:ℤ)
    else
      (if j.val < 65 then
      (-517071048832247647531054399488000000:ℤ)
    else
      (-4653639439490228827779489595392000000:ℤ)))
    else
      (if j.val < 67 then
      (-41882754955412059450015406358528000000:ℤ)
    else
      (if j.val < 68 then
      (-376944794598708535050138657226752000000:ℤ)
    else
      (-3392503151388376815451247915040768000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-30532528362495391339061231235366912000000:ℤ)
    else
      (if j.val < 71 then
      (-274792755262458522051551081118302208000000:ℤ)
    else
      (-2473134797362126698463959730064719872000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-22258213176259140286175637570582478848000000:ℤ)
    else
      (-57452338759138627503450488832000000:ℤ))
    else
      (if j.val < 75 then
      (-517071048832247647531054399488000000:ℤ)
    else
      (-4653639439490228827779489595392000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-41882754955412059450015406358528000000:ℤ)
    else
      (if j.val < 78 then
      (-376944794598708535050138657226752000000:ℤ)
    else
      (5123679360348051492483591386076649881600000000:ℤ)))
    else
      (if j.val < 80 then
      (46113114243132463432352322474689848934400000000:ℤ)
    else
      (if j.val < 81 then
      (415018028188192170891170902272208640409600000000:ℤ)
    else
      (3735162253693729538020538120449877763686400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (33616460283243565842184843084048899873177600000000:ℤ)
    else
      (if j.val < 84 then
      (302548142549192092579663587756440098858598400000000:ℤ)
    else
      (2722933282942728833216972289807960889727385600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (24506399546484559498952750608271648007546470400000000:ℤ)
    else
      (220557595918361035490574755474444832067918233600000000:ℤ))
    else
      (if j.val < 88 then
      (1985018363265249319415172799270003488611264102400000000:ℤ)
    else
      (17865165269387243874736555193430031397501376921600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (160786487424485194872628996740870282577512392294400000000:ℤ)
    else
      (if j.val < 91 then
      (1447078386820366753853660970667832543197611530649600000000:ℤ)
    else
      (5123679360348051492483591386076649881600000000:ℤ)))
    else
      (if j.val < 93 then
      (46113114243132463432352322474689848934400000000:ℤ)
    else
      (if j.val < 94 then
      (415018028188192170891170902272208640409600000000:ℤ)
    else
      (3735162253693729538020538120449877763686400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (33616460283243565842184843084048899873177600000000:ℤ)
    else
      (if j.val < 97 then
      (302548142549192092579663587756440098858598400000000:ℤ)
    else
      (2722933282942728833216972289807960889727385600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (24506399546484559498952750608271648007546470400000000:ℤ)
    else
      (5123679360348051492483591386076649881600000000:ℤ))
    else
      (if j.val < 101 then
      (46113114243132463432352322474689848934400000000:ℤ)
    else
      (415018028188192170891170902272208640409600000000:ℤ))))))))
def rowRow16 (j : Fin 102) : ℤ :=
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
      (2:ℤ)
    else
      (18:ℤ)))
    else
      (if j.val < 16 then
      (162:ℤ)
    else
      (if j.val < 17 then
      (1458:ℤ)
    else
      (13122:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (118098:ℤ)
    else
      (if j.val < 20 then
      (1062882:ℤ)
    else
      (9565938:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (4:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 24 then
      (324:ℤ)
    else
      (-1605264998400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-14447384985600:ℤ)
    else
      (if j.val < 27 then
      (-130026464870400:ℤ)
    else
      (-1170238183833600:ℤ)))
    else
      (if j.val < 29 then
      (-10532143654502400:ℤ)
    else
      (if j.val < 30 then
      (-94789292890521600:ℤ)
    else
      (-853103636014694400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-7677932724132249600:ℤ)
    else
      (if j.val < 33 then
      (-69101394517190246400:ℤ)
    else
      (-621912550654712217600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-4815794995200:ℤ)
    else
      (-43342154956800:ℤ))
    else
      (if j.val < 37 then
      (-390079394611200:ℤ)
    else
      (-3510714551500800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-31596430963507200:ℤ)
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
      (572639047797367111680000:ℤ)
    else
      (5153751430176304005120000:ℤ)))
    else
      (if j.val < 55 then
      (46383762871586736046080000:ℤ)
    else
      (if j.val < 56 then
      (417453865844280624414720000:ℤ)
    else
      (3757084792598525619732480000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (33813763133386730577592320000:ℤ)
    else
      (if j.val < 59 then
      (304323868200480575198330880000:ℤ)
    else
      (2738914813804325176784977920000:ℤ)))
    else
      (if j.val < 61 then
      (1145278095594734223360000:ℤ)
    else
      (if j.val < 62 then
      (10307502860352608010240000:ℤ)
    else
      (92767525743173472092160000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-459618710073109020027603910656000000:ℤ)
    else
      (if j.val < 65 then
      (-4136568390657981180248435195904000000:ℤ)
    else
      (-37229115515921830622235916763136000000:ℤ)))
    else
      (if j.val < 67 then
      (-335062039643296475600123250868224000000:ℤ)
    else
      (if j.val < 68 then
      (-3015558356789668280401109257814016000000:ℤ)
    else
      (-27140025211107014523609983320326144000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-244260226899963130712489849882935296000000:ℤ)
    else
      (if j.val < 71 then
      (-2198342042099668176412408648946417664000000:ℤ)
    else
      (-19785078378897013587711677840517758976000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-178065705410073122289405100564659830784000000:ℤ)
    else
      (-1378856130219327060082811731968000000:ℤ))
    else
      (if j.val < 75 then
      (-12409705171973943540745305587712000000:ℤ)
    else
      (-111687346547765491866707750289408000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-1005186118929889426800369752604672000000:ℤ)
    else
      (if j.val < 78 then
      (-9046675070369004841203327773442048000000:ℤ)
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
      (0:ℤ)
    else
      (163957739531137647759474924354452796211200000000:ℤ)))
    else
      (if j.val < 93 then
      (1475619655780238829835274319190075165900800000000:ℤ)
    else
      (if j.val < 94 then
      (13280576902022149468517468872710676493107200000000:ℤ)
    else
      (119525192118199345216657219854396088437964800000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1075726729063794106949914978689564795941683200000000:ℤ)
    else
      (if j.val < 97 then
      (9681540561574146962549234808206083163475148800000000:ℤ)
    else
      (87133865054167322662943113273854748471276339200000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (784204785487505903966488019464692736241487052800000000:ℤ)
    else
      (327915479062275295518949848708905592422400000000:ℤ))
    else
      (if j.val < 101 then
      (2951239311560477659670548638380150331801600000000:ℤ)
    else
      (26561153804044298937034937745421352986214400000000:ℤ))))))))
def rowRow17 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 16 then
      (729:ℤ)
    else
      (if j.val < 17 then
      (6561:ℤ)
    else
      (59049:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (531441:ℤ)
    else
      (if j.val < 20 then
      (4782969:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (729:ℤ))
    else
      (if j.val < 24 then
      (6561:ℤ)
    else
      (1605264998400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (14447384985600:ℤ)
    else
      (if j.val < 27 then
      (130026464870400:ℤ)
    else
      (1170238183833600:ℤ)))
    else
      (if j.val < 29 then
      (10532143654502400:ℤ)
    else
      (if j.val < 30 then
      (94789292890521600:ℤ)
    else
      (853103636014694400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (7677932724132249600:ℤ)
    else
      (if j.val < 33 then
      (69101394517190246400:ℤ)
    else
      (621912550654712217600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (14447384985600:ℤ)
    else
      (130026464870400:ℤ))
    else
      (if j.val < 37 then
      (1170238183833600:ℤ)
    else
      (10532143654502400:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (94789292890521600:ℤ)
    else
      (if j.val < 40 then
      (31813280433187061760000:ℤ)
    else
      (286319523898683555840000:ℤ)))
    else
      (if j.val < 42 then
      (2576875715088152002560000:ℤ)
    else
      (if j.val < 43 then
      (23191881435793368023040000:ℤ)
    else
      (208726932922140312207360000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1878542396299262809866240000:ℤ)
    else
      (if j.val < 46 then
      (16906881566693365288796160000:ℤ)
    else
      (152161934100240287599165440000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (1369457406902162588392488960000:ℤ)
    else
      (12325116662119463295532400640000:ℤ))
    else
      (if j.val < 50 then
      (110926049959075169659791605760000:ℤ)
    else
      (998334449631676526938124451840000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (8985010046685088742443120066560000:ℤ)
    else
      (if j.val < 53 then
      (286319523898683555840000:ℤ)
    else
      (2576875715088152002560000:ℤ)))
    else
      (if j.val < 55 then
      (23191881435793368023040000:ℤ)
    else
      (if j.val < 56 then
      (208726932922140312207360000:ℤ)
    else
      (1878542396299262809866240000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (16906881566693365288796160000:ℤ)
    else
      (if j.val < 59 then
      (152161934100240287599165440000:ℤ)
    else
      (1369457406902162588392488960000:ℤ)))
    else
      (if j.val < 61 then
      (2576875715088152002560000:ℤ)
    else
      (if j.val < 62 then
      (23191881435793368023040000:ℤ)
    else
      (208726932922140312207360000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (51068745563678780003067101184000000:ℤ)
    else
      (if j.val < 65 then
      (459618710073109020027603910656000000:ℤ)
    else
      (4136568390657981180248435195904000000:ℤ)))
    else
      (if j.val < 67 then
      (37229115515921830622235916763136000000:ℤ)
    else
      (if j.val < 68 then
      (335062039643296475600123250868224000000:ℤ)
    else
      (3015558356789668280401109257814016000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (27140025211107014523609983320326144000000:ℤ)
    else
      (if j.val < 71 then
      (244260226899963130712489849882935296000000:ℤ)
    else
      (2198342042099668176412408648946417664000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (19785078378897013587711677840517758976000000:ℤ)
    else
      (459618710073109020027603910656000000:ℤ))
    else
      (if j.val < 75 then
      (4136568390657981180248435195904000000:ℤ)
    else
      (37229115515921830622235916763136000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (335062039643296475600123250868224000000:ℤ)
    else
      (if j.val < 78 then
      (3015558356789668280401109257814016000000:ℤ)
    else
      (1012084811920602763947376076262054297600000000:ℤ)))
    else
      (if j.val < 80 then
      (9108763307285424875526384686358488678400000000:ℤ)
    else
      (if j.val < 81 then
      (81978869765568823879737462177226398105600000000:ℤ)
    else
      (737809827890119414917637159595037582950400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (6640288451011074734258734436355338246553600000000:ℤ)
    else
      (if j.val < 84 then
      (59762596059099672608328609927198044218982400000000:ℤ)
    else
      (537863364531897053474957489344782397970841600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (4840770280787073481274617404103041581737574400000000:ℤ)
    else
      (43566932527083661331471556636927374235638169600000000:ℤ))
    else
      (if j.val < 88 then
      (392102392743752951983244009732346368120743526400000000:ℤ)
    else
      (3528921534693776567849196087591117313086691737600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (31760293812243989110642764788320055817780225638400000000:ℤ)
    else
      (if j.val < 91 then
      (285842644310195901995784883094880502360022030745600000000:ℤ)
    else
      (9108763307285424875526384686358488678400000000:ℤ)))
    else
      (if j.val < 93 then
      (81978869765568823879737462177226398105600000000:ℤ)
    else
      (if j.val < 94 then
      (737809827890119414917637159595037582950400000000:ℤ)
    else
      (6640288451011074734258734436355338246553600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (59762596059099672608328609927198044218982400000000:ℤ)
    else
      (if j.val < 97 then
      (537863364531897053474957489344782397970841600000000:ℤ)
    else
      (4840770280787073481274617404103041581737574400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (43566932527083661331471556636927374235638169600000000:ℤ)
    else
      (81978869765568823879737462177226398105600000000:ℤ))
    else
      (if j.val < 101 then
      (737809827890119414917637159595037582950400000000:ℤ)
    else
      (6640288451011074734258734436355338246553600000000:ℤ))))))))
def rowRow18 (j : Fin 102) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (9:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (81:ℤ)
    else
      (if j.val < 27 then
      (729:ℤ)
    else
      (6561:ℤ)))
    else
      (if j.val < 29 then
      (59049:ℤ)
    else
      (if j.val < 30 then
      (531441:ℤ)
    else
      (4782969:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (43046721:ℤ)
    else
      (if j.val < 33 then
      (387420489:ℤ)
    else
      (3486784401:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (81:ℤ)
    else
      (729:ℤ))
    else
      (if j.val < 37 then
      (6561:ℤ)
    else
      (59049:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (531441:ℤ)
    else
      (if j.val < 40 then
      (356725555200:ℤ)
    else
      (3210529996800:ℤ)))
    else
      (if j.val < 42 then
      (28894769971200:ℤ)
    else
      (if j.val < 43 then
      (260052929740800:ℤ)
    else
      (2340476367667200:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (21064287309004800:ℤ)
    else
      (if j.val < 46 then
      (189578585781043200:ℤ)
    else
      (1706207272029388800:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (15355865448264499200:ℤ)
    else
      (138202789034380492800:ℤ))
    else
      (if j.val < 50 then
      (1243825101309424435200:ℤ)
    else
      (11194425911784819916800:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (100749833206063379251200:ℤ)
    else
      (if j.val < 53 then
      (3210529996800:ℤ)
    else
      (28894769971200:ℤ)))
    else
      (if j.val < 55 then
      (260052929740800:ℤ)
    else
      (if j.val < 56 then
      (2340476367667200:ℤ)
    else
      (21064287309004800:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (189578585781043200:ℤ)
    else
      (if j.val < 59 then
      (1706207272029388800:ℤ)
    else
      (15355865448264499200:ℤ)))
    else
      (if j.val < 61 then
      (28894769971200:ℤ)
    else
      (if j.val < 62 then
      (260052929740800:ℤ)
    else
      (2340476367667200:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (858958571696050667520000:ℤ)
    else
      (if j.val < 65 then
      (7730627145264456007680000:ℤ)
    else
      (69575644307380104069120000:ℤ)))
    else
      (if j.val < 67 then
      (626180798766420936622080000:ℤ)
    else
      (if j.val < 68 then
      (5635627188897788429598720000:ℤ)
    else
      (50720644700080095866388480000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (456485802300720862797496320000:ℤ)
    else
      (if j.val < 71 then
      (4108372220706487765177466880000:ℤ)
    else
      (36975349986358389886597201920000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (332778149877225508979374817280000:ℤ)
    else
      (7730627145264456007680000:ℤ))
    else
      (if j.val < 75 then
      (69575644307380104069120000:ℤ)
    else
      (626180798766420936622080000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (5635627188897788429598720000:ℤ)
    else
      (if j.val < 78 then
      (50720644700080095866388480000:ℤ)
    else
      (22697220250523902223585378304000000:ℤ)))
    else
      (if j.val < 80 then
      (204274982254715120012268404736000000:ℤ)
    else
      (if j.val < 81 then
      (1838474840292436080110415642624000000:ℤ)
    else
      (16546273562631924720993740783616000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (148916462063687322488943667052544000000:ℤ)
    else
      (if j.val < 84 then
      (1340248158573185902400493003472896000000:ℤ)
    else
      (12062233427158673121604437031256064000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (108560100844428058094439933281304576000000:ℤ)
    else
      (977040907599852522849959399531741184000000:ℤ))
    else
      (if j.val < 88 then
      (8793368168398672705649634595785670656000000:ℤ)
    else
      (79140313515588054350846711362071035904000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (712262821640292489157620402258639323136000000:ℤ)
    else
      (if j.val < 91 then
      (6410365394762632402418583620327753908224000000:ℤ)
    else
      (204274982254715120012268404736000000:ℤ)))
    else
      (if j.val < 93 then
      (1838474840292436080110415642624000000:ℤ)
    else
      (if j.val < 94 then
      (16546273562631924720993740783616000000:ℤ)
    else
      (148916462063687322488943667052544000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1340248158573185902400493003472896000000:ℤ)
    else
      (if j.val < 97 then
      (12062233427158673121604437031256064000000:ℤ)
    else
      (108560100844428058094439933281304576000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (977040907599852522849959399531741184000000:ℤ)
    else
      (1838474840292436080110415642624000000:ℤ))
    else
      (if j.val < 101 then
      (16546273562631924720993740783616000000:ℤ)
    else
      (148916462063687322488943667052544000000:ℤ))))))))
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
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 16 then
      (729:ℤ)
    else
      (if j.val < 17 then
      (6561:ℤ)
    else
      (59049:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (531441:ℤ)
    else
      (if j.val < 20 then
      (4782969:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (729:ℤ))
    else
      (if j.val < 24 then
      (6561:ℤ)
    else
      (3210529996800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (28894769971200:ℤ)
    else
      (if j.val < 27 then
      (260052929740800:ℤ)
    else
      (2340476367667200:ℤ)))
    else
      (if j.val < 29 then
      (21064287309004800:ℤ)
    else
      (if j.val < 30 then
      (189578585781043200:ℤ)
    else
      (1706207272029388800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (15355865448264499200:ℤ)
    else
      (if j.val < 33 then
      (138202789034380492800:ℤ)
    else
      (1243825101309424435200:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (28894769971200:ℤ)
    else
      (260052929740800:ℤ))
    else
      (if j.val < 37 then
      (2340476367667200:ℤ)
    else
      (21064287309004800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (189578585781043200:ℤ)
    else
      (if j.val < 40 then
      (127253121732748247040000:ℤ)
    else
      (1145278095594734223360000:ℤ)))
    else
      (if j.val < 42 then
      (10307502860352608010240000:ℤ)
    else
      (if j.val < 43 then
      (92767525743173472092160000:ℤ)
    else
      (834907731688561248829440000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (7514169585197051239464960000:ℤ)
    else
      (if j.val < 46 then
      (67627526266773461155184640000:ℤ)
    else
      (608647736400961150396661760000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (5477829627608650353569955840000:ℤ)
    else
      (49300466648477853182129602560000:ℤ))
    else
      (if j.val < 50 then
      (443704199836300678639166423040000:ℤ)
    else
      (3993337798526706107752497807360000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (35940040186740354969772480266240000:ℤ)
    else
      (if j.val < 53 then
      (1145278095594734223360000:ℤ)
    else
      (10307502860352608010240000:ℤ)))
    else
      (if j.val < 55 then
      (92767525743173472092160000:ℤ)
    else
      (if j.val < 56 then
      (834907731688561248829440000:ℤ)
    else
      (7514169585197051239464960000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (67627526266773461155184640000:ℤ)
    else
      (if j.val < 59 then
      (608647736400961150396661760000:ℤ)
    else
      (5477829627608650353569955840000:ℤ)))
    else
      (if j.val < 61 then
      (10307502860352608010240000:ℤ)
    else
      (if j.val < 62 then
      (92767525743173472092160000:ℤ)
    else
      (834907731688561248829440000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (408549964509430240024536809472000000:ℤ)
    else
      (if j.val < 65 then
      (3676949680584872160220831285248000000:ℤ)
    else
      (33092547125263849441987481567232000000:ℤ)))
    else
      (if j.val < 67 then
      (297832924127374644977887334105088000000:ℤ)
    else
      (if j.val < 68 then
      (2680496317146371804800986006945792000000:ℤ)
    else
      (24124466854317346243208874062512128000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (217120201688856116188879866562609152000000:ℤ)
    else
      (if j.val < 71 then
      (1954081815199705045699918799063482368000000:ℤ)
    else
      (17586736336797345411299269191571341312000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (158280627031176108701693422724142071808000000:ℤ)
    else
      (3676949680584872160220831285248000000:ℤ))
    else
      (if j.val < 75 then
      (33092547125263849441987481567232000000:ℤ)
    else
      (297832924127374644977887334105088000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (2680496317146371804800986006945792000000:ℤ)
    else
      (if j.val < 78 then
      (24124466854317346243208874062512128000000:ℤ)
    else
      (16193356990729644223158017220192868761600000000:ℤ)))
    else
      (if j.val < 80 then
      (145740212916566798008422154981735818854400000000:ℤ)
    else
      (if j.val < 81 then
      (1311661916249101182075799394835622369689600000000:ℤ)
    else
      (11804957246241910638682194553520601327206400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (106244615216177195748139750981685411944857600000000:ℤ)
    else
      (if j.val < 84 then
      (956201536945594761733257758835168707503718400000000:ℤ)
    else
      (8605813832510352855599319829516518367533465600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (77452324492593175700393878465648665307801190400000000:ℤ)
    else
      (697070920433338581303544906190837987770210713600000000:ℤ))
    else
      (if j.val < 88 then
      (6273638283900047231731904155717541889931896422400000000:ℤ)
    else
      (56462744555100425085587137401457877009387067801600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (508164700995903825770284236613120893084483610214400000000:ℤ)
    else
      (if j.val < 91 then
      (4573482308963134431932558129518088037760352491929600000000:ℤ)
    else
      (145740212916566798008422154981735818854400000000:ℤ)))
    else
      (if j.val < 93 then
      (1311661916249101182075799394835622369689600000000:ℤ)
    else
      (if j.val < 94 then
      (11804957246241910638682194553520601327206400000000:ℤ)
    else
      (106244615216177195748139750981685411944857600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (956201536945594761733257758835168707503718400000000:ℤ)
    else
      (if j.val < 97 then
      (8605813832510352855599319829516518367533465600000000:ℤ)
    else
      (77452324492593175700393878465648665307801190400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (697070920433338581303544906190837987770210713600000000:ℤ)
    else
      (1311661916249101182075799394835622369689600000000:ℤ))
    else
      (if j.val < 101 then
      (11804957246241910638682194553520601327206400000000:ℤ)
    else
      (106244615216177195748139750981685411944857600000000:ℤ))))))))
def rowRow20 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 16 then
      (729:ℤ)
    else
      (if j.val < 17 then
      (6561:ℤ)
    else
      (59049:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (531441:ℤ)
    else
      (if j.val < 20 then
      (4782969:ℤ)
    else
      (43046721:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (729:ℤ))
    else
      (if j.val < 24 then
      (6561:ℤ)
    else
      (802632499200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (7223692492800:ℤ)
    else
      (if j.val < 27 then
      (65013232435200:ℤ)
    else
      (585119091916800:ℤ)))
    else
      (if j.val < 29 then
      (5266071827251200:ℤ)
    else
      (if j.val < 30 then
      (47394646445260800:ℤ)
    else
      (426551818007347200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (3838966362066124800:ℤ)
    else
      (if j.val < 33 then
      (34550697258595123200:ℤ)
    else
      (310956275327356108800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (7223692492800:ℤ)
    else
      (65013232435200:ℤ))
    else
      (if j.val < 37 then
      (585119091916800:ℤ)
    else
      (5266071827251200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (47394646445260800:ℤ)
    else
      (if j.val < 40 then
      (7953320108296765440000:ℤ)
    else
      (71579880974670888960000:ℤ)))
    else
      (if j.val < 42 then
      (644218928772038000640000:ℤ)
    else
      (if j.val < 43 then
      (5797970358948342005760000:ℤ)
    else
      (52181733230535078051840000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (469635599074815702466560000:ℤ)
    else
      (if j.val < 46 then
      (4226720391673341322199040000:ℤ)
    else
      (38040483525060071899791360000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (342364351725540647098122240000:ℤ)
    else
      (3081279165529865823883100160000:ℤ))
    else
      (if j.val < 50 then
      (27731512489768792414947901440000:ℤ)
    else
      (249583612407919131734531112960000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (2246252511671272185610780016640000:ℤ)
    else
      (if j.val < 53 then
      (71579880974670888960000:ℤ)
    else
      (644218928772038000640000:ℤ)))
    else
      (if j.val < 55 then
      (5797970358948342005760000:ℤ)
    else
      (if j.val < 56 then
      (52181733230535078051840000:ℤ)
    else
      (469635599074815702466560000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (4226720391673341322199040000:ℤ)
    else
      (if j.val < 59 then
      (38040483525060071899791360000:ℤ)
    else
      (342364351725540647098122240000:ℤ)))
    else
      (if j.val < 61 then
      (644218928772038000640000:ℤ)
    else
      (if j.val < 62 then
      (5797970358948342005760000:ℤ)
    else
      (52181733230535078051840000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (6383593195459847500383387648000000:ℤ)
    else
      (if j.val < 65 then
      (57452338759138627503450488832000000:ℤ)
    else
      (517071048832247647531054399488000000:ℤ)))
    else
      (if j.val < 67 then
      (4653639439490228827779489595392000000:ℤ)
    else
      (if j.val < 68 then
      (41882754955412059450015406358528000000:ℤ)
    else
      (376944794598708535050138657226752000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (3392503151388376815451247915040768000000:ℤ)
    else
      (if j.val < 71 then
      (30532528362495391339061231235366912000000:ℤ)
    else
      (274792755262458522051551081118302208000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (2473134797362126698463959730064719872000000:ℤ)
    else
      (57452338759138627503450488832000000:ℤ))
    else
      (if j.val < 75 then
      (517071048832247647531054399488000000:ℤ)
    else
      (4653639439490228827779489595392000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (41882754955412059450015406358528000000:ℤ)
    else
      (if j.val < 78 then
      (376944794598708535050138657226752000000:ℤ)
    else
      (63255300745037672746711004766378393600000000:ℤ)))
    else
      (if j.val < 80 then
      (569297706705339054720399042897405542400000000:ℤ)
    else
      (if j.val < 81 then
      (5123679360348051492483591386076649881600000000:ℤ)
    else
      (46113114243132463432352322474689848934400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (415018028188192170891170902272208640409600000000:ℤ)
    else
      (if j.val < 84 then
      (3735162253693729538020538120449877763686400000000:ℤ)
    else
      (33616460283243565842184843084048899873177600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (302548142549192092579663587756440098858598400000000:ℤ)
    else
      (2722933282942728833216972289807960889727385600000000:ℤ))
    else
      (if j.val < 88 then
      (24506399546484559498952750608271648007546470400000000:ℤ)
    else
      (220557595918361035490574755474444832067918233600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1985018363265249319415172799270003488611264102400000000:ℤ)
    else
      (if j.val < 91 then
      (17865165269387243874736555193430031397501376921600000000:ℤ)
    else
      (569297706705339054720399042897405542400000000:ℤ)))
    else
      (if j.val < 93 then
      (5123679360348051492483591386076649881600000000:ℤ)
    else
      (if j.val < 94 then
      (46113114243132463432352322474689848934400000000:ℤ)
    else
      (415018028188192170891170902272208640409600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (3735162253693729538020538120449877763686400000000:ℤ)
    else
      (if j.val < 97 then
      (33616460283243565842184843084048899873177600000000:ℤ)
    else
      (302548142549192092579663587756440098858598400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (2722933282942728833216972289807960889727385600000000:ℤ)
    else
      (5123679360348051492483591386076649881600000000:ℤ))
    else
      (if j.val < 101 then
      (46113114243132463432352322474689848934400000000:ℤ)
    else
      (415018028188192170891170902272208640409600000000:ℤ))))))))
def rowRow21 (j : Fin 102) : ℤ :=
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
      (6:ℤ)
    else
      (54:ℤ)))
    else
      (if j.val < 16 then
      (486:ℤ)
    else
      (if j.val < 17 then
      (4374:ℤ)
    else
      (39366:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (354294:ℤ)
    else
      (if j.val < 20 then
      (3188646:ℤ)
    else
      (28697814:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (108:ℤ)
    else
      (972:ℤ))
    else
      (if j.val < 24 then
      (8748:ℤ)
    else
      (535088332800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (4815794995200:ℤ)
    else
      (if j.val < 27 then
      (43342154956800:ℤ)
    else
      (390079394611200:ℤ)))
    else
      (if j.val < 29 then
      (3510714551500800:ℤ)
    else
      (if j.val < 30 then
      (31596430963507200:ℤ)
    else
      (284367878671564800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (2559310908044083200:ℤ)
    else
      (if j.val < 33 then
      (23033798172396748800:ℤ)
    else
      (207304183551570739200:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (14447384985600:ℤ)
    else
      (130026464870400:ℤ))
    else
      (if j.val < 37 then
      (1170238183833600:ℤ)
    else
      (10532143654502400:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (94789292890521600:ℤ)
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
      (190879682599122370560000:ℤ)
    else
      (1717917143392101335040000:ℤ)))
    else
      (if j.val < 55 then
      (15461254290528912015360000:ℤ)
    else
      (if j.val < 56 then
      (139151288614760208138240000:ℤ)
    else
      (1252361597532841873244160000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (11271254377795576859197440000:ℤ)
    else
      (if j.val < 59 then
      (101441289400160191732776960000:ℤ)
    else
      (912971604601441725594992640000:ℤ)))
    else
      (if j.val < 61 then
      (3435834286784202670080000:ℤ)
    else
      (if j.val < 62 then
      (30922508581057824030720000:ℤ)
    else
      (278302577229520416276480000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (17022915187892926667689033728000000:ℤ)
    else
      (if j.val < 65 then
      (153206236691036340009201303552000000:ℤ)
    else
      (1378856130219327060082811731968000000:ℤ)))
    else
      (if j.val < 67 then
      (12409705171973943540745305587712000000:ℤ)
    else
      (if j.val < 68 then
      (111687346547765491866707750289408000000:ℤ)
    else
      (1005186118929889426800369752604672000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (9046675070369004841203327773442048000000:ℤ)
    else
      (if j.val < 71 then
      (81420075633321043570829949960978432000000:ℤ)
    else
      (732780680699889392137469549648805888000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (6595026126299004529237225946839252992000000:ℤ)
    else
      (459618710073109020027603910656000000:ℤ))
    else
      (if j.val < 75 then
      (4136568390657981180248435195904000000:ℤ)
    else
      (37229115515921830622235916763136000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (335062039643296475600123250868224000000:ℤ)
    else
      (if j.val < 78 then
      (3015558356789668280401109257814016000000:ℤ)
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
      (0:ℤ)
    else
      (6072508871523616583684256457572325785600000000:ℤ)))
    else
      (if j.val < 93 then
      (54652579843712549253158308118150932070400000000:ℤ)
    else
      (if j.val < 94 then
      (491873218593412943278424773063358388633600000000:ℤ)
    else
      (4426858967340716489505822957570225497702400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (39841730706066448405552406618132029479321600000000:ℤ)
    else
      (if j.val < 97 then
      (358575576354598035649971659563188265313894400000000:ℤ)
    else
      (3227180187191382320849744936068694387825049600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (29044621684722440887647704424618249490425446400000000:ℤ)
    else
      (109305159687425098506316616236301864140800000000:ℤ))
    else
      (if j.val < 101 then
      (983746437186825886556849546126716777267200000000:ℤ)
    else
      (8853717934681432979011645915140450995404800000000:ℤ))))))))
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
      (0:ℤ)
    else
      (6:ℤ)))
    else
      (if j.val < 16 then
      (108:ℤ)
    else
      (if j.val < 17 then
      (1458:ℤ)
    else
      (17496:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (196830:ℤ)
    else
      (if j.val < 20 then
      (2125764:ℤ)
    else
      (22320522:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 24 then
      (108:ℤ)
    else
      (-535088332800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-14447384985600:ℤ)
    else
      (if j.val < 27 then
      (-216710774784000:ℤ)
    else
      (-2730555762278400:ℤ)))
    else
      (if j.val < 29 then
      (-31596430963507200:ℤ)
    else
      (if j.val < 30 then
      (-347560740598579200:ℤ)
    else
      (-3696782422730342400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-38389663620661248000:ℤ)
    else
      (if j.val < 33 then
      (-391574568930744729600:ℤ)
    else
      (-3938779487479844044800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-535088332800:ℤ)
    else
      (-14447384985600:ℤ))
    else
      (if j.val < 37 then
      (-216710774784000:ℤ)
    else
      (-2730555762278400:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-31596430963507200:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (1717917143392101335040000:ℤ)))
    else
      (if j.val < 42 then
      (30922508581057824030720000:ℤ)
    else
      (if j.val < 43 then
      (417453865844280624414720000:ℤ)
    else
      (5009446390131367492976640000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (56356271888977884295987200000:ℤ)
    else
      (if j.val < 46 then
      (608647736400961150396661760000:ℤ)
    else
      (6390801232210092079164948480000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (65733955531303804242839470080000:ℤ)
    else
      (665556299754451017958749634560000:ℤ))
    else
      (if j.val < 50 then
      (6655562997544510179587496345600000:ℤ)
    else
      (65890073675690650777916213821440000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (646920723361326389455904644792320000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (1717917143392101335040000:ℤ)))
    else
      (if j.val < 55 then
      (30922508581057824030720000:ℤ)
    else
      (if j.val < 56 then
      (417453865844280624414720000:ℤ)
    else
      (5009446390131367492976640000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (56356271888977884295987200000:ℤ)
    else
      (if j.val < 59 then
      (608647736400961150396661760000:ℤ)
    else
      (6390801232210092079164948480000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (1717917143392101335040000:ℤ)
    else
      (30922508581057824030720000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-153206236691036340009201303552000000:ℤ)
    else
      (if j.val < 65 then
      (-4136568390657981180248435195904000000:ℤ)
    else
      (-62048525859869717703726527938560000000:ℤ)))
    else
      (if j.val < 67 then
      (-781811425834358443066954252025856000000:ℤ)
    else
      (if j.val < 68 then
      (-9046675070369004841203327773442048000000:ℤ)
    else
      (-99513425774059053253236605507862528000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-1058460983233173566420789349492719616000000:ℤ)
    else
      (if j.val < 71 then
      (-10991710210498340882062043244732088320000000:ℤ)
    else
      (-112115444147083076997032841096267300864000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-1127749467597129774499565636909512261632000000:ℤ)
    else
      (-153206236691036340009201303552000000:ℤ))
    else
      (if j.val < 75 then
      (-4136568390657981180248435195904000000:ℤ)
    else
      (-62048525859869717703726527938560000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-781811425834358443066954252025856000000:ℤ)
    else
      (if j.val < 78 then
      (-9046675070369004841203327773442048000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (491873218593412943278424773063358388633600000000:ℤ)
    else
      (if j.val < 81 then
      (8853717934681432979011645915140450995404800000000:ℤ)
    else
      (119525192118199345216657219854396088437964800000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1434302305418392142599886638252753061255577600000000:ℤ)
    else
      (if j.val < 84 then
      (16135900935956911604248724680343471939125248000000000:ℤ)
    else
      (174267730108334645325886226547709496942552678400000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (1829811166137513775921805378750949717896803123200000000:ℤ)
    else
      (18820914851700141695195712467152625669795689267200000000:ℤ))
    else
      (if j.val < 88 then
      (190561762873463934663856588729920334906681353830400000000:ℤ)
    else
      (1905617628734639346638565887299203349066813538304000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (18865614524472929531721802284262113155761454029209600000000:ℤ)
    else
      (if j.val < 91 then
      (185226033513006944493268604245482565529294275923148800000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (491873218593412943278424773063358388633600000000:ℤ)
    else
      (if j.val < 94 then
      (8853717934681432979011645915140450995404800000000:ℤ)
    else
      (119525192118199345216657219854396088437964800000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1434302305418392142599886638252753061255577600000000:ℤ)
    else
      (if j.val < 97 then
      (16135900935956911604248724680343471939125248000000000:ℤ)
    else
      (174267730108334645325886226547709496942552678400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (1829811166137513775921805378750949717896803123200000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (491873218593412943278424773063358388633600000000:ℤ)
    else
      (8853717934681432979011645915140450995404800000000:ℤ))))))))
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
      (0:ℤ)
    else
      (54:ℤ)))
    else
      (if j.val < 16 then
      (972:ℤ)
    else
      (if j.val < 17 then
      (13122:ℤ)
    else
      (157464:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1771470:ℤ)
    else
      (if j.val < 20 then
      (19131876:ℤ)
    else
      (200884698:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (486:ℤ))
    else
      (if j.val < 24 then
      (8748:ℤ)
    else
      (535088332800:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (14447384985600:ℤ)
    else
      (if j.val < 27 then
      (216710774784000:ℤ)
    else
      (2730555762278400:ℤ)))
    else
      (if j.val < 29 then
      (31596430963507200:ℤ)
    else
      (if j.val < 30 then
      (347560740598579200:ℤ)
    else
      (3696782422730342400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (38389663620661248000:ℤ)
    else
      (if j.val < 33 then
      (391574568930744729600:ℤ)
    else
      (3938779487479844044800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (4815794995200:ℤ)
    else
      (130026464870400:ℤ))
    else
      (if j.val < 37 then
      (1950396973056000:ℤ)
    else
      (24575001860505600:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (284367878671564800:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (190879682599122370560000:ℤ)))
    else
      (if j.val < 42 then
      (3435834286784202670080000:ℤ)
    else
      (if j.val < 43 then
      (46383762871586736046080000:ℤ)
    else
      (556605154459040832552960000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (6261807987664209366220800000:ℤ)
    else
      (if j.val < 46 then
      (67627526266773461155184640000:ℤ)
    else
      (710089025801121342129438720000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (7303772836811533804759941120000:ℤ)
    else
      (73950699972716779773194403840000:ℤ))
    else
      (if j.val < 50 then
      (739506999727167797731944038400000:ℤ)
    else
      (7321119297298961197546245980160000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (71880080373480709939544960532480000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (1717917143392101335040000:ℤ)))
    else
      (if j.val < 55 then
      (30922508581057824030720000:ℤ)
    else
      (if j.val < 56 then
      (417453865844280624414720000:ℤ)
    else
      (5009446390131367492976640000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (56356271888977884295987200000:ℤ)
    else
      (if j.val < 59 then
      (608647736400961150396661760000:ℤ)
    else
      (6390801232210092079164948480000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (15461254290528912015360000:ℤ)
    else
      (278302577229520416276480000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (17022915187892926667689033728000000:ℤ)
    else
      (if j.val < 65 then
      (459618710073109020027603910656000000:ℤ)
    else
      (6894280651096635300414058659840000000:ℤ)))
    else
      (if j.val < 67 then
      (86867936203817604785217139113984000000:ℤ)
    else
      (if j.val < 68 then
      (1005186118929889426800369752604672000000:ℤ)
    else
      (11057047308228783694804067278651392000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (117606775914797062935643261054746624000000:ℤ)
    else
      (if j.val < 71 then
      (1221301134499815653562449249414676480000000:ℤ)
    else
      (12457271571898119666336982344029700096000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (125305496399681086055507292989945806848000000:ℤ)
    else
      (153206236691036340009201303552000000:ℤ))
    else
      (if j.val < 75 then
      (4136568390657981180248435195904000000:ℤ)
    else
      (62048525859869717703726527938560000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (781811425834358443066954252025856000000:ℤ)
    else
      (if j.val < 78 then
      (9046675070369004841203327773442048000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (6072508871523616583684256457572325785600000000:ℤ)
    else
      (if j.val < 81 then
      (109305159687425098506316616236301864140800000000:ℤ)
    else
      (1475619655780238829835274319190075165900800000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (17707435869362865958023291830280901990809600000000:ℤ)
    else
      (if j.val < 84 then
      (199208653530332242027762033090660147396608000000000:ℤ)
    else
      (2151453458127588213899829957379129591883366400000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (22590261310339676245948214552480860714775347200000000:ℤ)
    else
      (232356973477779527101181635396945995923403571200000000:ℤ))
    else
      (if j.val < 88 then
      (2352614356462517711899464058394078208724461158400000000:ℤ)
    else
      (23526143564625177118994640583940782087244611584000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (232908821289789253478046941781013742663721654681600000000:ℤ)
    else
      (if j.val < 91 then
      (2286741154481567215966279064759044018880176245964800000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (54652579843712549253158308118150932070400000000:ℤ)
    else
      (if j.val < 94 then
      (983746437186825886556849546126716777267200000000:ℤ)
    else
      (13280576902022149468517468872710676493107200000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (159366922824265793622209626472528117917286400000000:ℤ)
    else
      (if j.val < 97 then
      (1792877881772990178249858297815941326569472000000000:ℤ)
    else
      (19363081123148293925098469616412166326950297600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (203312351793057086213533930972327746432978124800000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (491873218593412943278424773063358388633600000000:ℤ)
    else
      (8853717934681432979011645915140450995404800000000:ℤ))))))))
def rowRow24 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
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
      (1:ℤ)
    else
      (25:ℤ)))
    else
      (if j.val < 16 then
      (625:ℤ)
    else
      (if j.val < 17 then
      (15625:ℤ)
    else
      (390625:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (9765625:ℤ)
    else
      (if j.val < 20 then
      (244140625:ℤ)
    else
      (6103515625:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 24 then
      (625:ℤ)
    else
      (4459069440000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (111476736000000:ℤ)
    else
      (if j.val < 27 then
      (2786918400000000:ℤ)
    else
      (69672960000000000:ℤ)))
    else
      (if j.val < 29 then
      (1741824000000000000:ℤ)
    else
      (if j.val < 30 then
      (43545600000000000000:ℤ)
    else
      (1088640000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (27216000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (680400000000000000000000:ℤ)
    else
      (17010000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (4459069440000:ℤ)
    else
      (111476736000000:ℤ))
    else
      (if j.val < 37 then
      (2786918400000000:ℤ)
    else
      (69672960000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (1741824000000000000:ℤ)
    else
      (if j.val < 40 then
      (795332010829676544000000:ℤ)
    else
      (19883300270741913600000000:ℤ)))
    else
      (if j.val < 42 then
      (497082506768547840000000000:ℤ)
    else
      (if j.val < 43 then
      (12427062669213696000000000000:ℤ)
    else
      (310676566730342400000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (7766914168258560000000000000000:ℤ)
    else
      (if j.val < 46 then
      (194172854206464000000000000000000:ℤ)
    else
      (4854321355161600000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (121358033879040000000000000000000000:ℤ)
    else
      (3033950846976000000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (75848771174400000000000000000000000000:ℤ)
    else
      (1896219279360000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (47405481984000000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (795332010829676544000000:ℤ)
    else
      (19883300270741913600000000:ℤ)))
    else
      (if j.val < 55 then
      (497082506768547840000000000:ℤ)
    else
      (if j.val < 56 then
      (12427062669213696000000000000:ℤ)
    else
      (310676566730342400000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (7766914168258560000000000000000:ℤ)
    else
      (if j.val < 59 then
      (194172854206464000000000000000000:ℤ)
    else
      (4854321355161600000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (795332010829676544000000:ℤ)
    else
      (if j.val < 62 then
      (19883300270741913600000000:ℤ)
    else
      (497082506768547840000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (3546440664144359722435215360000000000:ℤ)
    else
      (if j.val < 65 then
      (88661016603608993060880384000000000000:ℤ)
    else
      (2216525415090224826522009600000000000000:ℤ)))
    else
      (if j.val < 67 then
      (55413135377255620663050240000000000000000:ℤ)
    else
      (if j.val < 68 then
      (1385328384431390516576256000000000000000000:ℤ)
    else
      (34633209610784762914406400000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (865830240269619072860160000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (21645756006740476821504000000000000000000000000:ℤ)
    else
      (541143900168511920537600000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (13528597504212798013440000000000000000000000000000:ℤ)
    else
      (3546440664144359722435215360000000000:ℤ))
    else
      (if j.val < 75 then
      (88661016603608993060880384000000000000:ℤ)
    else
      (2216525415090224826522009600000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (55413135377255620663050240000000000000000:ℤ)
    else
      (if j.val < 78 then
      (1385328384431390516576256000000000000000000:ℤ)
    else
      (632553007450376727467110047663783936000000000000:ℤ)))
    else
      (if j.val < 80 then
      (15813825186259418186677751191594598400000000000000:ℤ)
    else
      (if j.val < 81 then
      (395345629656485454666943779789864960000000000000000:ℤ)
    else
      (9883640741412136366673594494746624000000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (247091018535303409166839862368665600000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (6177275463382585229170996559216640000000000000000000000:ℤ)
    else
      (154431886584564630729274913980416000000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (3860797164614115768231872849510400000000000000000000000000:ℤ)
    else
      (96519929115352894205796821237760000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (2412998227883822355144920530944000000000000000000000000000000:ℤ)
    else
      (60324955697095558878623013273600000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1508123892427388971965575331840000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (37703097310684724299139383296000000000000000000000000000000000000:ℤ)
    else
      (632553007450376727467110047663783936000000000000:ℤ)))
    else
      (if j.val < 93 then
      (15813825186259418186677751191594598400000000000000:ℤ)
    else
      (if j.val < 94 then
      (395345629656485454666943779789864960000000000000000:ℤ)
    else
      (9883640741412136366673594494746624000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (247091018535303409166839862368665600000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (6177275463382585229170996559216640000000000000000000000:ℤ)
    else
      (154431886584564630729274913980416000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (3860797164614115768231872849510400000000000000000000000000:ℤ)
    else
      (632553007450376727467110047663783936000000000000:ℤ))
    else
      (if j.val < 101 then
      (15813825186259418186677751191594598400000000000000:ℤ)
    else
      (395345629656485454666943779789864960000000000000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK16L4D5
