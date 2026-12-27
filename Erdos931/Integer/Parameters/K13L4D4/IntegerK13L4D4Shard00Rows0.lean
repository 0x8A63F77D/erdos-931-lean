module
public import Erdos931.Integer.IntegerPermutationChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 13+4, integer slope 4: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK13L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 78→Col 4 := fun i =>
  (if i.val < 39 then
      (if i.val < 19 then
      (if i.val < 9 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      ⟨1,0,0,by decide⟩
    else
      ⟨3,0,0,by decide⟩)
    else
      (if i.val < 3 then
      ⟨5,0,0,by decide⟩
    else
      ⟨7,0,0,by decide⟩))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      ⟨9,0,0,by decide⟩
    else
      ⟨11,0,0,by decide⟩)
    else
      (if i.val < 7 then
      ⟨13,0,0,by decide⟩
    else
      (if i.val < 8 then
      ⟨15,0,0,by decide⟩
    else
      ⟨17,0,0,by decide⟩))))
    else
      (if i.val < 14 then
      (if i.val < 11 then
      (if i.val < 10 then
      ⟨19,0,0,by decide⟩
    else
      ⟨1,2,0,by decide⟩)
    else
      (if i.val < 12 then
      ⟨3,2,0,by decide⟩
    else
      (if i.val < 13 then
      ⟨5,2,0,by decide⟩
    else
      ⟨7,2,0,by decide⟩)))
    else
      (if i.val < 16 then
      (if i.val < 15 then
      ⟨9,2,0,by decide⟩
    else
      ⟨11,2,0,by decide⟩)
    else
      (if i.val < 17 then
      ⟨1,4,0,by decide⟩
    else
      (if i.val < 18 then
      ⟨3,4,0,by decide⟩
    else
      ⟨1,1,1,by decide⟩)))))
    else
      (if i.val < 29 then
      (if i.val < 24 then
      (if i.val < 21 then
      (if i.val < 20 then
      ⟨3,1,1,by decide⟩
    else
      ⟨5,1,1,by decide⟩)
    else
      (if i.val < 22 then
      ⟨7,1,1,by decide⟩
    else
      (if i.val < 23 then
      ⟨9,1,1,by decide⟩
    else
      ⟨11,1,1,by decide⟩)))
    else
      (if i.val < 26 then
      (if i.val < 25 then
      ⟨13,1,1,by decide⟩
    else
      ⟨15,1,1,by decide⟩)
    else
      (if i.val < 27 then
      ⟨1,3,1,by decide⟩
    else
      (if i.val < 28 then
      ⟨3,3,1,by decide⟩
    else
      ⟨5,3,1,by decide⟩))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      ⟨7,3,1,by decide⟩
    else
      ⟨1,0,2,by decide⟩)
    else
      (if i.val < 32 then
      ⟨3,0,2,by decide⟩
    else
      (if i.val < 33 then
      ⟨5,0,2,by decide⟩
    else
      ⟨7,0,2,by decide⟩)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      ⟨9,0,2,by decide⟩
    else
      ⟨11,0,2,by decide⟩)
    else
      (if i.val < 37 then
      ⟨13,0,2,by decide⟩
    else
      (if i.val < 38 then
      ⟨15,0,2,by decide⟩
    else
      ⟨17,0,2,by decide⟩))))))
    else
      (if i.val < 58 then
      (if i.val < 48 then
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      ⟨19,0,2,by decide⟩
    else
      ⟨1,2,2,by decide⟩)
    else
      (if i.val < 42 then
      ⟨3,2,2,by decide⟩
    else
      ⟨5,2,2,by decide⟩))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      ⟨7,2,2,by decide⟩
    else
      ⟨9,2,2,by decide⟩)
    else
      (if i.val < 46 then
      ⟨11,2,2,by decide⟩
    else
      (if i.val < 47 then
      ⟨1,4,2,by decide⟩
    else
      ⟨3,4,2,by decide⟩))))
    else
      (if i.val < 53 then
      (if i.val < 50 then
      (if i.val < 49 then
      ⟨1,1,3,by decide⟩
    else
      ⟨3,1,3,by decide⟩)
    else
      (if i.val < 51 then
      ⟨5,1,3,by decide⟩
    else
      (if i.val < 52 then
      ⟨7,1,3,by decide⟩
    else
      ⟨9,1,3,by decide⟩)))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      ⟨11,1,3,by decide⟩
    else
      ⟨13,1,3,by decide⟩)
    else
      (if i.val < 56 then
      ⟨15,1,3,by decide⟩
    else
      (if i.val < 57 then
      ⟨1,3,3,by decide⟩
    else
      ⟨3,3,3,by decide⟩)))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      ⟨5,3,3,by decide⟩
    else
      ⟨7,3,3,by decide⟩)
    else
      (if i.val < 61 then
      ⟨1,0,4,by decide⟩
    else
      (if i.val < 62 then
      ⟨3,0,4,by decide⟩
    else
      ⟨5,0,4,by decide⟩)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      ⟨7,0,4,by decide⟩
    else
      ⟨9,0,4,by decide⟩)
    else
      (if i.val < 66 then
      ⟨11,0,4,by decide⟩
    else
      (if i.val < 67 then
      ⟨13,0,4,by decide⟩
    else
      ⟨15,0,4,by decide⟩))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      ⟨17,0,4,by decide⟩
    else
      ⟨19,0,4,by decide⟩)
    else
      (if i.val < 71 then
      ⟨1,2,4,by decide⟩
    else
      (if i.val < 72 then
      ⟨3,2,4,by decide⟩
    else
      ⟨5,2,4,by decide⟩)))
    else
      (if i.val < 75 then
      (if i.val < 74 then
      ⟨7,2,4,by decide⟩
    else
      ⟨9,2,4,by decide⟩)
    else
      (if i.val < 76 then
      ⟨11,2,4,by decide⟩
    else
      (if i.val < 77 then
      ⟨1,4,4,by decide⟩
    else
      ⟨3,4,4,by decide⟩)))))))
def rowRow0 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (-132710400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (-132710400:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (17612050268160000:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (17612050268160000:ℤ))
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
      (if j.val < 47 then
      (17612050268160000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-2337302235907620864000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 57 then
      (-2337302235907620864000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (310184314648194727909785600000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (310184314648194727909785600000000:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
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
      (310184314648194727909785600000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow1 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (81:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (132710400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (1194393600:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (1956894474240000:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (17612050268160000:ℤ))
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
      (if j.val < 47 then
      (158508452413440000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (259700248434180096000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 57 then
      (2337302235907620864000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (3829435983311046023577600000000:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (34464923849799414212198400000000:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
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
      (310184314648194727909785600000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow2 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (128:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 7 then
      (8192:ℤ)
    else
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (524288:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 12 then
      (8:ℤ)
    else
      (if j.val < 13 then
      (32:ℤ)
    else
      (128:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 17 then
      (2:ℤ)
    else
      (if j.val < 18 then
      (8:ℤ)
    else
      (309657600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1238630400:ℤ)
    else
      (4954521600:ℤ))
    else
      (if j.val < 22 then
      (19818086400:ℤ)
    else
      (if j.val < 23 then
      (79272345600:ℤ)
    else
      (317089382400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1268357529600:ℤ)
    else
      (5073430118400:ℤ))
    else
      (if j.val < 27 then
      (309657600:ℤ)
    else
      (if j.val < 28 then
      (1238630400:ℤ)
    else
      (4954521600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (19818086400:ℤ)
    else
      (47943914618880000:ℤ))
    else
      (if j.val < 32 then
      (191775658475520000:ℤ)
    else
      (if j.val < 33 then
      (767102633902080000:ℤ)
    else
      (3068410535608320000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (12273642142433280000:ℤ)
    else
      (49094568569733120000:ℤ))
    else
      (if j.val < 37 then
      (196378274278932480000:ℤ)
    else
      (if j.val < 38 then
      (785513097115729920000:ℤ)
    else
      (3142052388462919680000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (12568209553851678720000:ℤ)
    else
      (47943914618880000:ℤ))
    else
      (if j.val < 42 then
      (191775658475520000:ℤ)
    else
      (767102633902080000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))
    else
      (if j.val < 46 then
      (49094568569733120000:ℤ)
    else
      (if j.val < 47 then
      (47943914618880000:ℤ)
    else
      (191775658475520000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (7423098767743647744000000:ℤ)
    else
      (29692395070974590976000000:ℤ))
    else
      (if j.val < 51 then
      (118769580283898363904000000:ℤ)
    else
      (if j.val < 52 then
      (475078321135593455616000000:ℤ)
    else
      (1900313284542373822464000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (7601253138169495289856000000:ℤ)
    else
      (30405012552677981159424000000:ℤ))
    else
      (if j.val < 56 then
      (121620050210711924637696000000:ℤ)
    else
      (if j.val < 57 then
      (7423098767743647744000000:ℤ)
    else
      (29692395070974590976000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (118769580283898363904000000:ℤ)
    else
      (475078321135593455616000000:ℤ))
    else
      (if j.val < 61 then
      (1149309474491227687826227200000000:ℤ)
    else
      (if j.val < 62 then
      (4597237897964910751304908800000000:ℤ)
    else
      (18388951591859643005219635200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (73555806367438572020878540800000000:ℤ)
    else
      (294223225469754288083514163200000000:ℤ))
    else
      (if j.val < 66 then
      (1176892901879017152334056652800000000:ℤ)
    else
      (if j.val < 67 then
      (4707571607516068609336226611200000000:ℤ)
    else
      (18830286430064274437344906444800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (75321145720257097749379625779200000000:ℤ)
    else
      (301284582881028390997518503116800000000:ℤ))
    else
      (if j.val < 71 then
      (1149309474491227687826227200000000:ℤ)
    else
      (if j.val < 72 then
      (4597237897964910751304908800000000:ℤ)
    else
      (18388951591859643005219635200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (73555806367438572020878540800000000:ℤ)
    else
      (294223225469754288083514163200000000:ℤ))
    else
      (if j.val < 76 then
      (1176892901879017152334056652800000000:ℤ)
    else
      (if j.val < 77 then
      (1149309474491227687826227200000000:ℤ)
    else
      (4597237897964910751304908800000000:ℤ))))))))
def rowRow3 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (2:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (8:ℤ)
    else
      (32:ℤ))
    else
      (if j.val < 22 then
      (128:ℤ)
    else
      (if j.val < 23 then
      (512:ℤ)
    else
      (2048:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (8192:ℤ)
    else
      (32768:ℤ))
    else
      (if j.val < 27 then
      (2:ℤ)
    else
      (if j.val < 28 then
      (8:ℤ)
    else
      (32:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (128:ℤ)
    else
      (619315200:ℤ))
    else
      (if j.val < 32 then
      (2477260800:ℤ)
    else
      (if j.val < 33 then
      (9909043200:ℤ)
    else
      (39636172800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (158544691200:ℤ)
    else
      (634178764800:ℤ))
    else
      (if j.val < 37 then
      (2536715059200:ℤ)
    else
      (if j.val < 38 then
      (10146860236800:ℤ)
    else
      (40587440947200:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (162349763788800:ℤ)
    else
      (619315200:ℤ))
    else
      (if j.val < 42 then
      (2477260800:ℤ)
    else
      (9909043200:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (39636172800:ℤ)
    else
      (158544691200:ℤ))
    else
      (if j.val < 46 then
      (634178764800:ℤ)
    else
      (if j.val < 47 then
      (619315200:ℤ)
    else
      (2477260800:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (143831743856640000:ℤ)
    else
      (575326975426560000:ℤ))
    else
      (if j.val < 51 then
      (2301307901706240000:ℤ)
    else
      (if j.val < 52 then
      (9205231606824960000:ℤ)
    else
      (36820926427299840000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (147283705709199360000:ℤ)
    else
      (589134822836797440000:ℤ))
    else
      (if j.val < 56 then
      (2356539291347189760000:ℤ)
    else
      (if j.val < 57 then
      (143831743856640000:ℤ)
    else
      (575326975426560000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (2301307901706240000:ℤ)
    else
      (9205231606824960000:ℤ))
    else
      (if j.val < 61 then
      (29692395070974590976000000:ℤ)
    else
      (if j.val < 62 then
      (118769580283898363904000000:ℤ)
    else
      (475078321135593455616000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1900313284542373822464000000:ℤ)
    else
      (7601253138169495289856000000:ℤ))
    else
      (if j.val < 66 then
      (30405012552677981159424000000:ℤ)
    else
      (if j.val < 67 then
      (121620050210711924637696000000:ℤ)
    else
      (486480200842847698550784000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1945920803371390794203136000000:ℤ)
    else
      (7783683213485563176812544000000:ℤ))
    else
      (if j.val < 71 then
      (29692395070974590976000000:ℤ)
    else
      (if j.val < 72 then
      (118769580283898363904000000:ℤ)
    else
      (475078321135593455616000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1900313284542373822464000000:ℤ)
    else
      (7601253138169495289856000000:ℤ))
    else
      (if j.val < 76 then
      (30405012552677981159424000000:ℤ)
    else
      (if j.val < 77 then
      (29692395070974590976000000:ℤ)
    else
      (118769580283898363904000000:ℤ))))))))
def rowRow4 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (128:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 7 then
      (8192:ℤ)
    else
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (524288:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 12 then
      (8:ℤ)
    else
      (if j.val < 13 then
      (32:ℤ)
    else
      (128:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 17 then
      (2:ℤ)
    else
      (if j.val < 18 then
      (8:ℤ)
    else
      (619315200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (2477260800:ℤ)
    else
      (9909043200:ℤ))
    else
      (if j.val < 22 then
      (39636172800:ℤ)
    else
      (if j.val < 23 then
      (158544691200:ℤ)
    else
      (634178764800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (2536715059200:ℤ)
    else
      (10146860236800:ℤ))
    else
      (if j.val < 27 then
      (619315200:ℤ)
    else
      (if j.val < 28 then
      (2477260800:ℤ)
    else
      (9909043200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (39636172800:ℤ)
    else
      (191775658475520000:ℤ))
    else
      (if j.val < 32 then
      (767102633902080000:ℤ)
    else
      (if j.val < 33 then
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (49094568569733120000:ℤ)
    else
      (196378274278932480000:ℤ))
    else
      (if j.val < 37 then
      (785513097115729920000:ℤ)
    else
      (if j.val < 38 then
      (3142052388462919680000:ℤ)
    else
      (12568209553851678720000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (50272838215406714880000:ℤ)
    else
      (191775658475520000:ℤ))
    else
      (if j.val < 42 then
      (767102633902080000:ℤ)
    else
      (3068410535608320000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (12273642142433280000:ℤ)
    else
      (49094568569733120000:ℤ))
    else
      (if j.val < 46 then
      (196378274278932480000:ℤ)
    else
      (if j.val < 47 then
      (191775658475520000:ℤ)
    else
      (767102633902080000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (59384790141949181952000000:ℤ)
    else
      (237539160567796727808000000:ℤ))
    else
      (if j.val < 51 then
      (950156642271186911232000000:ℤ)
    else
      (if j.val < 52 then
      (3800626569084747644928000000:ℤ)
    else
      (15202506276338990579712000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (60810025105355962318848000000:ℤ)
    else
      (243240100421423849275392000000:ℤ))
    else
      (if j.val < 56 then
      (972960401685695397101568000000:ℤ)
    else
      (if j.val < 57 then
      (59384790141949181952000000:ℤ)
    else
      (237539160567796727808000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (950156642271186911232000000:ℤ)
    else
      (3800626569084747644928000000:ℤ))
    else
      (if j.val < 61 then
      (18388951591859643005219635200000000:ℤ)
    else
      (if j.val < 62 then
      (73555806367438572020878540800000000:ℤ)
    else
      (294223225469754288083514163200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1176892901879017152334056652800000000:ℤ)
    else
      (4707571607516068609336226611200000000:ℤ))
    else
      (if j.val < 66 then
      (18830286430064274437344906444800000000:ℤ)
    else
      (if j.val < 67 then
      (75321145720257097749379625779200000000:ℤ)
    else
      (301284582881028390997518503116800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1205138331524113563990074012467200000000:ℤ)
    else
      (4820553326096454255960296049868800000000:ℤ))
    else
      (if j.val < 71 then
      (18388951591859643005219635200000000:ℤ)
    else
      (if j.val < 72 then
      (73555806367438572020878540800000000:ℤ)
    else
      (294223225469754288083514163200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1176892901879017152334056652800000000:ℤ)
    else
      (4707571607516068609336226611200000000:ℤ))
    else
      (if j.val < 76 then
      (18830286430064274437344906444800000000:ℤ)
    else
      (if j.val < 77 then
      (18388951591859643005219635200000000:ℤ)
    else
      (73555806367438572020878540800000000:ℤ))))))))
def rowRow5 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (128:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 7 then
      (8192:ℤ)
    else
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (524288:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 12 then
      (8:ℤ)
    else
      (if j.val < 13 then
      (32:ℤ)
    else
      (128:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 17 then
      (2:ℤ)
    else
      (if j.val < 18 then
      (8:ℤ)
    else
      (154828800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (619315200:ℤ)
    else
      (2477260800:ℤ))
    else
      (if j.val < 22 then
      (9909043200:ℤ)
    else
      (if j.val < 23 then
      (39636172800:ℤ)
    else
      (158544691200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (634178764800:ℤ)
    else
      (2536715059200:ℤ))
    else
      (if j.val < 27 then
      (154828800:ℤ)
    else
      (if j.val < 28 then
      (619315200:ℤ)
    else
      (2477260800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (9909043200:ℤ)
    else
      (11985978654720000:ℤ))
    else
      (if j.val < 32 then
      (47943914618880000:ℤ)
    else
      (if j.val < 33 then
      (191775658475520000:ℤ)
    else
      (767102633902080000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))
    else
      (if j.val < 37 then
      (49094568569733120000:ℤ)
    else
      (if j.val < 38 then
      (196378274278932480000:ℤ)
    else
      (785513097115729920000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (3142052388462919680000:ℤ)
    else
      (11985978654720000:ℤ))
    else
      (if j.val < 42 then
      (47943914618880000:ℤ)
    else
      (191775658475520000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (767102633902080000:ℤ)
    else
      (3068410535608320000:ℤ))
    else
      (if j.val < 46 then
      (12273642142433280000:ℤ)
    else
      (if j.val < 47 then
      (11985978654720000:ℤ)
    else
      (47943914618880000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (927887345967955968000000:ℤ)
    else
      (3711549383871823872000000:ℤ))
    else
      (if j.val < 51 then
      (14846197535487295488000000:ℤ)
    else
      (if j.val < 52 then
      (59384790141949181952000000:ℤ)
    else
      (237539160567796727808000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (950156642271186911232000000:ℤ)
    else
      (3800626569084747644928000000:ℤ))
    else
      (if j.val < 56 then
      (15202506276338990579712000000:ℤ)
    else
      (if j.val < 57 then
      (927887345967955968000000:ℤ)
    else
      (3711549383871823872000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (14846197535487295488000000:ℤ)
    else
      (59384790141949181952000000:ℤ))
    else
      (if j.val < 61 then
      (71831842155701730489139200000000:ℤ)
    else
      (if j.val < 62 then
      (287327368622806921956556800000000:ℤ)
    else
      (1149309474491227687826227200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (4597237897964910751304908800000000:ℤ)
    else
      (18388951591859643005219635200000000:ℤ))
    else
      (if j.val < 66 then
      (73555806367438572020878540800000000:ℤ)
    else
      (if j.val < 67 then
      (294223225469754288083514163200000000:ℤ)
    else
      (1176892901879017152334056652800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (4707571607516068609336226611200000000:ℤ)
    else
      (18830286430064274437344906444800000000:ℤ))
    else
      (if j.val < 71 then
      (71831842155701730489139200000000:ℤ)
    else
      (if j.val < 72 then
      (287327368622806921956556800000000:ℤ)
    else
      (1149309474491227687826227200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (4597237897964910751304908800000000:ℤ)
    else
      (18388951591859643005219635200000000:ℤ))
    else
      (if j.val < 76 then
      (73555806367438572020878540800000000:ℤ)
    else
      (if j.val < 77 then
      (71831842155701730489139200000000:ℤ)
    else
      (287327368622806921956556800000000:ℤ))))))))
def rowRow6 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 12 then
      (16:ℤ)
    else
      (if j.val < 13 then
      (64:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1024:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 17 then
      (8:ℤ)
    else
      (if j.val < 18 then
      (32:ℤ)
    else
      (309657600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1238630400:ℤ)
    else
      (4954521600:ℤ))
    else
      (if j.val < 22 then
      (19818086400:ℤ)
    else
      (if j.val < 23 then
      (79272345600:ℤ)
    else
      (317089382400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1268357529600:ℤ)
    else
      (5073430118400:ℤ))
    else
      (if j.val < 27 then
      (928972800:ℤ)
    else
      (if j.val < 28 then
      (3715891200:ℤ)
    else
      (14863564800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (59454259200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (95887829237760000:ℤ))
    else
      (if j.val < 42 then
      (383551316951040000:ℤ)
    else
      (1534205267804160000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (6136821071216640000:ℤ)
    else
      (24547284284866560000:ℤ))
    else
      (if j.val < 46 then
      (98189137139466240000:ℤ)
    else
      (if j.val < 47 then
      (191775658475520000:ℤ)
    else
      (767102633902080000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (7423098767743647744000000:ℤ)
    else
      (29692395070974590976000000:ℤ))
    else
      (if j.val < 51 then
      (118769580283898363904000000:ℤ)
    else
      (if j.val < 52 then
      (475078321135593455616000000:ℤ)
    else
      (1900313284542373822464000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (7601253138169495289856000000:ℤ)
    else
      (30405012552677981159424000000:ℤ))
    else
      (if j.val < 56 then
      (121620050210711924637696000000:ℤ)
    else
      (if j.val < 57 then
      (22269296303230943232000000:ℤ)
    else
      (89077185212923772928000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (356308740851695091712000000:ℤ)
    else
      (1425234963406780366848000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (2298618948982455375652454400000000:ℤ)
    else
      (if j.val < 72 then
      (9194475795929821502609817600000000:ℤ)
    else
      (36777903183719286010439270400000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (147111612734877144041757081600000000:ℤ)
    else
      (588446450939508576167028326400000000:ℤ))
    else
      (if j.val < 76 then
      (2353785803758034304668113305600000000:ℤ)
    else
      (if j.val < 77 then
      (4597237897964910751304908800000000:ℤ)
    else
      (18388951591859643005219635200000000:ℤ))))))))
def rowRow7 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (128:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 7 then
      (8192:ℤ)
    else
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (524288:ℤ)
    else
      (18:ℤ))
    else
      (if j.val < 12 then
      (72:ℤ)
    else
      (if j.val < 13 then
      (288:ℤ)
    else
      (1152:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (4608:ℤ)
    else
      (18432:ℤ))
    else
      (if j.val < 17 then
      (162:ℤ)
    else
      (if j.val < 18 then
      (648:ℤ)
    else
      (-309657600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-1238630400:ℤ)
    else
      (-4954521600:ℤ))
    else
      (if j.val < 22 then
      (-19818086400:ℤ)
    else
      (if j.val < 23 then
      (-79272345600:ℤ)
    else
      (-317089382400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-1268357529600:ℤ)
    else
      (-5073430118400:ℤ))
    else
      (if j.val < 27 then
      (-2786918400:ℤ)
    else
      (if j.val < 28 then
      (-11147673600:ℤ)
    else
      (-44590694400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-178362777600:ℤ)
    else
      (5327101624320000:ℤ))
    else
      (if j.val < 32 then
      (21308406497280000:ℤ)
    else
      (if j.val < 33 then
      (85233625989120000:ℤ)
    else
      (340934503956480000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (1363738015825920000:ℤ)
    else
      (5454952063303680000:ℤ))
    else
      (if j.val < 37 then
      (21819808253214720000:ℤ)
    else
      (if j.val < 38 then
      (87279233012858880000:ℤ)
    else
      (349116932051435520000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1396467728205742080000:ℤ)
    else
      (47943914618880000:ℤ))
    else
      (if j.val < 42 then
      (191775658475520000:ℤ)
    else
      (767102633902080000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))
    else
      (if j.val < 46 then
      (49094568569733120000:ℤ)
    else
      (if j.val < 47 then
      (431495231569920000:ℤ)
    else
      (1725980926279680000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-824788751971516416000000:ℤ)
    else
      (-3299155007886065664000000:ℤ))
    else
      (if j.val < 51 then
      (-13196620031544262656000000:ℤ)
    else
      (if j.val < 52 then
      (-52786480126177050624000000:ℤ)
    else
      (-211145920504708202496000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-844583682018832809984000000:ℤ)
    else
      (-3378334728075331239936000000:ℤ))
    else
      (if j.val < 56 then
      (-13513338912301324959744000000:ℤ)
    else
      (if j.val < 57 then
      (-7423098767743647744000000:ℤ)
    else
      (-29692395070974590976000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-118769580283898363904000000:ℤ)
    else
      (-475078321135593455616000000:ℤ))
    else
      (if j.val < 61 then
      (14189005857916391207731200000000:ℤ)
    else
      (if j.val < 62 then
      (56756023431665564830924800000000:ℤ)
    else
      (227024093726662259323699200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (908096374906649037294796800000000:ℤ)
    else
      (3632385499626596149179187200000000:ℤ))
    else
      (if j.val < 66 then
      (14529541998506384596716748800000000:ℤ)
    else
      (if j.val < 67 then
      (58118167994025538386866995200000000:ℤ)
    else
      (232472671976102153547467980800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (929890687904408614189871923200000000:ℤ)
    else
      (3719562751617634456759487692800000000:ℤ))
    else
      (if j.val < 71 then
      (127701052721247520869580800000000:ℤ)
    else
      (if j.val < 72 then
      (510804210884990083478323200000000:ℤ)
    else
      (2043216843539960333913292800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (8172867374159841335653171200000000:ℤ)
    else
      (32691469496639365342612684800000000:ℤ))
    else
      (if j.val < 76 then
      (130765877986557461370450739200000000:ℤ)
    else
      (if j.val < 77 then
      (1149309474491227687826227200000000:ℤ)
    else
      (4597237897964910751304908800000000:ℤ))))))))
def rowRow8 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (6:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (24:ℤ)
    else
      (96:ℤ))
    else
      (if j.val < 22 then
      (384:ℤ)
    else
      (if j.val < 23 then
      (1536:ℤ)
    else
      (6144:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (24576:ℤ)
    else
      (98304:ℤ))
    else
      (if j.val < 27 then
      (54:ℤ)
    else
      (if j.val < 28 then
      (216:ℤ)
    else
      (864:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (3456:ℤ)
    else
      (-206438400:ℤ))
    else
      (if j.val < 32 then
      (-825753600:ℤ)
    else
      (if j.val < 33 then
      (-3303014400:ℤ)
    else
      (-13212057600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-52848230400:ℤ)
    else
      (-211392921600:ℤ))
    else
      (if j.val < 37 then
      (-845571686400:ℤ)
    else
      (if j.val < 38 then
      (-3382286745600:ℤ)
    else
      (-13529146982400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-54116587929600:ℤ)
    else
      (-1857945600:ℤ))
    else
      (if j.val < 42 then
      (-7431782400:ℤ)
    else
      (-29727129600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-118908518400:ℤ)
    else
      (-475634073600:ℤ))
    else
      (if j.val < 46 then
      (-1902536294400:ℤ)
    else
      (if j.val < 47 then
      (-16721510400:ℤ)
    else
      (-66886041600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (47943914618880000:ℤ)
    else
      (191775658475520000:ℤ))
    else
      (if j.val < 51 then
      (767102633902080000:ℤ)
    else
      (if j.val < 52 then
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (49094568569733120000:ℤ)
    else
      (196378274278932480000:ℤ))
    else
      (if j.val < 56 then
      (785513097115729920000:ℤ)
    else
      (if j.val < 57 then
      (431495231569920000:ℤ)
    else
      (1725980926279680000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (6903923705118720000:ℤ)
    else
      (27615694820474880000:ℤ))
    else
      (if j.val < 61 then
      (-1099718335962021888000000:ℤ)
    else
      (if j.val < 62 then
      (-4398873343848087552000000:ℤ)
    else
      (-17595493375392350208000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-70381973501569400832000000:ℤ)
    else
      (-281527894006277603328000000:ℤ))
    else
      (if j.val < 66 then
      (-1126111576025110413312000000:ℤ)
    else
      (if j.val < 67 then
      (-4504446304100441653248000000:ℤ)
    else
      (-18017785216401766612992000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-72071140865607066451968000000:ℤ)
    else
      (-288284563462428265807872000000:ℤ))
    else
      (if j.val < 71 then
      (-9897465023658196992000000:ℤ)
    else
      (if j.val < 72 then
      (-39589860094632787968000000:ℤ)
    else
      (-158359440378531151872000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-633437761514124607488000000:ℤ)
    else
      (-2533751046056498429952000000:ℤ))
    else
      (if j.val < 76 then
      (-10135004184225993719808000000:ℤ)
    else
      (if j.val < 77 then
      (-89077185212923772928000000:ℤ)
    else
      (-356308740851695091712000000:ℤ))))))))
def rowRow9 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (128:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 7 then
      (8192:ℤ)
    else
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (524288:ℤ)
    else
      (18:ℤ))
    else
      (if j.val < 12 then
      (72:ℤ)
    else
      (if j.val < 13 then
      (288:ℤ)
    else
      (1152:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (4608:ℤ)
    else
      (18432:ℤ))
    else
      (if j.val < 17 then
      (162:ℤ)
    else
      (if j.val < 18 then
      (648:ℤ)
    else
      (-619315200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-2477260800:ℤ)
    else
      (-9909043200:ℤ))
    else
      (if j.val < 22 then
      (-39636172800:ℤ)
    else
      (if j.val < 23 then
      (-158544691200:ℤ)
    else
      (-634178764800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-2536715059200:ℤ)
    else
      (-10146860236800:ℤ))
    else
      (if j.val < 27 then
      (-5573836800:ℤ)
    else
      (if j.val < 28 then
      (-22295347200:ℤ)
    else
      (-89181388800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-356725555200:ℤ)
    else
      (21308406497280000:ℤ))
    else
      (if j.val < 32 then
      (85233625989120000:ℤ)
    else
      (if j.val < 33 then
      (340934503956480000:ℤ)
    else
      (1363738015825920000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (5454952063303680000:ℤ)
    else
      (21819808253214720000:ℤ))
    else
      (if j.val < 37 then
      (87279233012858880000:ℤ)
    else
      (if j.val < 38 then
      (349116932051435520000:ℤ)
    else
      (1396467728205742080000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (5585870912822968320000:ℤ)
    else
      (191775658475520000:ℤ))
    else
      (if j.val < 42 then
      (767102633902080000:ℤ)
    else
      (3068410535608320000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (12273642142433280000:ℤ)
    else
      (49094568569733120000:ℤ))
    else
      (if j.val < 46 then
      (196378274278932480000:ℤ)
    else
      (if j.val < 47 then
      (1725980926279680000:ℤ)
    else
      (6903923705118720000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-6598310015772131328000000:ℤ)
    else
      (-26393240063088525312000000:ℤ))
    else
      (if j.val < 51 then
      (-105572960252354101248000000:ℤ)
    else
      (if j.val < 52 then
      (-422291841009416404992000000:ℤ)
    else
      (-1689167364037665619968000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-6756669456150662479872000000:ℤ)
    else
      (-27026677824602649919488000000:ℤ))
    else
      (if j.val < 56 then
      (-108106711298410599677952000000:ℤ)
    else
      (if j.val < 57 then
      (-59384790141949181952000000:ℤ)
    else
      (-237539160567796727808000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-950156642271186911232000000:ℤ)
    else
      (-3800626569084747644928000000:ℤ))
    else
      (if j.val < 61 then
      (227024093726662259323699200000000:ℤ)
    else
      (if j.val < 62 then
      (908096374906649037294796800000000:ℤ)
    else
      (3632385499626596149179187200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (14529541998506384596716748800000000:ℤ)
    else
      (58118167994025538386866995200000000:ℤ))
    else
      (if j.val < 66 then
      (232472671976102153547467980800000000:ℤ)
    else
      (if j.val < 67 then
      (929890687904408614189871923200000000:ℤ)
    else
      (3719562751617634456759487692800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (14878251006470537827037950771200000000:ℤ)
    else
      (59513004025882151308151803084800000000:ℤ))
    else
      (if j.val < 71 then
      (2043216843539960333913292800000000:ℤ)
    else
      (if j.val < 72 then
      (8172867374159841335653171200000000:ℤ)
    else
      (32691469496639365342612684800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (130765877986557461370450739200000000:ℤ)
    else
      (523063511946229845481802956800000000:ℤ))
    else
      (if j.val < 76 then
      (2092254047784919381927211827200000000:ℤ)
    else
      (if j.val < 77 then
      (18388951591859643005219635200000000:ℤ)
    else
      (73555806367438572020878540800000000:ℤ))))))))
def rowRow10 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (128:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (512:ℤ)
    else
      (2048:ℤ))
    else
      (if j.val < 7 then
      (8192:ℤ)
    else
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (524288:ℤ)
    else
      (18:ℤ))
    else
      (if j.val < 12 then
      (72:ℤ)
    else
      (if j.val < 13 then
      (288:ℤ)
    else
      (1152:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (4608:ℤ)
    else
      (18432:ℤ))
    else
      (if j.val < 17 then
      (162:ℤ)
    else
      (if j.val < 18 then
      (648:ℤ)
    else
      (-154828800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-619315200:ℤ)
    else
      (-2477260800:ℤ))
    else
      (if j.val < 22 then
      (-9909043200:ℤ)
    else
      (if j.val < 23 then
      (-39636172800:ℤ)
    else
      (-158544691200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-634178764800:ℤ)
    else
      (-2536715059200:ℤ))
    else
      (if j.val < 27 then
      (-1393459200:ℤ)
    else
      (if j.val < 28 then
      (-5573836800:ℤ)
    else
      (-22295347200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-89181388800:ℤ)
    else
      (1331775406080000:ℤ))
    else
      (if j.val < 32 then
      (5327101624320000:ℤ)
    else
      (if j.val < 33 then
      (21308406497280000:ℤ)
    else
      (85233625989120000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (340934503956480000:ℤ)
    else
      (1363738015825920000:ℤ))
    else
      (if j.val < 37 then
      (5454952063303680000:ℤ)
    else
      (if j.val < 38 then
      (21819808253214720000:ℤ)
    else
      (87279233012858880000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (349116932051435520000:ℤ)
    else
      (11985978654720000:ℤ))
    else
      (if j.val < 42 then
      (47943914618880000:ℤ)
    else
      (191775658475520000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (767102633902080000:ℤ)
    else
      (3068410535608320000:ℤ))
    else
      (if j.val < 46 then
      (12273642142433280000:ℤ)
    else
      (if j.val < 47 then
      (107873807892480000:ℤ)
    else
      (431495231569920000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-103098593996439552000000:ℤ)
    else
      (-412394375985758208000000:ℤ))
    else
      (if j.val < 51 then
      (-1649577503943032832000000:ℤ)
    else
      (if j.val < 52 then
      (-6598310015772131328000000:ℤ)
    else
      (-26393240063088525312000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-105572960252354101248000000:ℤ)
    else
      (-422291841009416404992000000:ℤ))
    else
      (if j.val < 56 then
      (-1689167364037665619968000000:ℤ)
    else
      (if j.val < 57 then
      (-927887345967955968000000:ℤ)
    else
      (-3711549383871823872000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-14846197535487295488000000:ℤ)
    else
      (-59384790141949181952000000:ℤ))
    else
      (if j.val < 61 then
      (886812866119774450483200000000:ℤ)
    else
      (if j.val < 62 then
      (3547251464479097801932800000000:ℤ)
    else
      (14189005857916391207731200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (56756023431665564830924800000000:ℤ)
    else
      (227024093726662259323699200000000:ℤ))
    else
      (if j.val < 66 then
      (908096374906649037294796800000000:ℤ)
    else
      (if j.val < 67 then
      (3632385499626596149179187200000000:ℤ)
    else
      (14529541998506384596716748800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (58118167994025538386866995200000000:ℤ)
    else
      (232472671976102153547467980800000000:ℤ))
    else
      (if j.val < 71 then
      (7981315795077970054348800000000:ℤ)
    else
      (if j.val < 72 then
      (31925263180311880217395200000000:ℤ)
    else
      (127701052721247520869580800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (510804210884990083478323200000000:ℤ)
    else
      (2043216843539960333913292800000000:ℤ))
    else
      (if j.val < 76 then
      (8172867374159841335653171200000000:ℤ)
    else
      (if j.val < 77 then
      (71831842155701730489139200000000:ℤ)
    else
      (287327368622806921956556800000000:ℤ))))))))
def rowRow11 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 12 then
      (48:ℤ)
    else
      (if j.val < 13 then
      (192:ℤ)
    else
      (768:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (3072:ℤ)
    else
      (12288:ℤ))
    else
      (if j.val < 17 then
      (216:ℤ)
    else
      (if j.val < 18 then
      (864:ℤ)
    else
      (-103219200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-412876800:ℤ)
    else
      (-1651507200:ℤ))
    else
      (if j.val < 22 then
      (-6606028800:ℤ)
    else
      (if j.val < 23 then
      (-26424115200:ℤ)
    else
      (-105696460800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-422785843200:ℤ)
    else
      (-1691143372800:ℤ))
    else
      (if j.val < 27 then
      (-2786918400:ℤ)
    else
      (if j.val < 28 then
      (-11147673600:ℤ)
    else
      (-44590694400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-178362777600:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (31962609745920000:ℤ))
    else
      (if j.val < 42 then
      (127850438983680000:ℤ)
    else
      (511401755934720000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2045607023738880000:ℤ)
    else
      (8182428094955520000:ℤ))
    else
      (if j.val < 46 then
      (32729712379822080000:ℤ)
    else
      (if j.val < 47 then
      (575326975426560000:ℤ)
    else
      (2301307901706240000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-274929583990505472000000:ℤ)
    else
      (-1099718335962021888000000:ℤ))
    else
      (if j.val < 51 then
      (-4398873343848087552000000:ℤ)
    else
      (if j.val < 52 then
      (-17595493375392350208000000:ℤ)
    else
      (-70381973501569400832000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-281527894006277603328000000:ℤ)
    else
      (-1126111576025110413312000000:ℤ))
    else
      (if j.val < 56 then
      (-4504446304100441653248000000:ℤ)
    else
      (if j.val < 57 then
      (-7423098767743647744000000:ℤ)
    else
      (-29692395070974590976000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-118769580283898363904000000:ℤ)
    else
      (-475078321135593455616000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (85134035147498347246387200000000:ℤ)
    else
      (if j.val < 72 then
      (340536140589993388985548800000000:ℤ)
    else
      (1362144562359973555942195200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (5448578249439894223768780800000000:ℤ)
    else
      (21794312997759576895075123200000000:ℤ))
    else
      (if j.val < 76 then
      (87177251991038307580300492800000000:ℤ)
    else
      (if j.val < 77 then
      (1532412632654970250434969600000000:ℤ)
    else
      (6129650530619881001739878400000000:ℤ))))))))
def rowRow12 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 3 then
      (80:ℤ)
    else
      (448:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (2304:ℤ)
    else
      (11264:ℤ))
    else
      (if j.val < 7 then
      (53248:ℤ)
    else
      (if j.val < 8 then
      (245760:ℤ)
    else
      (1114112:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (4980736:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 12 then
      (12:ℤ)
    else
      (if j.val < 13 then
      (80:ℤ)
    else
      (448:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (2304:ℤ)
    else
      (11264:ℤ))
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (if j.val < 18 then
      (12:ℤ)
    else
      (154828800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1857945600:ℤ)
    else
      (12386304000:ℤ))
    else
      (if j.val < 22 then
      (69363302400:ℤ)
    else
      (if j.val < 23 then
      (356725555200:ℤ)
    else
      (1743991603200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (8244323942400:ℤ)
    else
      (38050725888000:ℤ))
    else
      (if j.val < 27 then
      (154828800:ℤ)
    else
      (if j.val < 28 then
      (1857945600:ℤ)
    else
      (12386304000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (69363302400:ℤ)
    else
      (23971957309440000:ℤ))
    else
      (if j.val < 32 then
      (287663487713280000:ℤ)
    else
      (if j.val < 33 then
      (1917756584755200000:ℤ)
    else
      (10739436874629120000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (55231389640949760000:ℤ)
    else
      (270020127133532160000:ℤ))
    else
      (if j.val < 37 then
      (1276458782813061120000:ℤ)
    else
      (if j.val < 38 then
      (5891348228367974400000:ℤ)
    else
      (26707445301934817280000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (119397990761590947840000:ℤ)
    else
      (23971957309440000:ℤ))
    else
      (if j.val < 42 then
      (287663487713280000:ℤ)
    else
      (1917756584755200000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (10739436874629120000:ℤ)
    else
      (55231389640949760000:ℤ))
    else
      (if j.val < 46 then
      (270020127133532160000:ℤ)
    else
      (if j.val < 47 then
      (23971957309440000:ℤ)
    else
      (287663487713280000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (3711549383871823872000000:ℤ)
    else
      (44538592606461886464000000:ℤ))
    else
      (if j.val < 51 then
      (296923950709745909760000000:ℤ)
    else
      (if j.val < 52 then
      (1662774123974577094656000000:ℤ)
    else
      (8551409780440682201088000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (41806892259932224094208000000:ℤ)
    else
      (197632581592406877536256000000:ℤ))
    else
      (if j.val < 56 then
      (912150376580339434782720000000:ℤ)
    else
      (if j.val < 57 then
      (3711549383871823872000000:ℤ)
    else
      (44538592606461886464000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (296923950709745909760000000:ℤ)
    else
      (1662774123974577094656000000:ℤ))
    else
      (if j.val < 61 then
      (574654737245613843913113600000000:ℤ)
    else
      (if j.val < 62 then
      (6895856846947366126957363200000000:ℤ)
    else
      (45972378979649107513049088000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (257445322286035002073074892800000000:ℤ)
    else
      (1324004514613894296375813734400000000:ℤ))
    else
      (if j.val < 66 then
      (6472910960334594337837311590400000000:ℤ)
    else
      (if j.val < 67 then
      (30599215448854445960685472972800000000:ℤ)
    else
      (141227148225482058280086798336000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (640229738622185330869726819123200000000:ℤ)
    else
      (2862203537369769714476425779609600000000:ℤ))
    else
      (if j.val < 71 then
      (574654737245613843913113600000000:ℤ)
    else
      (if j.val < 72 then
      (6895856846947366126957363200000000:ℤ)
    else
      (45972378979649107513049088000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (257445322286035002073074892800000000:ℤ)
    else
      (1324004514613894296375813734400000000:ℤ))
    else
      (if j.val < 76 then
      (6472910960334594337837311590400000000:ℤ)
    else
      (if j.val < 77 then
      (574654737245613843913113600000000:ℤ)
    else
      (6895856846947366126957363200000000:ℤ))))))))
def rowRow13 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 3 then
      (80:ℤ)
    else
      (448:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (2304:ℤ)
    else
      (11264:ℤ))
    else
      (if j.val < 7 then
      (53248:ℤ)
    else
      (if j.val < 8 then
      (245760:ℤ)
    else
      (1114112:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (4980736:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 12 then
      (108:ℤ)
    else
      (if j.val < 13 then
      (720:ℤ)
    else
      (4032:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (20736:ℤ)
    else
      (101376:ℤ))
    else
      (if j.val < 17 then
      (81:ℤ)
    else
      (if j.val < 18 then
      (972:ℤ)
    else
      (-154828800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-1857945600:ℤ)
    else
      (-12386304000:ℤ))
    else
      (if j.val < 22 then
      (-69363302400:ℤ)
    else
      (if j.val < 23 then
      (-356725555200:ℤ)
    else
      (-1743991603200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-8244323942400:ℤ)
    else
      (-38050725888000:ℤ))
    else
      (if j.val < 27 then
      (-1393459200:ℤ)
    else
      (if j.val < 28 then
      (-16721510400:ℤ)
    else
      (-111476736000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-624269721600:ℤ)
    else
      (2663550812160000:ℤ))
    else
      (if j.val < 32 then
      (31962609745920000:ℤ)
    else
      (if j.val < 33 then
      (213084064972800000:ℤ)
    else
      (1193270763847680000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (6136821071216640000:ℤ)
    else
      (30002236348170240000:ℤ))
    else
      (if j.val < 37 then
      (141828753645895680000:ℤ)
    else
      (if j.val < 38 then
      (654594247596441600000:ℤ)
    else
      (2967493922437201920000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (13266443417954549760000:ℤ)
    else
      (23971957309440000:ℤ))
    else
      (if j.val < 42 then
      (287663487713280000:ℤ)
    else
      (1917756584755200000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (10739436874629120000:ℤ)
    else
      (55231389640949760000:ℤ))
    else
      (if j.val < 46 then
      (270020127133532160000:ℤ)
    else
      (if j.val < 47 then
      (215747615784960000:ℤ)
    else
      (2588971389419520000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-412394375985758208000000:ℤ)
    else
      (-4948732511829098496000000:ℤ))
    else
      (if j.val < 51 then
      (-32991550078860656640000000:ℤ)
    else
      (if j.val < 52 then
      (-184752680441619677184000000:ℤ)
    else
      (-950156642271186911232000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-4645210251103580454912000000:ℤ)
    else
      (-21959175732489653059584000000:ℤ))
    else
      (if j.val < 56 then
      (-101350041842259937198080000000:ℤ)
    else
      (if j.val < 57 then
      (-3711549383871823872000000:ℤ)
    else
      (-44538592606461886464000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-296923950709745909760000000:ℤ)
    else
      (-1662774123974577094656000000:ℤ))
    else
      (if j.val < 61 then
      (7094502928958195603865600000000:ℤ)
    else
      (if j.val < 62 then
      (85134035147498347246387200000000:ℤ)
    else
      (567560234316655648309248000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (3178337312173271630531788800000000:ℤ)
    else
      (16345734748319682671306342400000000:ℤ))
    else
      (if j.val < 66 then
      (79912480991785115281942118400000000:ℤ)
    else
      (if j.val < 67 then
      (377768091961165999514635468800000000:ℤ)
    else
      (1743545039820766151606009856000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (7904070847187473220613911347200000000:ℤ)
    else
      (35335846140367527339215133081600000000:ℤ))
    else
      (if j.val < 71 then
      (63850526360623760434790400000000:ℤ)
    else
      (if j.val < 72 then
      (766206316327485125217484800000000:ℤ)
    else
      (5108042108849900834783232000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (28605035809559444674786099200000000:ℤ)
    else
      (147111612734877144041757081600000000:ℤ))
    else
      (if j.val < 76 then
      (719212328926066037537479065600000000:ℤ)
    else
      (if j.val < 77 then
      (574654737245613843913113600000000:ℤ)
    else
      (6895856846947366126957363200000000:ℤ))))))))
def rowRow14 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (1024:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 7 then
      (67108864:ℤ)
    else
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 12 then
      (64:ℤ)
    else
      (if j.val < 13 then
      (1024:ℤ)
    else
      (16384:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (if j.val < 18 then
      (64:ℤ)
    else
      (-990904320:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-15854469120:ℤ)
    else
      (-253671505920:ℤ))
    else
      (if j.val < 22 then
      (-4058744094720:ℤ)
    else
      (if j.val < 23 then
      (-64939905515520:ℤ)
    else
      (-1039038488248320:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-16624615811973120:ℤ)
    else
      (-265993852991569920:ℤ))
    else
      (if j.val < 27 then
      (-990904320:ℤ)
    else
      (if j.val < 28 then
      (-15854469120:ℤ)
    else
      (-253671505920:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-4058744094720:ℤ)
    else
      (245472842848665600:ℤ))
    else
      (if j.val < 32 then
      (3927565485578649600:ℤ)
    else
      (if j.val < 33 then
      (62841047769258393600:ℤ)
    else
      (1005456764308134297600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (16087308228930148761600:ℤ)
    else
      (257396931662882380185600:ℤ))
    else
      (if j.val < 37 then
      (4118350906606118082969600:ℤ)
    else
      (if j.val < 38 then
      (65893614505697889327513600:ℤ)
    else
      (1054297832091166229240217600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (16868765313458659667843481600:ℤ)
    else
      (245472842848665600:ℤ))
    else
      (if j.val < 42 then
      (3927565485578649600:ℤ)
    else
      (62841047769258393600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1005456764308134297600:ℤ)
    else
      (16087308228930148761600:ℤ))
    else
      (if j.val < 46 then
      (257396931662882380185600:ℤ)
    else
      (if j.val < 47 then
      (245472842848665600:ℤ)
    else
      (3927565485578649600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-60810025105355962318848000:ℤ)
    else
      (-972960401685695397101568000:ℤ))
    else
      (if j.val < 51 then
      (-15567366426971126353625088000:ℤ)
    else
      (if j.val < 52 then
      (-249077862831538021658001408000:ℤ)
    else
      (-3985245805304608346528022528000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-63763932884873733544448360448000:ℤ)
    else
      (-1020222926157979736711173767168000:ℤ))
    else
      (if j.val < 56 then
      (-16323566818527675787378780274688000:ℤ)
    else
      (if j.val < 57 then
      (-60810025105355962318848000:ℤ)
    else
      (-972960401685695397101568000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-15567366426971126353625088000:ℤ)
    else
      (-249077862831538021658001408000:ℤ))
    else
      (if j.val < 61 then
      (15064229144051419549875925155840000:ℤ)
    else
      (if j.val < 62 then
      (241027666304822712798014802493440000:ℤ)
    else
      (3856442660877163404768236839895040000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (61703082574034614476291789438320640000:ℤ)
    else
      (987249321184553831620668631013130240000:ℤ))
    else
      (if j.val < 66 then
      (15795989138952861305930698096210083840000:ℤ)
    else
      (if j.val < 67 then
      (252735826223245780894891169539361341440000:ℤ)
    else
      (4043773219571932494318258712629781463040000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (64700371513150919909092139402076503408640000:ℤ)
    else
      (1035205944210414718545474230433224054538240000:ℤ))
    else
      (if j.val < 71 then
      (15064229144051419549875925155840000:ℤ)
    else
      (if j.val < 72 then
      (241027666304822712798014802493440000:ℤ)
    else
      (3856442660877163404768236839895040000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (61703082574034614476291789438320640000:ℤ)
    else
      (987249321184553831620668631013130240000:ℤ))
    else
      (if j.val < 76 then
      (15795989138952861305930698096210083840000:ℤ)
    else
      (if j.val < 77 then
      (15064229144051419549875925155840000:ℤ)
    else
      (241027666304822712798014802493440000:ℤ))))))))
def rowRow15 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (4:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (64:ℤ)
    else
      (1024:ℤ))
    else
      (if j.val < 22 then
      (16384:ℤ)
    else
      (if j.val < 23 then
      (262144:ℤ)
    else
      (4194304:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (67108864:ℤ)
    else
      (1073741824:ℤ))
    else
      (if j.val < 27 then
      (4:ℤ)
    else
      (if j.val < 28 then
      (64:ℤ)
    else
      (1024:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (16384:ℤ)
    else
      (-1981808640:ℤ))
    else
      (if j.val < 32 then
      (-31708938240:ℤ)
    else
      (if j.val < 33 then
      (-507343011840:ℤ)
    else
      (-8117488189440:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-129879811031040:ℤ)
    else
      (-2078076976496640:ℤ))
    else
      (if j.val < 37 then
      (-33249231623946240:ℤ)
    else
      (if j.val < 38 then
      (-531987705983139840:ℤ)
    else
      (-8511803295730237440:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-136188852731683799040:ℤ)
    else
      (-1981808640:ℤ))
    else
      (if j.val < 42 then
      (-31708938240:ℤ)
    else
      (-507343011840:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-8117488189440:ℤ)
    else
      (-129879811031040:ℤ))
    else
      (if j.val < 46 then
      (-2078076976496640:ℤ)
    else
      (if j.val < 47 then
      (-1981808640:ℤ)
    else
      (-31708938240:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (736418528545996800:ℤ)
    else
      (11782696456735948800:ℤ))
    else
      (if j.val < 51 then
      (188523143307775180800:ℤ)
    else
      (if j.val < 52 then
      (3016370292924402892800:ℤ)
    else
      (48261924686790446284800:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (772190794988647140556800:ℤ)
    else
      (12355052719818354248908800:ℤ))
    else
      (if j.val < 56 then
      (197680843517093667982540800:ℤ)
    else
      (if j.val < 57 then
      (736418528545996800:ℤ)
    else
      (11782696456735948800:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (188523143307775180800:ℤ)
    else
      (3016370292924402892800:ℤ))
    else
      (if j.val < 61 then
      (-243240100421423849275392000:ℤ)
    else
      (if j.val < 62 then
      (-3891841606742781588406272000:ℤ)
    else
      (-62269465707884505414500352000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-996311451326152086632005632000:ℤ)
    else
      (-15940983221218433386112090112000:ℤ))
    else
      (if j.val < 66 then
      (-255055731539494934177793441792000:ℤ)
    else
      (if j.val < 67 then
      (-4080891704631918946844695068672000:ℤ)
    else
      (-65294267274110703149515121098752000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-1044708276385771250392241937580032000:ℤ)
    else
      (-16715332422172340006275871001280512000:ℤ))
    else
      (if j.val < 71 then
      (-243240100421423849275392000:ℤ)
    else
      (if j.val < 72 then
      (-3891841606742781588406272000:ℤ)
    else
      (-62269465707884505414500352000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-996311451326152086632005632000:ℤ)
    else
      (-15940983221218433386112090112000:ℤ))
    else
      (if j.val < 76 then
      (-255055731539494934177793441792000:ℤ)
    else
      (if j.val < 77 then
      (-243240100421423849275392000:ℤ)
    else
      (-3891841606742781588406272000:ℤ))))))))
def rowRow16 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (1024:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 7 then
      (67108864:ℤ)
    else
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 12 then
      (64:ℤ)
    else
      (if j.val < 13 then
      (1024:ℤ)
    else
      (16384:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (if j.val < 18 then
      (64:ℤ)
    else
      (-1981808640:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-31708938240:ℤ)
    else
      (-507343011840:ℤ))
    else
      (if j.val < 22 then
      (-8117488189440:ℤ)
    else
      (if j.val < 23 then
      (-129879811031040:ℤ)
    else
      (-2078076976496640:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-33249231623946240:ℤ)
    else
      (-531987705983139840:ℤ))
    else
      (if j.val < 27 then
      (-1981808640:ℤ)
    else
      (if j.val < 28 then
      (-31708938240:ℤ)
    else
      (-507343011840:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-8117488189440:ℤ)
    else
      (981891371394662400:ℤ))
    else
      (if j.val < 32 then
      (15710261942314598400:ℤ)
    else
      (if j.val < 33 then
      (251364191077033574400:ℤ)
    else
      (4021827057232537190400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (64349232915720595046400:ℤ)
    else
      (1029587726651529520742400:ℤ))
    else
      (if j.val < 37 then
      (16473403626424472331878400:ℤ)
    else
      (if j.val < 38 then
      (263574458022791557310054400:ℤ)
    else
      (4217191328364664916960870400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (67475061253834638671373926400:ℤ)
    else
      (981891371394662400:ℤ))
    else
      (if j.val < 42 then
      (15710261942314598400:ℤ)
    else
      (251364191077033574400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4021827057232537190400:ℤ)
    else
      (64349232915720595046400:ℤ))
    else
      (if j.val < 46 then
      (1029587726651529520742400:ℤ)
    else
      (if j.val < 47 then
      (981891371394662400:ℤ)
    else
      (15710261942314598400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-486480200842847698550784000:ℤ)
    else
      (-7783683213485563176812544000:ℤ))
    else
      (if j.val < 51 then
      (-124538931415769010829000704000:ℤ)
    else
      (if j.val < 52 then
      (-1992622902652304173264011264000:ℤ)
    else
      (-31881966442436866772224180224000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-510111463078989868355586883584000:ℤ)
    else
      (-8161783409263837893689390137344000:ℤ))
    else
      (if j.val < 56 then
      (-130588534548221406299030242197504000:ℤ)
    else
      (if j.val < 57 then
      (-486480200842847698550784000:ℤ)
    else
      (-7783683213485563176812544000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-124538931415769010829000704000:ℤ)
    else
      (-1992622902652304173264011264000:ℤ))
    else
      (if j.val < 61 then
      (241027666304822712798014802493440000:ℤ)
    else
      (if j.val < 62 then
      (3856442660877163404768236839895040000:ℤ)
    else
      (61703082574034614476291789438320640000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (987249321184553831620668631013130240000:ℤ)
    else
      (15795989138952861305930698096210083840000:ℤ))
    else
      (if j.val < 66 then
      (252735826223245780894891169539361341440000:ℤ)
    else
      (if j.val < 67 then
      (4043773219571932494318258712629781463040000:ℤ)
    else
      (64700371513150919909092139402076503408640000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1035205944210414718545474230433224054538240000:ℤ)
    else
      (16563295107366635496727587686931584872611840000:ℤ))
    else
      (if j.val < 71 then
      (241027666304822712798014802493440000:ℤ)
    else
      (if j.val < 72 then
      (3856442660877163404768236839895040000:ℤ)
    else
      (61703082574034614476291789438320640000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (987249321184553831620668631013130240000:ℤ)
    else
      (15795989138952861305930698096210083840000:ℤ))
    else
      (if j.val < 76 then
      (252735826223245780894891169539361341440000:ℤ)
    else
      (if j.val < 77 then
      (241027666304822712798014802493440000:ℤ)
    else
      (3856442660877163404768236839895040000:ℤ))))))))
def rowRow17 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (1024:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 7 then
      (67108864:ℤ)
    else
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 12 then
      (64:ℤ)
    else
      (if j.val < 13 then
      (1024:ℤ)
    else
      (16384:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (if j.val < 18 then
      (64:ℤ)
    else
      (-495452160:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-7927234560:ℤ)
    else
      (-126835752960:ℤ))
    else
      (if j.val < 22 then
      (-2029372047360:ℤ)
    else
      (if j.val < 23 then
      (-32469952757760:ℤ)
    else
      (-519519244124160:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-8312307905986560:ℤ)
    else
      (-132996926495784960:ℤ))
    else
      (if j.val < 27 then
      (-495452160:ℤ)
    else
      (if j.val < 28 then
      (-7927234560:ℤ)
    else
      (-126835752960:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-2029372047360:ℤ)
    else
      (61368210712166400:ℤ))
    else
      (if j.val < 32 then
      (981891371394662400:ℤ)
    else
      (if j.val < 33 then
      (15710261942314598400:ℤ)
    else
      (251364191077033574400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (4021827057232537190400:ℤ)
    else
      (64349232915720595046400:ℤ))
    else
      (if j.val < 37 then
      (1029587726651529520742400:ℤ)
    else
      (if j.val < 38 then
      (16473403626424472331878400:ℤ)
    else
      (263574458022791557310054400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (4217191328364664916960870400:ℤ)
    else
      (61368210712166400:ℤ))
    else
      (if j.val < 42 then
      (981891371394662400:ℤ)
    else
      (15710261942314598400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (251364191077033574400:ℤ)
    else
      (4021827057232537190400:ℤ))
    else
      (if j.val < 46 then
      (64349232915720595046400:ℤ)
    else
      (if j.val < 47 then
      (61368210712166400:ℤ)
    else
      (981891371394662400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-7601253138169495289856000:ℤ)
    else
      (-121620050210711924637696000:ℤ))
    else
      (if j.val < 51 then
      (-1945920803371390794203136000:ℤ)
    else
      (if j.val < 52 then
      (-31134732853942252707250176000:ℤ)
    else
      (-498155725663076043316002816000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-7970491610609216693056045056000:ℤ)
    else
      (-127527865769747467088896720896000:ℤ))
    else
      (if j.val < 56 then
      (-2040445852315959473422347534336000:ℤ)
    else
      (if j.val < 57 then
      (-7601253138169495289856000:ℤ)
    else
      (-121620050210711924637696000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-1945920803371390794203136000:ℤ)
    else
      (-31134732853942252707250176000:ℤ))
    else
      (if j.val < 61 then
      (941514321503213721867245322240000:ℤ)
    else
      (if j.val < 62 then
      (15064229144051419549875925155840000:ℤ)
    else
      (241027666304822712798014802493440000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (3856442660877163404768236839895040000:ℤ)
    else
      (61703082574034614476291789438320640000:ℤ))
    else
      (if j.val < 66 then
      (987249321184553831620668631013130240000:ℤ)
    else
      (if j.val < 67 then
      (15795989138952861305930698096210083840000:ℤ)
    else
      (252735826223245780894891169539361341440000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (4043773219571932494318258712629781463040000:ℤ)
    else
      (64700371513150919909092139402076503408640000:ℤ))
    else
      (if j.val < 71 then
      (941514321503213721867245322240000:ℤ)
    else
      (if j.val < 72 then
      (15064229144051419549875925155840000:ℤ)
    else
      (241027666304822712798014802493440000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (3856442660877163404768236839895040000:ℤ)
    else
      (61703082574034614476291789438320640000:ℤ))
    else
      (if j.val < 76 then
      (987249321184553831620668631013130240000:ℤ)
    else
      (if j.val < 77 then
      (941514321503213721867245322240000:ℤ)
    else
      (15064229144051419549875925155840000:ℤ))))))))
def rowRow18 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 12 then
      (128:ℤ)
    else
      (if j.val < 13 then
      (2048:ℤ)
    else
      (32768:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (524288:ℤ)
    else
      (8388608:ℤ))
    else
      (if j.val < 17 then
      (16:ℤ)
    else
      (if j.val < 18 then
      (256:ℤ)
    else
      (-990904320:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-15854469120:ℤ)
    else
      (-253671505920:ℤ))
    else
      (if j.val < 22 then
      (-4058744094720:ℤ)
    else
      (if j.val < 23 then
      (-64939905515520:ℤ)
    else
      (-1039038488248320:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-16624615811973120:ℤ)
    else
      (-265993852991569920:ℤ))
    else
      (if j.val < 27 then
      (-2972712960:ℤ)
    else
      (if j.val < 28 then
      (-47563407360:ℤ)
    else
      (-761014517760:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-12176232284160:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (490945685697331200:ℤ))
    else
      (if j.val < 42 then
      (7855130971157299200:ℤ)
    else
      (125682095538516787200:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2010913528616268595200:ℤ)
    else
      (32174616457860297523200:ℤ))
    else
      (if j.val < 46 then
      (514793863325764760371200:ℤ)
    else
      (if j.val < 47 then
      (981891371394662400:ℤ)
    else
      (15710261942314598400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-60810025105355962318848000:ℤ)
    else
      (-972960401685695397101568000:ℤ))
    else
      (if j.val < 51 then
      (-15567366426971126353625088000:ℤ)
    else
      (if j.val < 52 then
      (-249077862831538021658001408000:ℤ)
    else
      (-3985245805304608346528022528000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-63763932884873733544448360448000:ℤ)
    else
      (-1020222926157979736711173767168000:ℤ))
    else
      (if j.val < 56 then
      (-16323566818527675787378780274688000:ℤ)
    else
      (if j.val < 57 then
      (-182430075316067886956544000:ℤ)
    else
      (-2918881205057086191304704000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-46702099280913379060875264000:ℤ)
    else
      (-747233588494614064974004224000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (30128458288102839099751850311680000:ℤ)
    else
      (if j.val < 72 then
      (482055332609645425596029604986880000:ℤ)
    else
      (7712885321754326809536473679790080000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (123406165148069228952583578876641280000:ℤ)
    else
      (1974498642369107663241337262026260480000:ℤ))
    else
      (if j.val < 76 then
      (31591978277905722611861396192420167680000:ℤ)
    else
      (if j.val < 77 then
      (60256916576205678199503700623360000:ℤ)
    else
      (964110665219290851192059209973760000:ℤ))))))))
def rowRow19 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (1024:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 7 then
      (67108864:ℤ)
    else
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 12 then
      (576:ℤ)
    else
      (if j.val < 13 then
      (9216:ℤ)
    else
      (147456:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (2359296:ℤ)
    else
      (37748736:ℤ))
    else
      (if j.val < 17 then
      (324:ℤ)
    else
      (if j.val < 18 then
      (5184:ℤ)
    else
      (990904320:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (15854469120:ℤ)
    else
      (253671505920:ℤ))
    else
      (if j.val < 22 then
      (4058744094720:ℤ)
    else
      (if j.val < 23 then
      (64939905515520:ℤ)
    else
      (1039038488248320:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (16624615811973120:ℤ)
    else
      (265993852991569920:ℤ))
    else
      (if j.val < 27 then
      (8918138880:ℤ)
    else
      (if j.val < 28 then
      (142690222080:ℤ)
    else
      (2283043553280:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (36528696852480:ℤ)
    else
      (27274760316518400:ℤ))
    else
      (if j.val < 32 then
      (436396165064294400:ℤ)
    else
      (if j.val < 33 then
      (6982338641028710400:ℤ)
    else
      (111717418256459366400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (1787478692103349862400:ℤ)
    else
      (28599659073653597798400:ℤ))
    else
      (if j.val < 37 then
      (457594545178457564774400:ℤ)
    else
      (if j.val < 38 then
      (7321512722855321036390400:ℤ)
    else
      (117144203565685136582246400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1874307257050962185315942400:ℤ)
    else
      (245472842848665600:ℤ))
    else
      (if j.val < 42 then
      (3927565485578649600:ℤ)
    else
      (62841047769258393600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1005456764308134297600:ℤ)
    else
      (16087308228930148761600:ℤ))
    else
      (if j.val < 46 then
      (257396931662882380185600:ℤ)
    else
      (if j.val < 47 then
      (2209255585637990400:ℤ)
    else
      (35348089370207846400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (6756669456150662479872000:ℤ)
    else
      (108106711298410599677952000:ℤ))
    else
      (if j.val < 51 then
      (1729707380774569594847232000:ℤ)
    else
      (if j.val < 52 then
      (27675318092393113517555712000:ℤ)
    else
      (442805089478289816280891392000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (7084881431652637060494262272000:ℤ)
    else
      (113358102906442192967908196352000:ℤ))
    else
      (if j.val < 56 then
      (1813729646503075087486531141632000:ℤ)
    else
      (if j.val < 57 then
      (60810025105355962318848000:ℤ)
    else
      (972960401685695397101568000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (15567366426971126353625088000:ℤ)
    else
      (249077862831538021658001408000:ℤ))
    else
      (if j.val < 61 then
      (185978137580881722837974384640000:ℤ)
    else
      (if j.val < 62 then
      (2975650201294107565407590154240000:ℤ)
    else
      (47610403220705721046521442467840000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (761766451531291536744343079485440000:ℤ)
    else
      (12188263224500664587909489271767040000:ℤ))
    else
      (if j.val < 66 then
      (195012211592010633406551828348272640000:ℤ)
    else
      (if j.val < 67 then
      (3120195385472170134504829253572362240000:ℤ)
    else
      (49923126167554722152077268057157795840000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (798770018680875554433236288914524733440000:ℤ)
    else
      (12780320298894008870931780622632395735040000:ℤ))
    else
      (if j.val < 71 then
      (1673803238227935505541769461760000:ℤ)
    else
      (if j.val < 72 then
      (26780851811646968088668311388160000:ℤ)
    else
      (428493628986351489418692982210560000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (6855898063781623830699087715368960000:ℤ)
    else
      (109694369020505981291185403445903360000:ℤ))
    else
      (if j.val < 76 then
      (1755109904328095700658966455134453760000:ℤ)
    else
      (if j.val < 77 then
      (15064229144051419549875925155840000:ℤ)
    else
      (241027666304822712798014802493440000:ℤ))))))))
def rowRow20 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (12:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (192:ℤ)
    else
      (3072:ℤ))
    else
      (if j.val < 22 then
      (49152:ℤ)
    else
      (if j.val < 23 then
      (786432:ℤ)
    else
      (12582912:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (201326592:ℤ)
    else
      (3221225472:ℤ))
    else
      (if j.val < 27 then
      (108:ℤ)
    else
      (if j.val < 28 then
      (1728:ℤ)
    else
      (27648:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (442368:ℤ)
    else
      (660602880:ℤ))
    else
      (if j.val < 32 then
      (10569646080:ℤ)
    else
      (if j.val < 33 then
      (169114337280:ℤ)
    else
      (2705829396480:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (43293270343680:ℤ)
    else
      (692692325498880:ℤ))
    else
      (if j.val < 37 then
      (11083077207982080:ℤ)
    else
      (if j.val < 38 then
      (177329235327713280:ℤ)
    else
      (2837267765243412480:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (45396284243894599680:ℤ)
    else
      (5945425920:ℤ))
    else
      (if j.val < 42 then
      (95126814720:ℤ)
    else
      (1522029035520:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (24352464568320:ℤ)
    else
      (389639433093120:ℤ))
    else
      (if j.val < 46 then
      (6234230929489920:ℤ)
    else
      (if j.val < 47 then
      (53508833280:ℤ)
    else
      (856141332480:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (245472842848665600:ℤ)
    else
      (3927565485578649600:ℤ))
    else
      (if j.val < 51 then
      (62841047769258393600:ℤ)
    else
      (if j.val < 52 then
      (1005456764308134297600:ℤ)
    else
      (16087308228930148761600:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (257396931662882380185600:ℤ)
    else
      (4118350906606118082969600:ℤ))
    else
      (if j.val < 56 then
      (65893614505697889327513600:ℤ)
    else
      (if j.val < 57 then
      (2209255585637990400:ℤ)
    else
      (35348089370207846400:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (565569429923325542400:ℤ)
    else
      (9049110878773208678400:ℤ))
    else
      (if j.val < 61 then
      (9008892608200883306496000:ℤ)
    else
      (if j.val < 62 then
      (144142281731214132903936000:ℤ)
    else
      (2306276507699426126462976000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (36900424123190818023407616000:ℤ)
    else
      (590406785971053088374521856000:ℤ))
    else
      (if j.val < 66 then
      (9446508575536849413992349696000:ℤ)
    else
      (if j.val < 67 then
      (151144137208589590623877595136000:ℤ)
    else
      (2418306195337433449982041522176000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (38692899125398935199712664354816000:ℤ)
    else
      (619086386006382963195402629677056000:ℤ))
    else
      (if j.val < 71 then
      (81080033473807949758464000:ℤ)
    else
      (if j.val < 72 then
      (1297280535580927196135424000:ℤ)
    else
      (20756488569294835138166784000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (332103817108717362210668544000:ℤ)
    else
      (5313661073739477795370696704000:ℤ))
    else
      (if j.val < 76 then
      (85018577179831644725931147264000:ℤ)
    else
      (if j.val < 77 then
      (729720301264271547826176000:ℤ)
    else
      (11675524820228344765218816000:ℤ))))))))
def rowRow21 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (1024:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 7 then
      (67108864:ℤ)
    else
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 12 then
      (576:ℤ)
    else
      (if j.val < 13 then
      (9216:ℤ)
    else
      (147456:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (2359296:ℤ)
    else
      (37748736:ℤ))
    else
      (if j.val < 17 then
      (324:ℤ)
    else
      (if j.val < 18 then
      (5184:ℤ)
    else
      (1981808640:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (31708938240:ℤ)
    else
      (507343011840:ℤ))
    else
      (if j.val < 22 then
      (8117488189440:ℤ)
    else
      (if j.val < 23 then
      (129879811031040:ℤ)
    else
      (2078076976496640:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (33249231623946240:ℤ)
    else
      (531987705983139840:ℤ))
    else
      (if j.val < 27 then
      (17836277760:ℤ)
    else
      (if j.val < 28 then
      (285380444160:ℤ)
    else
      (4566087106560:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (73057393704960:ℤ)
    else
      (109099041266073600:ℤ))
    else
      (if j.val < 32 then
      (1745584660257177600:ℤ)
    else
      (if j.val < 33 then
      (27929354564114841600:ℤ)
    else
      (446869673025837465600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (7149914768413399449600:ℤ)
    else
      (114398636294614391193600:ℤ))
    else
      (if j.val < 37 then
      (1830378180713830259097600:ℤ)
    else
      (if j.val < 38 then
      (29286050891421284145561600:ℤ)
    else
      (468576814262740546328985600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (7497229028203848741263769600:ℤ)
    else
      (981891371394662400:ℤ))
    else
      (if j.val < 42 then
      (15710261942314598400:ℤ)
    else
      (251364191077033574400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4021827057232537190400:ℤ)
    else
      (64349232915720595046400:ℤ))
    else
      (if j.val < 46 then
      (1029587726651529520742400:ℤ)
    else
      (if j.val < 47 then
      (8837022342551961600:ℤ)
    else
      (141392357480831385600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (54053355649205299838976000:ℤ)
    else
      (864853690387284797423616000:ℤ))
    else
      (if j.val < 51 then
      (13837659046196556758777856000:ℤ)
    else
      (if j.val < 52 then
      (221402544739144908140445696000:ℤ)
    else
      (3542440715826318530247131136000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (56679051453221096483954098176000:ℤ)
    else
      (906864823251537543743265570816000:ℤ))
    else
      (if j.val < 56 then
      (14509837172024600699892249133056000:ℤ)
    else
      (if j.val < 57 then
      (486480200842847698550784000:ℤ)
    else
      (7783683213485563176812544000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (124538931415769010829000704000:ℤ)
    else
      (1992622902652304173264011264000:ℤ))
    else
      (if j.val < 61 then
      (2975650201294107565407590154240000:ℤ)
    else
      (if j.val < 62 then
      (47610403220705721046521442467840000:ℤ)
    else
      (761766451531291536744343079485440000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (12188263224500664587909489271767040000:ℤ)
    else
      (195012211592010633406551828348272640000:ℤ))
    else
      (if j.val < 66 then
      (3120195385472170134504829253572362240000:ℤ)
    else
      (if j.val < 67 then
      (49923126167554722152077268057157795840000:ℤ)
    else
      (798770018680875554433236288914524733440000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (12780320298894008870931780622632395735040000:ℤ)
    else
      (204485124782304141934908489962118331760640000:ℤ))
    else
      (if j.val < 71 then
      (26780851811646968088668311388160000:ℤ)
    else
      (if j.val < 72 then
      (428493628986351489418692982210560000:ℤ)
    else
      (6855898063781623830699087715368960000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (109694369020505981291185403445903360000:ℤ)
    else
      (1755109904328095700658966455134453760000:ℤ))
    else
      (if j.val < 76 then
      (28081758469249531210543463282151260160000:ℤ)
    else
      (if j.val < 77 then
      (241027666304822712798014802493440000:ℤ)
    else
      (3856442660877163404768236839895040000:ℤ))))))))
def rowRow22 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (1024:ℤ)
    else
      (16384:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (262144:ℤ)
    else
      (4194304:ℤ))
    else
      (if j.val < 7 then
      (67108864:ℤ)
    else
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 12 then
      (576:ℤ)
    else
      (if j.val < 13 then
      (9216:ℤ)
    else
      (147456:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (2359296:ℤ)
    else
      (37748736:ℤ))
    else
      (if j.val < 17 then
      (324:ℤ)
    else
      (if j.val < 18 then
      (5184:ℤ)
    else
      (495452160:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (7927234560:ℤ)
    else
      (126835752960:ℤ))
    else
      (if j.val < 22 then
      (2029372047360:ℤ)
    else
      (if j.val < 23 then
      (32469952757760:ℤ)
    else
      (519519244124160:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (8312307905986560:ℤ)
    else
      (132996926495784960:ℤ))
    else
      (if j.val < 27 then
      (4459069440:ℤ)
    else
      (if j.val < 28 then
      (71345111040:ℤ)
    else
      (1141521776640:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (18264348426240:ℤ)
    else
      (6818690079129600:ℤ))
    else
      (if j.val < 32 then
      (109099041266073600:ℤ)
    else
      (if j.val < 33 then
      (1745584660257177600:ℤ)
    else
      (27929354564114841600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (446869673025837465600:ℤ)
    else
      (7149914768413399449600:ℤ))
    else
      (if j.val < 37 then
      (114398636294614391193600:ℤ)
    else
      (if j.val < 38 then
      (1830378180713830259097600:ℤ)
    else
      (29286050891421284145561600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (468576814262740546328985600:ℤ)
    else
      (61368210712166400:ℤ))
    else
      (if j.val < 42 then
      (981891371394662400:ℤ)
    else
      (15710261942314598400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (251364191077033574400:ℤ)
    else
      (4021827057232537190400:ℤ))
    else
      (if j.val < 46 then
      (64349232915720595046400:ℤ)
    else
      (if j.val < 47 then
      (552313896409497600:ℤ)
    else
      (8837022342551961600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (844583682018832809984000:ℤ)
    else
      (13513338912301324959744000:ℤ))
    else
      (if j.val < 51 then
      (216213422596821199355904000:ℤ)
    else
      (if j.val < 52 then
      (3459414761549139189694464000:ℤ)
    else
      (55350636184786227035111424000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (885610178956579632561782784000:ℤ)
    else
      (14169762863305274120988524544000:ℤ))
    else
      (if j.val < 56 then
      (226716205812884385935816392704000:ℤ)
    else
      (if j.val < 57 then
      (7601253138169495289856000:ℤ)
    else
      (121620050210711924637696000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (1945920803371390794203136000:ℤ)
    else
      (31134732853942252707250176000:ℤ))
    else
      (if j.val < 61 then
      (11623633598805107677373399040000:ℤ)
    else
      (if j.val < 62 then
      (185978137580881722837974384640000:ℤ)
    else
      (2975650201294107565407590154240000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (47610403220705721046521442467840000:ℤ)
    else
      (761766451531291536744343079485440000:ℤ))
    else
      (if j.val < 66 then
      (12188263224500664587909489271767040000:ℤ)
    else
      (if j.val < 67 then
      (195012211592010633406551828348272640000:ℤ)
    else
      (3120195385472170134504829253572362240000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (49923126167554722152077268057157795840000:ℤ)
    else
      (798770018680875554433236288914524733440000:ℤ))
    else
      (if j.val < 71 then
      (104612702389245969096360591360000:ℤ)
    else
      (if j.val < 72 then
      (1673803238227935505541769461760000:ℤ)
    else
      (26780851811646968088668311388160000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (428493628986351489418692982210560000:ℤ)
    else
      (6855898063781623830699087715368960000:ℤ))
    else
      (if j.val < 76 then
      (109694369020505981291185403445903360000:ℤ)
    else
      (if j.val < 77 then
      (941514321503213721867245322240000:ℤ)
    else
      (15064229144051419549875925155840000:ℤ))))))))
def rowRow23 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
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
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (24:ℤ))
    else
      (if j.val < 12 then
      (384:ℤ)
    else
      (if j.val < 13 then
      (6144:ℤ)
    else
      (98304:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1572864:ℤ)
    else
      (25165824:ℤ))
    else
      (if j.val < 17 then
      (432:ℤ)
    else
      (if j.val < 18 then
      (6912:ℤ)
    else
      (330301440:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (5284823040:ℤ)
    else
      (84557168640:ℤ))
    else
      (if j.val < 22 then
      (1352914698240:ℤ)
    else
      (if j.val < 23 then
      (21646635171840:ℤ)
    else
      (346346162749440:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (5541538603991040:ℤ)
    else
      (88664617663856640:ℤ))
    else
      (if j.val < 27 then
      (8918138880:ℤ)
    else
      (if j.val < 28 then
      (142690222080:ℤ)
    else
      (2283043553280:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (36528696852480:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (163648561899110400:ℤ))
    else
      (if j.val < 42 then
      (2618376990385766400:ℤ)
    else
      (41894031846172262400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (670304509538756198400:ℤ)
    else
      (10724872152620099174400:ℤ))
    else
      (if j.val < 46 then
      (171597954441921586790400:ℤ)
    else
      (if j.val < 47 then
      (2945674114183987200:ℤ)
    else
      (47130785826943795200:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (2252223152050220826624000:ℤ)
    else
      (36035570432803533225984000:ℤ))
    else
      (if j.val < 51 then
      (576569126924856531615744000:ℤ)
    else
      (if j.val < 52 then
      (9225106030797704505851904000:ℤ)
    else
      (147601696492763272093630464000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (2361627143884212353498087424000:ℤ)
    else
      (37786034302147397655969398784000:ℤ))
    else
      (if j.val < 56 then
      (604576548834358362495510380544000:ℤ)
    else
      (if j.val < 57 then
      (60810025105355962318848000:ℤ)
    else
      (972960401685695397101568000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (15567366426971126353625088000:ℤ)
    else
      (249077862831538021658001408000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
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
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (1115868825485290337027846307840000:ℤ)
    else
      (if j.val < 72 then
      (17853901207764645392445540925440000:ℤ)
    else
      (285662419324234326279128654807040000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (4570598709187749220466058476912640000:ℤ)
    else
      (73129579347003987527456935630602240000:ℤ))
    else
      (if j.val < 76 then
      (1170073269552063800439310970089635840000:ℤ)
    else
      (if j.val < 77 then
      (20085638858735226066501233541120000:ℤ)
    else
      (321370221739763617064019736657920000:ℤ))))))))
def rowRow24 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (48:ℤ))
    else
      (if j.val < 3 then
      (1280:ℤ)
    else
      (28672:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (589824:ℤ)
    else
      (11534336:ℤ))
    else
      (if j.val < 7 then
      (218103808:ℤ)
    else
      (if j.val < 8 then
      (4026531840:ℤ)
    else
      (73014444032:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1305670057984:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 12 then
      (48:ℤ)
    else
      (if j.val < 13 then
      (1280:ℤ)
    else
      (28672:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (589824:ℤ)
    else
      (11534336:ℤ))
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (if j.val < 18 then
      (48:ℤ)
    else
      (-247726080:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-11890851840:ℤ)
    else
      (-317089382400:ℤ))
    else
      (if j.val < 22 then
      (-7102802165760:ℤ)
    else
      (if j.val < 23 then
      (-146114787409920:ℤ)
    else
      (-2857355842682880:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-54030001388912640:ℤ)
    else
      (-997476948718387200:ℤ))
    else
      (if j.val < 27 then
      (-247726080:ℤ)
    else
      (if j.val < 28 then
      (-11890851840:ℤ)
    else
      (-317089382400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-7102802165760:ℤ)
    else
      (61368210712166400:ℤ))
    else
      (if j.val < 32 then
      (2945674114183987200:ℤ)
    else
      (if j.val < 33 then
      (78551309711572992000:ℤ)
    else
      (1759549337539235020800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (36196443515092834713600:ℤ)
    else
      (707841562072926545510400:ℤ))
    else
      (if j.val < 37 then
      (13384640446469883769651200:ℤ)
    else
      (if j.val < 38 then
      (247101054396367084978176000:ℤ)
    else
      (4480765786387456474270924800:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (80126635238928633422256537600:ℤ)
    else
      (61368210712166400:ℤ))
    else
      (if j.val < 42 then
      (2945674114183987200:ℤ)
    else
      (78551309711572992000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1759549337539235020800:ℤ)
    else
      (36196443515092834713600:ℤ))
    else
      (if j.val < 46 then
      (707841562072926545510400:ℤ)
    else
      (if j.val < 47 then
      (61368210712166400:ℤ)
    else
      (2945674114183987200:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-15202506276338990579712000:ℤ)
    else
      (-729720301264271547826176000:ℤ))
    else
      (if j.val < 51 then
      (-19459208033713907942031360000:ℤ)
    else
      (if j.val < 52 then
      (-435886259955191537901502464000:ℤ)
    else
      (-8966803061935368779688050688000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-175350815433402767247232991232000:ℤ)
    else
      (-3315724510013434144311314743296000:ℤ))
    else
      (if j.val < 56 then
      (-61213375569478784202670426030080000:ℤ)
    else
      (if j.val < 57 then
      (-15202506276338990579712000:ℤ)
    else
      (-729720301264271547826176000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-19459208033713907942031360000:ℤ)
    else
      (-435886259955191537901502464000:ℤ))
    else
      (if j.val < 61 then
      (3766057286012854887468981288960000:ℤ)
    else
      (if j.val < 62 then
      (180770749728617034598511101870080000:ℤ)
    else
      (4820553326096454255960296049868800000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (107980394504560575333510631517061120000:ℤ)
    else
      (2221310972665246121146504419779543040000:ℤ))
    else
      (if j.val < 66 then
      (43438970132120368591309419764577730560000:ℤ)
    else
      (if j.val < 67 then
      (821391435225548787908396301002924359680000:ℤ)
    else
      (15164149573394746853693470172361680486400000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (274976578930891409613641592458825139486720000:ℤ)
    else
      (4917228234999469913091002594557814259056640000:ℤ))
    else
      (if j.val < 71 then
      (3766057286012854887468981288960000:ℤ)
    else
      (if j.val < 72 then
      (180770749728617034598511101870080000:ℤ)
    else
      (4820553326096454255960296049868800000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (107980394504560575333510631517061120000:ℤ)
    else
      (2221310972665246121146504419779543040000:ℤ))
    else
      (if j.val < 76 then
      (43438970132120368591309419764577730560000:ℤ)
    else
      (if j.val < 77 then
      (3766057286012854887468981288960000:ℤ)
    else
      (180770749728617034598511101870080000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK13L4D4
