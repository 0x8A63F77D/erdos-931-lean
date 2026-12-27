module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 15+3, integer slope 6: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 78→Col 5 := fun i =>
  (if i.val < 39 then
      (if i.val < 19 then
      (if i.val < 9 then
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
      (if i.val < 8 then
      ⟨14,0,0,by decide⟩
    else
      ⟨16,0,0,by decide⟩))))
    else
      (if i.val < 14 then
      (if i.val < 11 then
      (if i.val < 10 then
      ⟨18,0,0,by decide⟩
    else
      ⟨20,0,0,by decide⟩)
    else
      (if i.val < 12 then
      ⟨22,0,0,by decide⟩
    else
      (if i.val < 13 then
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩)))
    else
      (if i.val < 16 then
      (if i.val < 15 then
      ⟨4,2,0,by decide⟩
    else
      ⟨6,2,0,by decide⟩)
    else
      (if i.val < 17 then
      ⟨8,2,0,by decide⟩
    else
      (if i.val < 18 then
      ⟨10,2,0,by decide⟩
    else
      ⟨0,0,1,by decide⟩)))))
    else
      (if i.val < 29 then
      (if i.val < 24 then
      (if i.val < 21 then
      (if i.val < 20 then
      ⟨2,0,1,by decide⟩
    else
      ⟨4,0,1,by decide⟩)
    else
      (if i.val < 22 then
      ⟨6,0,1,by decide⟩
    else
      (if i.val < 23 then
      ⟨8,0,1,by decide⟩
    else
      ⟨10,0,1,by decide⟩)))
    else
      (if i.val < 26 then
      (if i.val < 25 then
      ⟨12,0,1,by decide⟩
    else
      ⟨14,0,1,by decide⟩)
    else
      (if i.val < 27 then
      ⟨16,0,1,by decide⟩
    else
      (if i.val < 28 then
      ⟨18,0,1,by decide⟩
    else
      ⟨20,0,1,by decide⟩))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      ⟨0,2,1,by decide⟩
    else
      ⟨2,2,1,by decide⟩)
    else
      (if i.val < 32 then
      ⟨4,2,1,by decide⟩
    else
      (if i.val < 33 then
      ⟨6,2,1,by decide⟩
    else
      ⟨8,2,1,by decide⟩)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      ⟨0,0,2,by decide⟩
    else
      ⟨2,0,2,by decide⟩)
    else
      (if i.val < 37 then
      ⟨4,0,2,by decide⟩
    else
      (if i.val < 38 then
      ⟨6,0,2,by decide⟩
    else
      ⟨8,0,2,by decide⟩))))))
    else
      (if i.val < 58 then
      (if i.val < 48 then
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      ⟨10,0,2,by decide⟩
    else
      ⟨12,0,2,by decide⟩)
    else
      (if i.val < 42 then
      ⟨14,0,2,by decide⟩
    else
      ⟨16,0,2,by decide⟩))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      ⟨18,0,2,by decide⟩
    else
      ⟨0,2,2,by decide⟩)
    else
      (if i.val < 46 then
      ⟨2,2,2,by decide⟩
    else
      (if i.val < 47 then
      ⟨4,2,2,by decide⟩
    else
      ⟨6,2,2,by decide⟩))))
    else
      (if i.val < 53 then
      (if i.val < 50 then
      (if i.val < 49 then
      ⟨0,0,3,by decide⟩
    else
      ⟨2,0,3,by decide⟩)
    else
      (if i.val < 51 then
      ⟨4,0,3,by decide⟩
    else
      (if i.val < 52 then
      ⟨6,0,3,by decide⟩
    else
      ⟨8,0,3,by decide⟩)))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      ⟨10,0,3,by decide⟩
    else
      ⟨12,0,3,by decide⟩)
    else
      (if i.val < 56 then
      ⟨14,0,3,by decide⟩
    else
      (if i.val < 57 then
      ⟨16,0,3,by decide⟩
    else
      ⟨0,2,3,by decide⟩)))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      ⟨2,2,3,by decide⟩
    else
      ⟨4,2,3,by decide⟩)
    else
      (if i.val < 61 then
      ⟨0,0,4,by decide⟩
    else
      (if i.val < 62 then
      ⟨2,0,4,by decide⟩
    else
      ⟨4,0,4,by decide⟩)))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      ⟨6,0,4,by decide⟩
    else
      ⟨8,0,4,by decide⟩)
    else
      (if i.val < 66 then
      ⟨10,0,4,by decide⟩
    else
      (if i.val < 67 then
      ⟨12,0,4,by decide⟩
    else
      ⟨14,0,4,by decide⟩))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      ⟨0,2,4,by decide⟩
    else
      ⟨2,2,4,by decide⟩)
    else
      (if i.val < 71 then
      ⟨0,0,5,by decide⟩
    else
      (if i.val < 72 then
      ⟨2,0,5,by decide⟩
    else
      ⟨4,0,5,by decide⟩)))
    else
      (if i.val < 75 then
      (if i.val < 74 then
      ⟨6,0,5,by decide⟩
    else
      ⟨8,0,5,by decide⟩)
    else
      (if i.val < 76 then
      ⟨10,0,5,by decide⟩
    else
      (if i.val < 77 then
      ⟨12,0,5,by decide⟩
    else
      ⟨0,2,5,by decide⟩)))))))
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
      (104044953600:ℤ))))))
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
      (0:ℤ)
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
      (10825352369626152960000:ℤ)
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
      (0:ℤ))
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1126323285001403134069702656000000:ℤ)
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
      (0:ℤ)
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
      (117188253926570565019176792009316761600000000:ℤ)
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
      (12192846442255052244546032434806213228374261760000000000:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow1 (j : Fin 78) : ℤ :=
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
      (1:ℤ))))))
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
      (0:ℤ)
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
      (208089907200:ℤ)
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
      (0:ℤ))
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (32476057108878458880000:ℤ)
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
      (0:ℤ)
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
      (4505293140005612536278810624000000:ℤ)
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
      (585941269632852825095883960046583808000000000:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow2 (j : Fin 78) : ℤ :=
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
      (208089907200:ℤ))))))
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
      (0:ℤ)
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
      (43301409478504611840000:ℤ)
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
      (0:ℤ))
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (9010586280011225072557621248000000:ℤ)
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
      (0:ℤ)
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
      (1875012062825129040306828672149068185600000000:ℤ)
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
      (390171086152161671825473037913798823307976376320000000000:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow3 (j : Fin 78) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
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
      (-52022476800:ℤ))))))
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
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-208089907200:ℤ)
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
      (2706338092406538240000:ℤ)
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
      (0:ℤ))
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
      (10825352369626152960000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-140790410625175391758712832000000:ℤ)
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
      (0:ℤ)
    else
      (-563161642500701567034851328000000:ℤ))))))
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
      (7324265870410660313698549500582297600000000:ℤ)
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
      (29297063481642641254794198002329190400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-381026451320470382642063513587694163386695680000000000:ℤ)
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
      (0:ℤ)
    else
      (-1524105805281881530568254054350776653546782720000000000:ℤ))))))))
def rowRow4 (j : Fin 78) : ℤ :=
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
      (1:ℤ))))))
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
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (4:ℤ)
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
      (-104044953600:ℤ)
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
      (0:ℤ))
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
      (-416179814400:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (8119014277219614720000:ℤ)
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
      (0:ℤ)
    else
      (32476057108878458880000:ℤ))))))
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
      (-563161642500701567034851328000000:ℤ)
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
      (-2252646570002806268139405312000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (36621329352053301568492747502911488000000000:ℤ)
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
      (0:ℤ)
    else
      (146485317408213206273970990011645952000000000:ℤ))))))))
def rowRow5 (j : Fin 78) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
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
      (-104044953600:ℤ))))))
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
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-416179814400:ℤ)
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
      (10825352369626152960000:ℤ)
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
      (0:ℤ))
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
      (43301409478504611840000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-1126323285001403134069702656000000:ℤ)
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
      (0:ℤ)
    else
      (-4505293140005612536278810624000000:ℤ))))))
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
      (117188253926570565019176792009316761600000000:ℤ)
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
      (468753015706282260076707168037267046400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-12192846442255052244546032434806213228374261760000000000:ℤ)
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
      (0:ℤ)
    else
      (-48771385769020208978184129739224852913497047040000000000:ℤ))))))))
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
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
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
      (0:ℤ))))))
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
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-208089907200:ℤ)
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
      (0:ℤ))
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
      (10825352369626152960000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (-563161642500701567034851328000000:ℤ))))))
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
      (29297063481642641254794198002329190400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (-1524105805281881530568254054350776653546782720000000000:ℤ))))))))
def rowRow7 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (64:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))
    else
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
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
      (-118908518400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-475634073600:ℤ)
    else
      (-1902536294400:ℤ))
    else
      (if j.val < 22 then
      (-7610145177600:ℤ)
    else
      (if j.val < 23 then
      (-30440580710400:ℤ)
    else
      (-121762322841600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-487049291366400:ℤ)
    else
      (-1948197165465600:ℤ))
    else
      (if j.val < 27 then
      (-7792788661862400:ℤ)
    else
      (if j.val < 28 then
      (-31171154647449600:ℤ)
    else
      (-124684618589798400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (14139235748083138560000:ℤ)
    else
      (56556942992332554240000:ℤ))
    else
      (if j.val < 37 then
      (226227771969330216960000:ℤ)
    else
      (if j.val < 38 then
      (904911087877320867840000:ℤ)
    else
      (3619644351509283471360000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (14478577406037133885440000:ℤ)
    else
      (57914309624148535541760000:ℤ))
    else
      (if j.val < 42 then
      (231657238496594142167040000:ℤ)
    else
      (926628953986376568668160000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (3706515815945506274672640000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-1681275574112881646191509504000000:ℤ)
    else
      (-6725102296451526584766038016000000:ℤ))
    else
      (if j.val < 51 then
      (-26900409185806106339064152064000000:ℤ)
    else
      (if j.val < 52 then
      (-107601636743224425356256608256000000:ℤ)
    else
      (-430406546972897701425026433024000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1721626187891590805700105732096000000:ℤ)
    else
      (-6886504751566363222800422928384000000:ℤ))
    else
      (if j.val < 56 then
      (-27546019006265452891201691713536000000:ℤ)
    else
      (if j.val < 57 then
      (-110184076025061811564806766854144000000:ℤ)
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
      (199917987539872150903185397780158873600000000:ℤ)
    else
      (if j.val < 62 then
      (799671950159488603612741591120635494400000000:ℤ)
    else
      (3198687800637954414450966364482541977600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (12794751202551817657803865457930167910400000000:ℤ)
    else
      (51179004810207270631215461831720671641600000000:ℤ))
    else
      (if j.val < 66 then
      (204716019240829082524861847326882686566400000000:ℤ)
    else
      (if j.val < 67 then
      (818864076963316330099447389307530746265600000000:ℤ)
    else
      (3275456307853265320397789557230122985062400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-23771951699875858389318997490553340576388874240000000000:ℤ)
    else
      (if j.val < 72 then
      (-95087806799503433557275989962213362305555496960000000000:ℤ)
    else
      (-380351227198013734229103959848853449222221987840000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-1521404908792054936916415839395413796888887951360000000000:ℤ)
    else
      (-6085619635168219747665663357581655187555551805440000000000:ℤ))
    else
      (if j.val < 76 then
      (-24342478540672878990662653430326620750222207221760000000000:ℤ)
    else
      (if j.val < 77 then
      (-97369914162691515962650613721306483000888828887040000000000:ℤ)
    else
      (0:ℤ))))))))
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
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 22 then
      (64:ℤ)
    else
      (if j.val < 23 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (4096:ℤ)
    else
      (16384:ℤ))
    else
      (if j.val < 27 then
      (65536:ℤ)
    else
      (if j.val < 28 then
      (262144:ℤ)
    else
      (1048576:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (-237817036800:ℤ)
    else
      (-951268147200:ℤ))
    else
      (if j.val < 37 then
      (-3805072588800:ℤ)
    else
      (if j.val < 38 then
      (-15220290355200:ℤ)
    else
      (-60881161420800:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-243524645683200:ℤ)
    else
      (-974098582732800:ℤ))
    else
      (if j.val < 42 then
      (-3896394330931200:ℤ)
    else
      (-15585577323724800:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-62342309294899200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (42417707244249415680000:ℤ)
    else
      (169670828976997662720000:ℤ))
    else
      (if j.val < 51 then
      (678683315907990650880000:ℤ)
    else
      (if j.val < 52 then
      (2714733263631962603520000:ℤ)
    else
      (10858933054527850414080000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (43435732218111401656320000:ℤ)
    else
      (173742928872445606625280000:ℤ))
    else
      (if j.val < 56 then
      (694971715489782426501120000:ℤ)
    else
      (if j.val < 57 then
      (2779886861959129706004480000:ℤ)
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
      (-6725102296451526584766038016000000:ℤ)
    else
      (if j.val < 62 then
      (-26900409185806106339064152064000000:ℤ)
    else
      (-107601636743224425356256608256000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-430406546972897701425026433024000000:ℤ)
    else
      (-1721626187891590805700105732096000000:ℤ))
    else
      (if j.val < 66 then
      (-6886504751566363222800422928384000000:ℤ)
    else
      (if j.val < 67 then
      (-27546019006265452891201691713536000000:ℤ)
    else
      (-110184076025061811564806766854144000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (999589937699360754515926988900794368000000000:ℤ)
    else
      (if j.val < 72 then
      (3998359750797443018063707955603177472000000000:ℤ)
    else
      (15993439003189772072254831822412709888000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (63973756012759088289019327289650839552000000000:ℤ)
    else
      (255895024051036353156077309158603358208000000000:ℤ))
    else
      (if j.val < 76 then
      (1023580096204145412624309236634413432832000000000:ℤ)
    else
      (if j.val < 77 then
      (4094320384816581650497236946537653731328000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow9 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (64:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))
    else
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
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
      (-237817036800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-951268147200:ℤ)
    else
      (-3805072588800:ℤ))
    else
      (if j.val < 22 then
      (-15220290355200:ℤ)
    else
      (if j.val < 23 then
      (-60881161420800:ℤ)
    else
      (-243524645683200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-974098582732800:ℤ)
    else
      (-3896394330931200:ℤ))
    else
      (if j.val < 27 then
      (-15585577323724800:ℤ)
    else
      (if j.val < 28 then
      (-62342309294899200:ℤ)
    else
      (-249369237179596800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (56556942992332554240000:ℤ)
    else
      (226227771969330216960000:ℤ))
    else
      (if j.val < 37 then
      (904911087877320867840000:ℤ)
    else
      (if j.val < 38 then
      (3619644351509283471360000:ℤ)
    else
      (14478577406037133885440000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (57914309624148535541760000:ℤ)
    else
      (231657238496594142167040000:ℤ))
    else
      (if j.val < 42 then
      (926628953986376568668160000:ℤ)
    else
      (3706515815945506274672640000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (14826063263782025098690560000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-13450204592903053169532076032000000:ℤ)
    else
      (-53800818371612212678128304128000000:ℤ))
    else
      (if j.val < 51 then
      (-215203273486448850712513216512000000:ℤ)
    else
      (if j.val < 52 then
      (-860813093945795402850052866048000000:ℤ)
    else
      (-3443252375783181611400211464192000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-13773009503132726445600845856768000000:ℤ)
    else
      (-55092038012530905782403383427072000000:ℤ))
    else
      (if j.val < 56 then
      (-220368152050123623129613533708288000000:ℤ)
    else
      (if j.val < 57 then
      (-881472608200494492518454134833152000000:ℤ)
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
      (3198687800637954414450966364482541977600000000:ℤ)
    else
      (if j.val < 62 then
      (12794751202551817657803865457930167910400000000:ℤ)
    else
      (51179004810207270631215461831720671641600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (204716019240829082524861847326882686566400000000:ℤ)
    else
      (818864076963316330099447389307530746265600000000:ℤ))
    else
      (if j.val < 66 then
      (3275456307853265320397789557230122985062400000000:ℤ)
    else
      (if j.val < 67 then
      (13101825231413061281591158228920491940249600000000:ℤ)
    else
      (52407300925652245126364632915681967760998400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-760702454396027468458207919697706898444443975680000000000:ℤ)
    else
      (if j.val < 72 then
      (-3042809817584109873832831678790827593777775902720000000000:ℤ)
    else
      (-12171239270336439495331326715163310375111103610880000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-48684957081345757981325306860653241500444414443520000000000:ℤ)
    else
      (-194739828325383031925301227442612966001777657774080000000000:ℤ))
    else
      (if j.val < 76 then
      (-778959313301532127701204909770451864007110631096320000000000:ℤ)
    else
      (if j.val < 77 then
      (-3115837253206128510804819639081807456028442524385280000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow10 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (64:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))
    else
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (64:ℤ)
    else
      (256:ℤ))
    else
      (if j.val < 17 then
      (1024:ℤ)
    else
      (if j.val < 18 then
      (4096:ℤ)
    else
      (59454259200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (237817036800:ℤ)
    else
      (951268147200:ℤ))
    else
      (if j.val < 22 then
      (3805072588800:ℤ)
    else
      (if j.val < 23 then
      (15220290355200:ℤ)
    else
      (60881161420800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (243524645683200:ℤ)
    else
      (974098582732800:ℤ))
    else
      (if j.val < 27 then
      (3896394330931200:ℤ)
    else
      (if j.val < 28 then
      (15585577323724800:ℤ)
    else
      (62342309294899200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (237817036800:ℤ)
    else
      (951268147200:ℤ))
    else
      (if j.val < 32 then
      (3805072588800:ℤ)
    else
      (if j.val < 33 then
      (15220290355200:ℤ)
    else
      (60881161420800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3534808937020784640000:ℤ)
    else
      (14139235748083138560000:ℤ))
    else
      (if j.val < 37 then
      (56556942992332554240000:ℤ)
    else
      (if j.val < 38 then
      (226227771969330216960000:ℤ)
    else
      (904911087877320867840000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (3619644351509283471360000:ℤ)
    else
      (14478577406037133885440000:ℤ))
    else
      (if j.val < 42 then
      (57914309624148535541760000:ℤ)
    else
      (231657238496594142167040000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (926628953986376568668160000:ℤ)
    else
      (14139235748083138560000:ℤ))
    else
      (if j.val < 46 then
      (56556942992332554240000:ℤ)
    else
      (if j.val < 47 then
      (226227771969330216960000:ℤ)
    else
      (904911087877320867840000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (210159446764110205773938688000000:ℤ)
    else
      (840637787056440823095754752000000:ℤ))
    else
      (if j.val < 51 then
      (3362551148225763292383019008000000:ℤ)
    else
      (if j.val < 52 then
      (13450204592903053169532076032000000:ℤ)
    else
      (53800818371612212678128304128000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (215203273486448850712513216512000000:ℤ)
    else
      (860813093945795402850052866048000000:ℤ))
    else
      (if j.val < 56 then
      (3443252375783181611400211464192000000:ℤ)
    else
      (if j.val < 57 then
      (13773009503132726445600845856768000000:ℤ)
    else
      (840637787056440823095754752000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (3362551148225763292383019008000000:ℤ)
    else
      (13450204592903053169532076032000000:ℤ))
    else
      (if j.val < 61 then
      (12494874221242009431449087361259929600000000:ℤ)
    else
      (if j.val < 62 then
      (49979496884968037725796349445039718400000000:ℤ)
    else
      (199917987539872150903185397780158873600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (799671950159488603612741591120635494400000000:ℤ)
    else
      (3198687800637954414450966364482541977600000000:ℤ))
    else
      (if j.val < 66 then
      (12794751202551817657803865457930167910400000000:ℤ)
    else
      (if j.val < 67 then
      (51179004810207270631215461831720671641600000000:ℤ)
    else
      (204716019240829082524861847326882686566400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (49979496884968037725796349445039718400000000:ℤ)
    else
      (199917987539872150903185397780158873600000000:ℤ))
    else
      (if j.val < 71 then
      (742873490621120574666218671579791893012152320000000000:ℤ)
    else
      (if j.val < 72 then
      (2971493962484482298664874686319167572048609280000000000:ℤ)
    else
      (11885975849937929194659498745276670288194437120000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (47543903399751716778637994981106681152777748480000000000:ℤ)
    else
      (190175613599006867114551979924426724611110993920000000000:ℤ))
    else
      (if j.val < 76 then
      (760702454396027468458207919697706898444443975680000000000:ℤ)
    else
      (if j.val < 77 then
      (3042809817584109873832831678790827593777775902720000000000:ℤ)
    else
      (2971493962484482298664874686319167572048609280000000000:ℤ))))))))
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
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 22 then
      (64:ℤ)
    else
      (if j.val < 23 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (4096:ℤ)
    else
      (16384:ℤ))
    else
      (if j.val < 27 then
      (65536:ℤ)
    else
      (if j.val < 28 then
      (262144:ℤ)
    else
      (1048576:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 32 then
      (64:ℤ)
    else
      (if j.val < 33 then
      (256:ℤ)
    else
      (1024:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (118908518400:ℤ)
    else
      (475634073600:ℤ))
    else
      (if j.val < 37 then
      (1902536294400:ℤ)
    else
      (if j.val < 38 then
      (7610145177600:ℤ)
    else
      (30440580710400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (121762322841600:ℤ)
    else
      (487049291366400:ℤ))
    else
      (if j.val < 42 then
      (1948197165465600:ℤ)
    else
      (7792788661862400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (31171154647449600:ℤ)
    else
      (475634073600:ℤ))
    else
      (if j.val < 46 then
      (1902536294400:ℤ)
    else
      (if j.val < 47 then
      (7610145177600:ℤ)
    else
      (30440580710400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (10604426811062353920000:ℤ)
    else
      (42417707244249415680000:ℤ))
    else
      (if j.val < 51 then
      (169670828976997662720000:ℤ)
    else
      (if j.val < 52 then
      (678683315907990650880000:ℤ)
    else
      (2714733263631962603520000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (10858933054527850414080000:ℤ)
    else
      (43435732218111401656320000:ℤ))
    else
      (if j.val < 56 then
      (173742928872445606625280000:ℤ)
    else
      (if j.val < 57 then
      (694971715489782426501120000:ℤ)
    else
      (42417707244249415680000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (169670828976997662720000:ℤ)
    else
      (678683315907990650880000:ℤ))
    else
      (if j.val < 61 then
      (840637787056440823095754752000000:ℤ)
    else
      (if j.val < 62 then
      (3362551148225763292383019008000000:ℤ)
    else
      (13450204592903053169532076032000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (53800818371612212678128304128000000:ℤ)
    else
      (215203273486448850712513216512000000:ℤ))
    else
      (if j.val < 66 then
      (860813093945795402850052866048000000:ℤ)
    else
      (if j.val < 67 then
      (3443252375783181611400211464192000000:ℤ)
    else
      (13773009503132726445600845856768000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (3362551148225763292383019008000000:ℤ)
    else
      (13450204592903053169532076032000000:ℤ))
    else
      (if j.val < 71 then
      (62474371106210047157245436806299648000000000:ℤ)
    else
      (if j.val < 72 then
      (249897484424840188628981747225198592000000000:ℤ)
    else
      (999589937699360754515926988900794368000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (3998359750797443018063707955603177472000000000:ℤ)
    else
      (15993439003189772072254831822412709888000000000:ℤ))
    else
      (if j.val < 76 then
      (63973756012759088289019327289650839552000000000:ℤ)
    else
      (if j.val < 77 then
      (255895024051036353156077309158603358208000000000:ℤ)
    else
      (249897484424840188628981747225198592000000000:ℤ))))))))
def rowRow12 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (16:ℤ)
    else
      (64:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (256:ℤ)
    else
      (1024:ℤ))
    else
      (if j.val < 7 then
      (4096:ℤ)
    else
      (if j.val < 8 then
      (16384:ℤ)
    else
      (65536:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (262144:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 12 then
      (4194304:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (64:ℤ)
    else
      (256:ℤ))
    else
      (if j.val < 17 then
      (1024:ℤ)
    else
      (if j.val < 18 then
      (4096:ℤ)
    else
      (118908518400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (475634073600:ℤ)
    else
      (1902536294400:ℤ))
    else
      (if j.val < 22 then
      (7610145177600:ℤ)
    else
      (if j.val < 23 then
      (30440580710400:ℤ)
    else
      (121762322841600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (487049291366400:ℤ)
    else
      (1948197165465600:ℤ))
    else
      (if j.val < 27 then
      (7792788661862400:ℤ)
    else
      (if j.val < 28 then
      (31171154647449600:ℤ)
    else
      (124684618589798400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (475634073600:ℤ)
    else
      (1902536294400:ℤ))
    else
      (if j.val < 32 then
      (7610145177600:ℤ)
    else
      (if j.val < 33 then
      (30440580710400:ℤ)
    else
      (121762322841600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (14139235748083138560000:ℤ)
    else
      (56556942992332554240000:ℤ))
    else
      (if j.val < 37 then
      (226227771969330216960000:ℤ)
    else
      (if j.val < 38 then
      (904911087877320867840000:ℤ)
    else
      (3619644351509283471360000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (14478577406037133885440000:ℤ)
    else
      (57914309624148535541760000:ℤ))
    else
      (if j.val < 42 then
      (231657238496594142167040000:ℤ)
    else
      (926628953986376568668160000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (3706515815945506274672640000:ℤ)
    else
      (56556942992332554240000:ℤ))
    else
      (if j.val < 46 then
      (226227771969330216960000:ℤ)
    else
      (if j.val < 47 then
      (904911087877320867840000:ℤ)
    else
      (3619644351509283471360000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1681275574112881646191509504000000:ℤ)
    else
      (6725102296451526584766038016000000:ℤ))
    else
      (if j.val < 51 then
      (26900409185806106339064152064000000:ℤ)
    else
      (if j.val < 52 then
      (107601636743224425356256608256000000:ℤ)
    else
      (430406546972897701425026433024000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1721626187891590805700105732096000000:ℤ)
    else
      (6886504751566363222800422928384000000:ℤ))
    else
      (if j.val < 56 then
      (27546019006265452891201691713536000000:ℤ)
    else
      (if j.val < 57 then
      (110184076025061811564806766854144000000:ℤ)
    else
      (6725102296451526584766038016000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (26900409185806106339064152064000000:ℤ)
    else
      (107601636743224425356256608256000000:ℤ))
    else
      (if j.val < 61 then
      (199917987539872150903185397780158873600000000:ℤ)
    else
      (if j.val < 62 then
      (799671950159488603612741591120635494400000000:ℤ)
    else
      (3198687800637954414450966364482541977600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (12794751202551817657803865457930167910400000000:ℤ)
    else
      (51179004810207270631215461831720671641600000000:ℤ))
    else
      (if j.val < 66 then
      (204716019240829082524861847326882686566400000000:ℤ)
    else
      (if j.val < 67 then
      (818864076963316330099447389307530746265600000000:ℤ)
    else
      (3275456307853265320397789557230122985062400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (799671950159488603612741591120635494400000000:ℤ)
    else
      (3198687800637954414450966364482541977600000000:ℤ))
    else
      (if j.val < 71 then
      (23771951699875858389318997490553340576388874240000000000:ℤ)
    else
      (if j.val < 72 then
      (95087806799503433557275989962213362305555496960000000000:ℤ)
    else
      (380351227198013734229103959848853449222221987840000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1521404908792054936916415839395413796888887951360000000000:ℤ)
    else
      (6085619635168219747665663357581655187555551805440000000000:ℤ))
    else
      (if j.val < 76 then
      (24342478540672878990662653430326620750222207221760000000000:ℤ)
    else
      (if j.val < 77 then
      (97369914162691515962650613721306483000888828887040000000000:ℤ)
    else
      (95087806799503433557275989962213362305555496960000000000:ℤ))))))))
def rowRow13 (j : Fin 78) : ℤ :=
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
      (4:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (64:ℤ)
    else
      (256:ℤ))
    else
      (if j.val < 17 then
      (1024:ℤ)
    else
      (if j.val < 18 then
      (4096:ℤ)
    else
      (0:ℤ))))))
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
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (237817036800:ℤ)
    else
      (951268147200:ℤ))
    else
      (if j.val < 32 then
      (3805072588800:ℤ)
    else
      (if j.val < 33 then
      (15220290355200:ℤ)
    else
      (60881161420800:ℤ))))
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
      (0:ℤ))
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
      (14139235748083138560000:ℤ))
    else
      (if j.val < 46 then
      (56556942992332554240000:ℤ)
    else
      (if j.val < 47 then
      (226227771969330216960000:ℤ)
    else
      (904911087877320867840000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (840637787056440823095754752000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (3362551148225763292383019008000000:ℤ)
    else
      (13450204592903053169532076032000000:ℤ))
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
      (49979496884968037725796349445039718400000000:ℤ)
    else
      (199917987539872150903185397780158873600000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (2971493962484482298664874686319167572048609280000000000:ℤ))))))))
def rowRow14 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (192:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1024:ℤ)
    else
      (5120:ℤ))
    else
      (if j.val < 7 then
      (24576:ℤ)
    else
      (if j.val < 8 then
      (114688:ℤ)
    else
      (524288:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (2359296:ℤ)
    else
      (10485760:ℤ))
    else
      (if j.val < 12 then
      (46137344:ℤ)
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
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-475634073600:ℤ)
    else
      (-3805072588800:ℤ))
    else
      (if j.val < 22 then
      (-22830435532800:ℤ)
    else
      (if j.val < 23 then
      (-121762322841600:ℤ)
    else
      (-608811614208000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-2922295748198400:ℤ)
    else
      (-13637380158259200:ℤ))
    else
      (if j.val < 27 then
      (-62342309294899200:ℤ)
    else
      (if j.val < 28 then
      (-280540391827046400:ℤ)
    else
      (-1246846185897984000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (56556942992332554240000:ℤ))
    else
      (if j.val < 37 then
      (452455543938660433920000:ℤ)
    else
      (if j.val < 38 then
      (2714733263631962603520000:ℤ)
    else
      (14478577406037133885440000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (72392887030185669427200000:ℤ)
    else
      (347485857744891213250560000:ℤ))
    else
      (if j.val < 42 then
      (1621600669476158995169280000:ℤ)
    else
      (7413031631891012549345280000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (33358642343509556472053760000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (-6725102296451526584766038016000000:ℤ))
    else
      (if j.val < 51 then
      (-53800818371612212678128304128000000:ℤ)
    else
      (if j.val < 52 then
      (-322804910229673276068769824768000000:ℤ)
    else
      (-1721626187891590805700105732096000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-8608130939457954028500528660480000000:ℤ)
    else
      (-41319028509398179336802537570304000000:ℤ))
    else
      (if j.val < 56 then
      (-192822133043858170238411841994752000000:ℤ)
    else
      (if j.val < 57 then
      (-881472608200494492518454134833152000000:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 62 then
      (799671950159488603612741591120635494400000000:ℤ)
    else
      (6397375601275908828901932728965083955200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (38384253607655452973411596373790503731200000000:ℤ)
    else
      (204716019240829082524861847326882686566400000000:ℤ))
    else
      (if j.val < 66 then
      (1023580096204145412624309236634413432832000000000:ℤ)
    else
      (if j.val < 67 then
      (4913184461779897980596684335845184477593600000000:ℤ)
    else
      (22928194154972857242784526900610860895436800000000:ℤ)))))
    else
      (if j.val < 73 then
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
      (-95087806799503433557275989962213362305555496960000000000:ℤ)
    else
      (-760702454396027468458207919697706898444443975680000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-4564214726376164810749247518186241390666663854080000000000:ℤ)
    else
      (-24342478540672878990662653430326620750222207221760000000000:ℤ))
    else
      (if j.val < 76 then
      (-121712392703364394953313267151633103751111036108800000000000:ℤ)
    else
      (if j.val < 77 then
      (-584219484976149095775903682327838898005332973322240000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow15 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 3 then
      (32:ℤ)
    else
      (192:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1024:ℤ)
    else
      (5120:ℤ))
    else
      (if j.val < 7 then
      (24576:ℤ)
    else
      (if j.val < 8 then
      (114688:ℤ)
    else
      (524288:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (2359296:ℤ)
    else
      (10485760:ℤ))
    else
      (if j.val < 12 then
      (46137344:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (128:ℤ)
    else
      (768:ℤ))
    else
      (if j.val < 17 then
      (4096:ℤ)
    else
      (if j.val < 18 then
      (20480:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (237817036800:ℤ)
    else
      (1902536294400:ℤ))
    else
      (if j.val < 22 then
      (11415217766400:ℤ)
    else
      (if j.val < 23 then
      (60881161420800:ℤ)
    else
      (304405807104000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1461147874099200:ℤ)
    else
      (6818690079129600:ℤ))
    else
      (if j.val < 27 then
      (31171154647449600:ℤ)
    else
      (if j.val < 28 then
      (140270195913523200:ℤ)
    else
      (623423092948992000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (951268147200:ℤ))
    else
      (if j.val < 32 then
      (7610145177600:ℤ)
    else
      (if j.val < 33 then
      (45660871065600:ℤ)
    else
      (243524645683200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (14139235748083138560000:ℤ))
    else
      (if j.val < 37 then
      (113113885984665108480000:ℤ)
    else
      (if j.val < 38 then
      (678683315907990650880000:ℤ)
    else
      (3619644351509283471360000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (18098221757546417356800000:ℤ)
    else
      (86871464436222803312640000:ℤ))
    else
      (if j.val < 42 then
      (405400167369039748792320000:ℤ)
    else
      (1853257907972753137336320000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (8339660585877389118013440000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (56556942992332554240000:ℤ)
    else
      (if j.val < 47 then
      (452455543938660433920000:ℤ)
    else
      (2714733263631962603520000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (840637787056440823095754752000000:ℤ))
    else
      (if j.val < 51 then
      (6725102296451526584766038016000000:ℤ)
    else
      (if j.val < 52 then
      (40350613778709159508596228096000000:ℤ)
    else
      (215203273486448850712513216512000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1076016367432244253562566082560000000:ℤ)
    else
      (5164878563674772417100317196288000000:ℤ))
    else
      (if j.val < 56 then
      (24102766630482271279801480249344000000:ℤ)
    else
      (if j.val < 57 then
      (110184076025061811564806766854144000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (3362551148225763292383019008000000:ℤ)
    else
      (26900409185806106339064152064000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (49979496884968037725796349445039718400000000:ℤ)
    else
      (399835975079744301806370795560317747200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (2399015850478465810838224773361906483200000000:ℤ)
    else
      (12794751202551817657803865457930167910400000000:ℤ))
    else
      (if j.val < 66 then
      (63973756012759088289019327289650839552000000000:ℤ)
    else
      (if j.val < 67 then
      (307074028861243623787292770990324029849600000000:ℤ)
    else
      (1433012134685803577674032931288178805964800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (199917987539872150903185397780158873600000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (2971493962484482298664874686319167572048609280000000000:ℤ)
    else
      (23771951699875858389318997490553340576388874240000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (142631710199255150335913984943320043458333245440000000000:ℤ)
    else
      (760702454396027468458207919697706898444443975680000000000:ℤ))
    else
      (if j.val < 76 then
      (3803512271980137342291039598488534492222219878400000000000:ℤ)
    else
      (if j.val < 77 then
      (18256858905504659242996990072744965562666655416320000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow16 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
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
      (178362777600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (2853804441600:ℤ)
    else
      (45660871065600:ℤ))
    else
      (if j.val < 22 then
      (730573937049600:ℤ)
    else
      (if j.val < 23 then
      (11689182992793600:ℤ)
    else
      (187026927884697600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (2992430846155161600:ℤ)
    else
      (47878893538482585600:ℤ))
    else
      (if j.val < 27 then
      (766062296615721369600:ℤ)
    else
      (if j.val < 28 then
      (12256996745851541913600:ℤ)
    else
      (196111947933624670617600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (31813280433187061760000:ℤ)
    else
      (509012486930992988160000:ℤ))
    else
      (if j.val < 37 then
      (8144199790895887810560000:ℤ)
    else
      (if j.val < 38 then
      (130307196654334204968960000:ℤ)
    else
      (2084915146469347279503360000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (33358642343509556472053760000:ℤ)
    else
      (533738277496152903552860160000:ℤ))
    else
      (if j.val < 42 then
      (8539812439938446456845762560000:ℤ)
    else
      (136636999039015143309532200960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2186191984624242292952515215360000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (5674305062630975555896344576000000:ℤ)
    else
      (90788881002095608894341513216000000:ℤ))
    else
      (if j.val < 51 then
      (1452622096033529742309464211456000000:ℤ)
    else
      (if j.val < 52 then
      (23241953536536475876951427383296000000:ℤ)
    else
      (371871256584583614031222838132736000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (5949940105353337824499565410123776000000:ℤ)
    else
      (95199041685653405191993046561980416000000:ℤ))
    else
      (if j.val < 56 then
      (1523184666970454483071888744991686656000000:ℤ)
    else
      (if j.val < 57 then
      (24370954671527271729150219919866986496000000:ℤ)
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
      (1012084811920602763947376076262054297600000000:ℤ)
    else
      (if j.val < 62 then
      (16193356990729644223158017220192868761600000000:ℤ)
    else
      (259093711851674307570528275523085900185600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (4145499389626788921128452408369374402969600000000:ℤ)
    else
      (66327990234028622738055238533909990447513600000000:ℤ))
    else
      (if j.val < 66 then
      (1061247843744457963808883816542559847160217600000000:ℤ)
    else
      (if j.val < 67 then
      (16979965499911327420942141064680957554563481600000000:ℤ)
    else
      (271679447998581238735074257034895320873015705600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (180518258220932299643891137193889430001953013760000000000:ℤ)
    else
      (if j.val < 72 then
      (2888292131534916794302258195102230880031248220160000000000:ℤ)
    else
      (46212674104558668708836131121635694080499971522560000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (739402785672938699341378097946171105287999544360960000000000:ℤ)
    else
      (11830444570767019189462049567138737684607992709775360000000000:ℤ))
    else
      (if j.val < 76 then
      (189287113132272307031392793074219802953727883356405760000000000:ℤ)
    else
      (if j.val < 77 then
      (3028593810116356912502284689187516847259646133702492160000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow17 (j : Fin 78) : ℤ :=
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
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (16:ℤ)
    else
      (256:ℤ))
    else
      (if j.val < 22 then
      (4096:ℤ)
    else
      (if j.val < 23 then
      (65536:ℤ)
    else
      (1048576:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (16777216:ℤ)
    else
      (268435456:ℤ))
    else
      (if j.val < 27 then
      (4294967296:ℤ)
    else
      (if j.val < 28 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (356725555200:ℤ)
    else
      (5707608883200:ℤ))
    else
      (if j.val < 37 then
      (91321742131200:ℤ)
    else
      (if j.val < 38 then
      (1461147874099200:ℤ)
    else
      (23378365985587200:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (374053855769395200:ℤ)
    else
      (5984861692310323200:ℤ))
    else
      (if j.val < 42 then
      (95757787076965171200:ℤ)
    else
      (1532124593231442739200:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (24513993491703083827200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (95439841299561185280000:ℤ)
    else
      (1527037460792978964480000:ℤ))
    else
      (if j.val < 51 then
      (24432599372687663431680000:ℤ)
    else
      (if j.val < 52 then
      (390921589963002614906880000:ℤ)
    else
      (6254745439408041838510080000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (100075927030528669416161280000:ℤ)
    else
      (1601214832488458710658580480000:ℤ))
    else
      (if j.val < 56 then
      (25619437319815339370537287680000:ℤ)
    else
      (if j.val < 57 then
      (409910997117045429928596602880000:ℤ)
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
      (22697220250523902223585378304000000:ℤ)
    else
      (if j.val < 62 then
      (363155524008382435577366052864000000:ℤ)
    else
      (5810488384134118969237856845824000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (92967814146145903507805709533184000000:ℤ)
    else
      (1487485026338334456124891352530944000000:ℤ))
    else
      (if j.val < 66 then
      (23799760421413351297998261640495104000000:ℤ)
    else
      (if j.val < 67 then
      (380796166742613620767972186247921664000000:ℤ)
    else
      (6092738667881817932287554979966746624000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (5060424059603013819736880381310271488000000000:ℤ)
    else
      (if j.val < 72 then
      (80966784953648221115790086100964343808000000000:ℤ)
    else
      (1295468559258371537852641377615429500928000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (20727496948133944605642262041846872014848000000000:ℤ)
    else
      (331639951170143113690276192669549952237568000000000:ℤ))
    else
      (if j.val < 76 then
      (5306239218722289819044419082712799235801088000000000:ℤ)
    else
      (if j.val < 77 then
      (84899827499556637104710705323404787772817408000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow18 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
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
      (356725555200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (5707608883200:ℤ)
    else
      (91321742131200:ℤ))
    else
      (if j.val < 22 then
      (1461147874099200:ℤ)
    else
      (if j.val < 23 then
      (23378365985587200:ℤ)
    else
      (374053855769395200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (5984861692310323200:ℤ)
    else
      (95757787076965171200:ℤ))
    else
      (if j.val < 27 then
      (1532124593231442739200:ℤ)
    else
      (if j.val < 28 then
      (24513993491703083827200:ℤ)
    else
      (392223895867249341235200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (127253121732748247040000:ℤ)
    else
      (2036049947723971952640000:ℤ))
    else
      (if j.val < 37 then
      (32576799163583551242240000:ℤ)
    else
      (if j.val < 38 then
      (521228786617336819875840000:ℤ)
    else
      (8339660585877389118013440000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (133434569374038225888215040000:ℤ)
    else
      (2134953109984611614211440640000:ℤ))
    else
      (if j.val < 42 then
      (34159249759753785827383050240000:ℤ)
    else
      (546547996156060573238128803840000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (8744767938496969171810060861440000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (45394440501047804447170756608000000:ℤ)
    else
      (726311048016764871154732105728000000:ℤ))
    else
      (if j.val < 51 then
      (11620976768268237938475713691648000000:ℤ)
    else
      (if j.val < 52 then
      (185935628292291807015611419066368000000:ℤ)
    else
      (2974970052676668912249782705061888000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (47599520842826702595996523280990208000000:ℤ)
    else
      (761592333485227241535944372495843328000000:ℤ))
    else
      (if j.val < 56 then
      (12185477335763635864575109959933493248000000:ℤ)
    else
      (if j.val < 57 then
      (194967637372218173833201759358935891968000000:ℤ)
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
      (16193356990729644223158017220192868761600000000:ℤ)
    else
      (if j.val < 62 then
      (259093711851674307570528275523085900185600000000:ℤ)
    else
      (4145499389626788921128452408369374402969600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (66327990234028622738055238533909990447513600000000:ℤ)
    else
      (1061247843744457963808883816542559847160217600000000:ℤ))
    else
      (if j.val < 66 then
      (16979965499911327420942141064680957554563481600000000:ℤ)
    else
      (if j.val < 67 then
      (271679447998581238735074257034895320873015705600000000:ℤ)
    else
      (4346871167977299819761188112558325133968251289600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (5776584263069833588604516390204461760062496440320000000000:ℤ)
    else
      (if j.val < 72 then
      (92425348209117337417672262243271388160999943045120000000000:ℤ)
    else
      (1478805571345877398682756195892342210575999088721920000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (23660889141534038378924099134277475369215985419550720000000000:ℤ)
    else
      (378574226264544614062785586148439605907455766712811520000000000:ℤ))
    else
      (if j.val < 76 then
      (6057187620232713825004569378375033694519292267404984320000000000:ℤ)
    else
      (if j.val < 77 then
      (96915001923723421200073110054000539112308676278479749120000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow19 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1024:ℤ)
    else
      (16384:ℤ))
    else
      (if j.val < 17 then
      (262144:ℤ)
    else
      (if j.val < 18 then
      (4194304:ℤ)
    else
      (-89181388800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-1426902220800:ℤ)
    else
      (-22830435532800:ℤ))
    else
      (if j.val < 22 then
      (-365286968524800:ℤ)
    else
      (if j.val < 23 then
      (-5844591496396800:ℤ)
    else
      (-93513463942348800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-1496215423077580800:ℤ)
    else
      (-23939446769241292800:ℤ))
    else
      (if j.val < 27 then
      (-383031148307860684800:ℤ)
    else
      (if j.val < 28 then
      (-6128498372925770956800:ℤ)
    else
      (-98055973966812335308800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-356725555200:ℤ)
    else
      (-5707608883200:ℤ))
    else
      (if j.val < 32 then
      (-91321742131200:ℤ)
    else
      (if j.val < 33 then
      (-1461147874099200:ℤ)
    else
      (-23378365985587200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (7953320108296765440000:ℤ)
    else
      (127253121732748247040000:ℤ))
    else
      (if j.val < 37 then
      (2036049947723971952640000:ℤ)
    else
      (if j.val < 38 then
      (32576799163583551242240000:ℤ)
    else
      (521228786617336819875840000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (8339660585877389118013440000:ℤ)
    else
      (133434569374038225888215040000:ℤ))
    else
      (if j.val < 42 then
      (2134953109984611614211440640000:ℤ)
    else
      (34159249759753785827383050240000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (546547996156060573238128803840000:ℤ)
    else
      (31813280433187061760000:ℤ))
    else
      (if j.val < 46 then
      (509012486930992988160000:ℤ)
    else
      (if j.val < 47 then
      (8144199790895887810560000:ℤ)
    else
      (130307196654334204968960000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-709288132828871944487043072000000:ℤ)
    else
      (-11348610125261951111792689152000000:ℤ))
    else
      (if j.val < 51 then
      (-181577762004191217788683026432000000:ℤ)
    else
      (if j.val < 52 then
      (-2905244192067059484618928422912000000:ℤ)
    else
      (-46483907073072951753902854766592000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-743742513169167228062445676265472000000:ℤ)
    else
      (-11899880210706675648999130820247552000000:ℤ))
    else
      (if j.val < 56 then
      (-190398083371306810383986093123960832000000:ℤ)
    else
      (if j.val < 57 then
      (-3046369333940908966143777489983373312000000:ℤ)
    else
      (-2837152531315487777948172288000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-45394440501047804447170756608000000:ℤ)
    else
      (-726311048016764871154732105728000000:ℤ))
    else
      (if j.val < 61 then
      (63255300745037672746711004766378393600000000:ℤ)
    else
      (if j.val < 62 then
      (1012084811920602763947376076262054297600000000:ℤ)
    else
      (16193356990729644223158017220192868761600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (259093711851674307570528275523085900185600000000:ℤ)
    else
      (4145499389626788921128452408369374402969600000000:ℤ))
    else
      (if j.val < 66 then
      (66327990234028622738055238533909990447513600000000:ℤ)
    else
      (if j.val < 67 then
      (1061247843744457963808883816542559847160217600000000:ℤ)
    else
      (16979965499911327420942141064680957554563481600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (253021202980150690986844019065513574400000000:ℤ)
    else
      (4048339247682411055789504305048217190400000000:ℤ))
    else
      (if j.val < 71 then
      (-5641195569404134363871598037309044687561031680000000000:ℤ)
    else
      (if j.val < 72 then
      (-90259129110466149821945568596944715000976506880000000000:ℤ)
    else
      (-1444146065767458397151129097551115440015624110080000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-23106337052279334354418065560817847040249985761280000000000:ℤ)
    else
      (-369701392836469349670689048973085552643999772180480000000000:ℤ))
    else
      (if j.val < 76 then
      (-5915222285383509594731024783569368842303996354887680000000000:ℤ)
    else
      (if j.val < 77 then
      (-94643556566136153515696396537109901476863941678202880000000000:ℤ)
    else
      (-22564782277616537455486392149236178750244126720000000000:ℤ))))))))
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
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (16:ℤ)
    else
      (256:ℤ))
    else
      (if j.val < 22 then
      (4096:ℤ)
    else
      (if j.val < 23 then
      (65536:ℤ)
    else
      (1048576:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (16777216:ℤ)
    else
      (268435456:ℤ))
    else
      (if j.val < 27 then
      (4294967296:ℤ)
    else
      (if j.val < 28 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 32 then
      (1024:ℤ)
    else
      (if j.val < 33 then
      (16384:ℤ)
    else
      (262144:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-178362777600:ℤ)
    else
      (-2853804441600:ℤ))
    else
      (if j.val < 37 then
      (-45660871065600:ℤ)
    else
      (if j.val < 38 then
      (-730573937049600:ℤ)
    else
      (-11689182992793600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-187026927884697600:ℤ)
    else
      (-2992430846155161600:ℤ))
    else
      (if j.val < 42 then
      (-47878893538482585600:ℤ)
    else
      (-766062296615721369600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-12256996745851541913600:ℤ)
    else
      (-713451110400:ℤ))
    else
      (if j.val < 46 then
      (-11415217766400:ℤ)
    else
      (if j.val < 47 then
      (-182643484262400:ℤ)
    else
      (-2922295748198400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (23859960324890296320000:ℤ)
    else
      (381759365198244741120000:ℤ))
    else
      (if j.val < 51 then
      (6108149843171915857920000:ℤ)
    else
      (if j.val < 52 then
      (97730397490750653726720000:ℤ)
    else
      (1563686359852010459627520000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (25018981757632167354040320000:ℤ)
    else
      (400303708122114677664645120000:ℤ))
    else
      (if j.val < 56 then
      (6404859329953834842634321920000:ℤ)
    else
      (if j.val < 57 then
      (102477749279261357482149150720000:ℤ)
    else
      (95439841299561185280000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (1527037460792978964480000:ℤ)
    else
      (24432599372687663431680000:ℤ))
    else
      (if j.val < 61 then
      (-2837152531315487777948172288000000:ℤ)
    else
      (if j.val < 62 then
      (-45394440501047804447170756608000000:ℤ)
    else
      (-726311048016764871154732105728000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-11620976768268237938475713691648000000:ℤ)
    else
      (-185935628292291807015611419066368000000:ℤ))
    else
      (if j.val < 66 then
      (-2974970052676668912249782705061888000000:ℤ)
    else
      (if j.val < 67 then
      (-47599520842826702595996523280990208000000:ℤ)
    else
      (-761592333485227241535944372495843328000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-11348610125261951111792689152000000:ℤ)
    else
      (-181577762004191217788683026432000000:ℤ))
    else
      (if j.val < 71 then
      (316276503725188363733555023831891968000000000:ℤ)
    else
      (if j.val < 72 then
      (5060424059603013819736880381310271488000000000:ℤ)
    else
      (80966784953648221115790086100964343808000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1295468559258371537852641377615429500928000000000:ℤ)
    else
      (20727496948133944605642262041846872014848000000000:ℤ))
    else
      (if j.val < 76 then
      (331639951170143113690276192669549952237568000000000:ℤ)
    else
      (if j.val < 77 then
      (5306239218722289819044419082712799235801088000000000:ℤ)
    else
      (1265106014900753454934220095327567872000000000:ℤ))))))))
def rowRow21 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (65536:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 7 then
      (16777216:ℤ)
    else
      (if j.val < 8 then
      (268435456:ℤ)
    else
      (4294967296:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (68719476736:ℤ)
    else
      (1099511627776:ℤ))
    else
      (if j.val < 12 then
      (17592186044416:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1024:ℤ)
    else
      (16384:ℤ))
    else
      (if j.val < 17 then
      (262144:ℤ)
    else
      (if j.val < 18 then
      (4194304:ℤ)
    else
      (-178362777600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-2853804441600:ℤ)
    else
      (-45660871065600:ℤ))
    else
      (if j.val < 22 then
      (-730573937049600:ℤ)
    else
      (if j.val < 23 then
      (-11689182992793600:ℤ)
    else
      (-187026927884697600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-2992430846155161600:ℤ)
    else
      (-47878893538482585600:ℤ))
    else
      (if j.val < 27 then
      (-766062296615721369600:ℤ)
    else
      (if j.val < 28 then
      (-12256996745851541913600:ℤ)
    else
      (-196111947933624670617600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-713451110400:ℤ)
    else
      (-11415217766400:ℤ))
    else
      (if j.val < 32 then
      (-182643484262400:ℤ)
    else
      (if j.val < 33 then
      (-2922295748198400:ℤ)
    else
      (-46756731971174400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (31813280433187061760000:ℤ)
    else
      (509012486930992988160000:ℤ))
    else
      (if j.val < 37 then
      (8144199790895887810560000:ℤ)
    else
      (if j.val < 38 then
      (130307196654334204968960000:ℤ)
    else
      (2084915146469347279503360000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (33358642343509556472053760000:ℤ)
    else
      (533738277496152903552860160000:ℤ))
    else
      (if j.val < 42 then
      (8539812439938446456845762560000:ℤ)
    else
      (136636999039015143309532200960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2186191984624242292952515215360000:ℤ)
    else
      (127253121732748247040000:ℤ))
    else
      (if j.val < 46 then
      (2036049947723971952640000:ℤ)
    else
      (if j.val < 47 then
      (32576799163583551242240000:ℤ)
    else
      (521228786617336819875840000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-5674305062630975555896344576000000:ℤ)
    else
      (-90788881002095608894341513216000000:ℤ))
    else
      (if j.val < 51 then
      (-1452622096033529742309464211456000000:ℤ)
    else
      (if j.val < 52 then
      (-23241953536536475876951427383296000000:ℤ)
    else
      (-371871256584583614031222838132736000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-5949940105353337824499565410123776000000:ℤ)
    else
      (-95199041685653405191993046561980416000000:ℤ))
    else
      (if j.val < 56 then
      (-1523184666970454483071888744991686656000000:ℤ)
    else
      (if j.val < 57 then
      (-24370954671527271729150219919866986496000000:ℤ)
    else
      (-22697220250523902223585378304000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-363155524008382435577366052864000000:ℤ)
    else
      (-5810488384134118969237856845824000000:ℤ))
    else
      (if j.val < 61 then
      (1012084811920602763947376076262054297600000000:ℤ)
    else
      (if j.val < 62 then
      (16193356990729644223158017220192868761600000000:ℤ)
    else
      (259093711851674307570528275523085900185600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (4145499389626788921128452408369374402969600000000:ℤ)
    else
      (66327990234028622738055238533909990447513600000000:ℤ))
    else
      (if j.val < 66 then
      (1061247843744457963808883816542559847160217600000000:ℤ)
    else
      (if j.val < 67 then
      (16979965499911327420942141064680957554563481600000000:ℤ)
    else
      (271679447998581238735074257034895320873015705600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (4048339247682411055789504305048217190400000000:ℤ)
    else
      (64773427962918576892632068880771475046400000000:ℤ))
    else
      (if j.val < 71 then
      (-180518258220932299643891137193889430001953013760000000000:ℤ)
    else
      (if j.val < 72 then
      (-2888292131534916794302258195102230880031248220160000000000:ℤ)
    else
      (-46212674104558668708836131121635694080499971522560000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-739402785672938699341378097946171105287999544360960000000000:ℤ)
    else
      (-11830444570767019189462049567138737684607992709775360000000000:ℤ))
    else
      (if j.val < 76 then
      (-189287113132272307031392793074219802953727883356405760000000000:ℤ)
    else
      (if j.val < 77 then
      (-3028593810116356912502284689187516847259646133702492160000000000:ℤ)
    else
      (-722073032883729198575564548775557720007812055040000000000:ℤ))))))))
def rowRow22 (j : Fin 78) : ℤ :=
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
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1024:ℤ)
    else
      (16384:ℤ))
    else
      (if j.val < 17 then
      (262144:ℤ)
    else
      (if j.val < 18 then
      (4194304:ℤ)
    else
      (0:ℤ))))))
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
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-356725555200:ℤ)
    else
      (-5707608883200:ℤ))
    else
      (if j.val < 32 then
      (-91321742131200:ℤ)
    else
      (if j.val < 33 then
      (-1461147874099200:ℤ)
    else
      (-23378365985587200:ℤ))))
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
      (0:ℤ))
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
      (31813280433187061760000:ℤ))
    else
      (if j.val < 46 then
      (509012486930992988160000:ℤ)
    else
      (if j.val < 47 then
      (8144199790895887810560000:ℤ)
    else
      (130307196654334204968960000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (-2837152531315487777948172288000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-45394440501047804447170756608000000:ℤ)
    else
      (-726311048016764871154732105728000000:ℤ))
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
      (253021202980150690986844019065513574400000000:ℤ)
    else
      (4048339247682411055789504305048217190400000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (-22564782277616537455486392149236178750244126720000000000:ℤ))))))))
def rowRow23 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (6144:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (131072:ℤ)
    else
      (2621440:ℤ))
    else
      (if j.val < 7 then
      (50331648:ℤ)
    else
      (if j.val < 8 then
      (939524096:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (309237645312:ℤ)
    else
      (5497558138880:ℤ))
    else
      (if j.val < 12 then
      (96757023244288:ℤ)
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
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1426902220800:ℤ)
    else
      (45660871065600:ℤ))
    else
      (if j.val < 22 then
      (1095860905574400:ℤ)
    else
      (if j.val < 23 then
      (23378365985587200:ℤ)
    else
      (467567319711744000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (8977292538465484800:ℤ)
    else
      (167576127384689049600:ℤ))
    else
      (if j.val < 27 then
      (3064249186462885478400:ℤ)
    else
      (if j.val < 28 then
      (55156485356331938611200:ℤ)
    else
      (980559739668123353088000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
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
      (254506243465496494080000:ℤ))
    else
      (if j.val < 37 then
      (8144199790895887810560000:ℤ)
    else
      (if j.val < 38 then
      (195460794981501307453440000:ℤ)
    else
      (4169830292938694559006720000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (83396605858773891180134400000:ℤ)
    else
      (1601214832488458710658580480000:ℤ))
    else
      (if j.val < 42 then
      (29889343539784562598960168960000:ℤ)
    else
      (546547996156060573238128803840000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (9837863930809090318286318469120000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (45394440501047804447170756608000000:ℤ))
    else
      (if j.val < 51 then
      (1452622096033529742309464211456000000:ℤ)
    else
      (if j.val < 52 then
      (34862930304804713815427141074944000000:ℤ)
    else
      (743742513169167228062445676265472000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (14874850263383344561248913525309440000000:ℤ)
    else
      (285597125056960215575979139685941248000000:ℤ))
    else
      (if j.val < 56 then
      (5331146334396590690751610607470903296000000:ℤ)
    else
      (if j.val < 57 then
      (97483818686109086916600879679467945984000000:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 62 then
      (8096678495364822111579008610096434380800000000:ℤ)
    else
      (259093711851674307570528275523085900185600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (6218249084440183381692678612554061604454400000000:ℤ)
    else
      (132655980468057245476110477067819980895027200000000:ℤ))
    else
      (if j.val < 66 then
      (2653119609361144909522209541356399617900544000000000:ℤ)
    else
      (if j.val < 67 then
      (50939896499733982262826423194042872663690444800000000:ℤ)
    else
      (950878067995034335572759899622133623055554969600000000:ℤ)))))
    else
      (if j.val < 73 then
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
      (1444146065767458397151129097551115440015624110080000000000:ℤ)
    else
      (46212674104558668708836131121635694080499971522560000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1109104178509408049012067146919256657931999316541440000000000:ℤ)
    else
      (23660889141534038378924099134277475369215985419550720000000000:ℤ))
    else
      (if j.val < 76 then
      (473217782830680767578481982685549507384319708391014400000000000:ℤ)
    else
      (if j.val < 77 then
      (9085781430349070737506854067562550541778938401107476480000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow24 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 3 then
      (256:ℤ)
    else
      (6144:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (131072:ℤ)
    else
      (2621440:ℤ))
    else
      (if j.val < 7 then
      (50331648:ℤ)
    else
      (if j.val < 8 then
      (939524096:ℤ)
    else
      (17179869184:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (309237645312:ℤ)
    else
      (5497558138880:ℤ))
    else
      (if j.val < 12 then
      (96757023244288:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (32:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1024:ℤ)
    else
      (24576:ℤ))
    else
      (if j.val < 17 then
      (524288:ℤ)
    else
      (if j.val < 18 then
      (10485760:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-713451110400:ℤ)
    else
      (-22830435532800:ℤ))
    else
      (if j.val < 22 then
      (-547930452787200:ℤ)
    else
      (if j.val < 23 then
      (-11689182992793600:ℤ)
    else
      (-233783659855872000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-4488646269232742400:ℤ)
    else
      (-83788063692344524800:ℤ))
    else
      (if j.val < 27 then
      (-1532124593231442739200:ℤ)
    else
      (if j.val < 28 then
      (-27578242678165969305600:ℤ)
    else
      (-490279869834061676544000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (-2853804441600:ℤ))
    else
      (if j.val < 32 then
      (-91321742131200:ℤ)
    else
      (if j.val < 33 then
      (-2191721811148800:ℤ)
    else
      (-46756731971174400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (63626560866374123520000:ℤ))
    else
      (if j.val < 37 then
      (2036049947723971952640000:ℤ)
    else
      (if j.val < 38 then
      (48865198745375326863360000:ℤ)
    else
      (1042457573234673639751680000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (20849151464693472795033600000:ℤ)
    else
      (400303708122114677664645120000:ℤ))
    else
      (if j.val < 42 then
      (7472335884946140649740042240000:ℤ)
    else
      (136636999039015143309532200960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2459465982702272579571579617280000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (254506243465496494080000:ℤ)
    else
      (if j.val < 47 then
      (8144199790895887810560000:ℤ)
    else
      (195460794981501307453440000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (-5674305062630975555896344576000000:ℤ))
    else
      (if j.val < 51 then
      (-181577762004191217788683026432000000:ℤ)
    else
      (if j.val < 52 then
      (-4357866288100589226928392634368000000:ℤ)
    else
      (-92967814146145903507805709533184000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1859356282922918070156114190663680000000:ℤ)
    else
      (-35699640632120026946997392460742656000000:ℤ))
    else
      (if j.val < 56 then
      (-666393291799573836343951325933862912000000:ℤ)
    else
      (if j.val < 57 then
      (-12185477335763635864575109959933493248000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-22697220250523902223585378304000000:ℤ)
    else
      (-726311048016764871154732105728000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (506042405960301381973688038131027148800000000:ℤ)
    else
      (16193356990729644223158017220192868761600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (388640567777511461355792413284628850278400000000:ℤ)
    else
      (8290998779253577842256904816738748805939200000000:ℤ))
    else
      (if j.val < 66 then
      (165819975585071556845138096334774976118784000000000:ℤ)
    else
      (if j.val < 67 then
      (3183743531233373891426651449627679541480652800000000:ℤ)
    else
      (59429879249689645973297493726383351440972185600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (2024169623841205527894752152524108595200000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (-45129564555233074910972784298472357500488253440000000000:ℤ)
    else
      (-1444146065767458397151129097551115440015624110080000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-34659505578419001531627098341226770560374978641920000000000:ℤ)
    else
      (-739402785672938699341378097946171105287999544360960000000000:ℤ))
    else
      (if j.val < 76 then
      (-14788055713458773986827561958923422105759990887219200000000000:ℤ)
    else
      (if j.val < 77 then
      (-283930669698408460547089189611329704430591825034608640000000000:ℤ)
    else
      (0:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK15L3D6
