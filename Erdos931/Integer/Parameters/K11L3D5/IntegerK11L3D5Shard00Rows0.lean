module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 11+3, integer slope 5: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK11L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 54→Col 5 := fun i =>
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
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩))
    else
      (if i.val < 11 then
      (if i.val < 10 then
      ⟨0,0,1,by decide⟩
    else
      ⟨2,0,1,by decide⟩)
    else
      (if i.val < 12 then
      ⟨4,0,1,by decide⟩
    else
      ⟨6,0,1,by decide⟩))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      ⟨8,0,1,by decide⟩
    else
      (if i.val < 15 then
      ⟨10,0,1,by decide⟩
    else
      ⟨12,0,1,by decide⟩))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      ⟨0,2,1,by decide⟩
    else
      ⟨2,2,1,by decide⟩)
    else
      (if i.val < 19 then
      ⟨0,0,2,by decide⟩
    else
      ⟨2,0,2,by decide⟩)))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      ⟨4,0,2,by decide⟩
    else
      (if i.val < 22 then
      ⟨6,0,2,by decide⟩
    else
      ⟨8,0,2,by decide⟩))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      ⟨10,0,2,by decide⟩
    else
      ⟨12,0,2,by decide⟩)
    else
      (if i.val < 26 then
      ⟨0,2,2,by decide⟩
    else
      ⟨2,2,2,by decide⟩)))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      ⟨0,0,3,by decide⟩
    else
      (if i.val < 29 then
      ⟨2,0,3,by decide⟩
    else
      ⟨4,0,3,by decide⟩))
    else
      (if i.val < 31 then
      ⟨6,0,3,by decide⟩
    else
      (if i.val < 32 then
      ⟨8,0,3,by decide⟩
    else
      ⟨10,0,3,by decide⟩)))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      ⟨12,0,3,by decide⟩
    else
      (if i.val < 35 then
      ⟨0,2,3,by decide⟩
    else
      ⟨2,2,3,by decide⟩))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      ⟨0,0,4,by decide⟩
    else
      ⟨2,0,4,by decide⟩)
    else
      (if i.val < 39 then
      ⟨4,0,4,by decide⟩
    else
      ⟨6,0,4,by decide⟩))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      ⟨8,0,4,by decide⟩
    else
      (if i.val < 42 then
      ⟨10,0,4,by decide⟩
    else
      ⟨12,0,4,by decide⟩))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      ⟨0,2,4,by decide⟩
    else
      ⟨2,2,4,by decide⟩)
    else
      (if i.val < 46 then
      ⟨0,0,5,by decide⟩
    else
      ⟨2,0,5,by decide⟩)))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      ⟨4,0,5,by decide⟩
    else
      (if i.val < 49 then
      ⟨6,0,5,by decide⟩
    else
      ⟨8,0,5,by decide⟩))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      ⟨10,0,5,by decide⟩
    else
      ⟨12,0,5,by decide⟩)
    else
      (if i.val < 53 then
      ⟨0,2,5,by decide⟩
    else
      ⟨2,2,5,by decide⟩))))))
def rowRow0 (j : Fin 54) : ℤ :=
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
      (3686400:ℤ)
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
      (13589544960000:ℤ)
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
      (50096498540544000000:ℤ)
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
      (184675732219861401600000000:ℤ)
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
      (0:ℤ))
    else
      (if j.val < 46 then
      (680788619255297070858240000000000:ℤ)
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
def rowRow1 (j : Fin 54) : ℤ :=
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
      (1:ℤ)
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
      (7372800:ℤ)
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
      (40768634880000:ℤ)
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
      (200385994162176000000:ℤ)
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
      (0:ℤ))
    else
      (if j.val < 46 then
      (923378661099307008000000000:ℤ)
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
def rowRow2 (j : Fin 54) : ℤ :=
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
      (7372800:ℤ)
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
      (54358179840000:ℤ)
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
      (400771988324352000000:ℤ)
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
      (2954811715517782425600000000:ℤ)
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
      (0:ℤ))
    else
      (if j.val < 46 then
      (21785235816169506267463680000000000:ℤ)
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
def rowRow3 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-1843200:ℤ)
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
      (-7372800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (3397386240000:ℤ)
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
      (13589544960000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-6262062317568000000:ℤ)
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
      (-25048249270272000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (11542233263741337600000000:ℤ)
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
      (46168933054965350400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-21274644351728033464320000000000:ℤ)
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
      (-85098577406912133857280000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow4 (j : Fin 54) : ℤ :=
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
      (1:ℤ)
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
      (-3686400:ℤ)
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
      (-14745600:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (10192158720000:ℤ)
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
      (40768634880000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-25048249270272000000:ℤ)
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
      (-100192997081088000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (57711166318706688000000000:ℤ)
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
      (230844665274826752000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow5 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-3686400:ℤ)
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
      (-14745600:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (13589544960000:ℤ)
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
      (54358179840000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-50096498540544000000:ℤ)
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
      (-200385994162176000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (184675732219861401600000000:ℤ)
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
      (738702928879445606400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-680788619255297070858240000000000:ℤ)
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
      (-2723154477021188283432960000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow6 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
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
      (-7372800:ℤ)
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
      (13589544960000:ℤ)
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
      (-25048249270272000000:ℤ)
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
      (46168933054965350400000000:ℤ)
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
      (-85098577406912133857280000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow7 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-4423680:ℤ)
    else
      (-17694720:ℤ))
    else
      (if j.val < 12 then
      (-70778880:ℤ)
    else
      (-283115520:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-1132462080:ℤ)
    else
      (if j.val < 15 then
      (-4529848320:ℤ)
    else
      (-18119393280:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (19568944742400:ℤ)
    else
      (78275778969600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (313103115878400:ℤ)
    else
      (if j.val < 22 then
      (1252412463513600:ℤ)
    else
      (5009649854054400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (20038599416217600:ℤ)
    else
      (80154397664870400:ℤ))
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
      (-86566749478060032000:ℤ)
    else
      (if j.val < 29 then
      (-346266997912240128000:ℤ)
    else
      (-1385067991648960512000:ℤ)))
    else
      (if j.val < 31 then
      (-5540271966595842048000:ℤ)
    else
      (if j.val < 32 then
      (-22161087866383368192000:ℤ)
    else
      (-88644351465533472768000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-354577405862133891072000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (382943598331104602357760000:ℤ)
    else
      (1531774393324418409431040000:ℤ))
    else
      (if j.val < 39 then
      (6127097573297673637724160000:ℤ)
    else
      (24508390293190694550896640000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (98033561172762778203586560000:ℤ)
    else
      (if j.val < 42 then
      (392134244691051112814346240000:ℤ)
    else
      (1568536978764204451257384960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-1694019937065340807357975756800000:ℤ)
    else
      (-6776079748261363229431903027200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-27104318993045452917727612108800000:ℤ)
    else
      (if j.val < 49 then
      (-108417275972181811670910448435200000:ℤ)
    else
      (-433669103888727246683641793740800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-1734676415554908986734567174963200000:ℤ)
    else
      (-6938705662219635946938268699852800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow8 (j : Fin 54) : ℤ :=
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
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 12 then
      (16:ℤ)
    else
      (64:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (256:ℤ)
    else
      (if j.val < 15 then
      (1024:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (-8847360:ℤ)
    else
      (-35389440:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (-141557760:ℤ)
    else
      (if j.val < 22 then
      (-566231040:ℤ)
    else
      (-2264924160:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-9059696640:ℤ)
    else
      (-36238786560:ℤ))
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
      (58706834227200:ℤ)
    else
      (if j.val < 29 then
      (234827336908800:ℤ)
    else
      (939309347635200:ℤ)))
    else
      (if j.val < 31 then
      (3757237390540800:ℤ)
    else
      (if j.val < 32 then
      (15028949562163200:ℤ)
    else
      (60115798248652800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (240463192994611200:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-346266997912240128000:ℤ)
    else
      (-1385067991648960512000:ℤ))
    else
      (if j.val < 39 then
      (-5540271966595842048000:ℤ)
    else
      (-22161087866383368192000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-88644351465533472768000:ℤ)
    else
      (if j.val < 42 then
      (-354577405862133891072000:ℤ)
    else
      (-1418309623448535564288000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (1914717991655523011788800000:ℤ)
    else
      (7658871966622092047155200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (30635487866488368188620800000:ℤ)
    else
      (if j.val < 49 then
      (122541951465953472754483200000:ℤ)
    else
      (490167805863813891017932800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (1960671223455255564071731200000:ℤ)
    else
      (7842684893821022256286924800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow9 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-8847360:ℤ)
    else
      (-35389440:ℤ))
    else
      (if j.val < 12 then
      (-141557760:ℤ)
    else
      (-566231040:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-2264924160:ℤ)
    else
      (if j.val < 15 then
      (-9059696640:ℤ)
    else
      (-36238786560:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (78275778969600:ℤ)
    else
      (313103115878400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (1252412463513600:ℤ)
    else
      (if j.val < 22 then
      (5009649854054400:ℤ)
    else
      (20038599416217600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (80154397664870400:ℤ)
    else
      (320617590659481600:ℤ))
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
      (-692533995824480256000:ℤ)
    else
      (if j.val < 29 then
      (-2770135983297921024000:ℤ)
    else
      (-11080543933191684096000:ℤ)))
    else
      (if j.val < 31 then
      (-44322175732766736384000:ℤ)
    else
      (if j.val < 32 then
      (-177288702931066945536000:ℤ)
    else
      (-709154811724267782144000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-2836619246897071128576000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (6127097573297673637724160000:ℤ)
    else
      (24508390293190694550896640000:ℤ))
    else
      (if j.val < 39 then
      (98033561172762778203586560000:ℤ)
    else
      (392134244691051112814346240000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (1568536978764204451257384960000:ℤ)
    else
      (if j.val < 42 then
      (6274147915056817805029539840000:ℤ)
    else
      (25096591660227271220118159360000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-54208637986090905835455224217600000:ℤ)
    else
      (-216834551944363623341820896870400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-867338207777454493367283587481600000:ℤ)
    else
      (if j.val < 49 then
      (-3469352831109817973469134349926400000:ℤ)
    else
      (-13877411324439271893876537399705600000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-55509645297757087575506149598822400000:ℤ)
    else
      (-222038581191028350302024598395289600000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow10 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (2211840:ℤ)
    else
      (8847360:ℤ))
    else
      (if j.val < 12 then
      (35389440:ℤ)
    else
      (141557760:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (566231040:ℤ)
    else
      (if j.val < 15 then
      (2264924160:ℤ)
    else
      (9059696640:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (8847360:ℤ)
    else
      (35389440:ℤ))
    else
      (if j.val < 19 then
      (4892236185600:ℤ)
    else
      (19568944742400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (78275778969600:ℤ)
    else
      (if j.val < 22 then
      (313103115878400:ℤ)
    else
      (1252412463513600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (5009649854054400:ℤ)
    else
      (20038599416217600:ℤ))
    else
      (if j.val < 26 then
      (19568944742400:ℤ)
    else
      (78275778969600:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (10820843684757504000:ℤ)
    else
      (if j.val < 29 then
      (43283374739030016000:ℤ)
    else
      (173133498956120064000:ℤ)))
    else
      (if j.val < 31 then
      (692533995824480256000:ℤ)
    else
      (if j.val < 32 then
      (2770135983297921024000:ℤ)
    else
      (11080543933191684096000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (44322175732766736384000:ℤ)
    else
      (if j.val < 35 then
      (43283374739030016000:ℤ)
    else
      (173133498956120064000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (23933974895694037647360000:ℤ)
    else
      (95735899582776150589440000:ℤ))
    else
      (if j.val < 39 then
      (382943598331104602357760000:ℤ)
    else
      (1531774393324418409431040000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (6127097573297673637724160000:ℤ)
    else
      (if j.val < 42 then
      (24508390293190694550896640000:ℤ)
    else
      (98033561172762778203586560000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (95735899582776150589440000:ℤ)
    else
      (382943598331104602357760000:ℤ))
    else
      (if j.val < 46 then
      (52938123033291900229936742400000:ℤ)
    else
      (211752492133167600919746969600000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (847009968532670403678987878400000:ℤ)
    else
      (if j.val < 49 then
      (3388039874130681614715951513600000:ℤ)
    else
      (13552159496522726458863806054400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (54208637986090905835455224217600000:ℤ)
    else
      (216834551944363623341820896870400000:ℤ))
    else
      (if j.val < 53 then
      (211752492133167600919746969600000:ℤ)
    else
      (847009968532670403678987878400000:ℤ)))))))
def rowRow11 (j : Fin 54) : ℤ :=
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
      (1:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 12 then
      (16:ℤ)
    else
      (64:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (256:ℤ)
    else
      (if j.val < 15 then
      (1024:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 19 then
      (4423680:ℤ)
    else
      (17694720:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (70778880:ℤ)
    else
      (if j.val < 22 then
      (283115520:ℤ)
    else
      (1132462080:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (4529848320:ℤ)
    else
      (18119393280:ℤ))
    else
      (if j.val < 26 then
      (17694720:ℤ)
    else
      (70778880:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (14676708556800:ℤ)
    else
      (if j.val < 29 then
      (58706834227200:ℤ)
    else
      (234827336908800:ℤ)))
    else
      (if j.val < 31 then
      (939309347635200:ℤ)
    else
      (if j.val < 32 then
      (3757237390540800:ℤ)
    else
      (15028949562163200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (60115798248652800:ℤ)
    else
      (if j.val < 35 then
      (58706834227200:ℤ)
    else
      (234827336908800:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (43283374739030016000:ℤ)
    else
      (173133498956120064000:ℤ))
    else
      (if j.val < 39 then
      (692533995824480256000:ℤ)
    else
      (2770135983297921024000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (11080543933191684096000:ℤ)
    else
      (if j.val < 42 then
      (44322175732766736384000:ℤ)
    else
      (177288702931066945536000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (173133498956120064000:ℤ)
    else
      (692533995824480256000:ℤ))
    else
      (if j.val < 46 then
      (119669874478470188236800000:ℤ)
    else
      (478679497913880752947200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (1914717991655523011788800000:ℤ)
    else
      (if j.val < 49 then
      (7658871966622092047155200000:ℤ)
    else
      (30635487866488368188620800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (122541951465953472754483200000:ℤ)
    else
      (490167805863813891017932800000:ℤ))
    else
      (if j.val < 53 then
      (478679497913880752947200000:ℤ)
    else
      (1914717991655523011788800000:ℤ)))))))
def rowRow12 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (4423680:ℤ)
    else
      (17694720:ℤ))
    else
      (if j.val < 12 then
      (70778880:ℤ)
    else
      (283115520:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (1132462080:ℤ)
    else
      (if j.val < 15 then
      (4529848320:ℤ)
    else
      (18119393280:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (17694720:ℤ)
    else
      (70778880:ℤ))
    else
      (if j.val < 19 then
      (19568944742400:ℤ)
    else
      (78275778969600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (313103115878400:ℤ)
    else
      (if j.val < 22 then
      (1252412463513600:ℤ)
    else
      (5009649854054400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (20038599416217600:ℤ)
    else
      (80154397664870400:ℤ))
    else
      (if j.val < 26 then
      (78275778969600:ℤ)
    else
      (313103115878400:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (86566749478060032000:ℤ)
    else
      (if j.val < 29 then
      (346266997912240128000:ℤ)
    else
      (1385067991648960512000:ℤ)))
    else
      (if j.val < 31 then
      (5540271966595842048000:ℤ)
    else
      (if j.val < 32 then
      (22161087866383368192000:ℤ)
    else
      (88644351465533472768000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (354577405862133891072000:ℤ)
    else
      (if j.val < 35 then
      (346266997912240128000:ℤ)
    else
      (1385067991648960512000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (382943598331104602357760000:ℤ)
    else
      (1531774393324418409431040000:ℤ))
    else
      (if j.val < 39 then
      (6127097573297673637724160000:ℤ)
    else
      (24508390293190694550896640000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (98033561172762778203586560000:ℤ)
    else
      (if j.val < 42 then
      (392134244691051112814346240000:ℤ)
    else
      (1568536978764204451257384960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1531774393324418409431040000:ℤ)
    else
      (6127097573297673637724160000:ℤ))
    else
      (if j.val < 46 then
      (1694019937065340807357975756800000:ℤ)
    else
      (6776079748261363229431903027200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (27104318993045452917727612108800000:ℤ)
    else
      (if j.val < 49 then
      (108417275972181811670910448435200000:ℤ)
    else
      (433669103888727246683641793740800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (1734676415554908986734567174963200000:ℤ)
    else
      (6938705662219635946938268699852800000:ℤ))
    else
      (if j.val < 53 then
      (6776079748261363229431903027200000:ℤ)
    else
      (27104318993045452917727612108800000:ℤ)))))))
def rowRow13 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (16:ℤ)))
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
      (8847360:ℤ)
    else
      (35389440:ℤ))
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
      (19568944742400:ℤ)
    else
      (78275778969600:ℤ))))))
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
      (43283374739030016000:ℤ)
    else
      (173133498956120064000:ℤ)))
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
      (95735899582776150589440000:ℤ)
    else
      (382943598331104602357760000:ℤ))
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
      (211752492133167600919746969600000:ℤ)
    else
      (847009968532670403678987878400000:ℤ)))))))
def rowRow14 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (-17694720:ℤ))
    else
      (if j.val < 12 then
      (-141557760:ℤ)
    else
      (-849346560:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-4529848320:ℤ)
    else
      (if j.val < 15 then
      (-22649241600:ℤ)
    else
      (-108716359680:ℤ)))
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
      (78275778969600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (626206231756800:ℤ)
    else
      (if j.val < 22 then
      (3757237390540800:ℤ)
    else
      (20038599416217600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (100192997081088000:ℤ)
    else
      (480926385989222400:ℤ))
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
      (-346266997912240128000:ℤ)
    else
      (-2770135983297921024000:ℤ)))
    else
      (if j.val < 31 then
      (-16620815899787526144000:ℤ)
    else
      (if j.val < 32 then
      (-88644351465533472768000:ℤ)
    else
      (-443221757327667363840000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-2127464435172803346432000:ℤ)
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
      (1531774393324418409431040000:ℤ))
    else
      (if j.val < 39 then
      (12254195146595347275448320000:ℤ)
    else
      (73525170879572083652689920000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (392134244691051112814346240000:ℤ)
    else
      (if j.val < 42 then
      (1960671223455255564071731200000:ℤ)
    else
      (9411221872585226707544309760000:ℤ)))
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
      (-6776079748261363229431903027200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-54208637986090905835455224217600000:ℤ)
    else
      (if j.val < 49 then
      (-325251827916545435012731345305600000:ℤ)
    else
      (-1734676415554908986734567174963200000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-8673382077774544933672835874816000000:ℤ)
    else
      (-41632233973317815681629612199116800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow15 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (8847360:ℤ))
    else
      (if j.val < 12 then
      (70778880:ℤ)
    else
      (424673280:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (2264924160:ℤ)
    else
      (if j.val < 15 then
      (11324620800:ℤ)
    else
      (54358179840:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (35389440:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (19568944742400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (156551557939200:ℤ)
    else
      (if j.val < 22 then
      (939309347635200:ℤ)
    else
      (5009649854054400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (25048249270272000:ℤ)
    else
      (120231596497305600:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (78275778969600:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (43283374739030016000:ℤ)
    else
      (346266997912240128000:ℤ)))
    else
      (if j.val < 31 then
      (2077601987473440768000:ℤ)
    else
      (if j.val < 32 then
      (11080543933191684096000:ℤ)
    else
      (55402719665958420480000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (265933054396600418304000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (173133498956120064000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (95735899582776150589440000:ℤ))
    else
      (if j.val < 39 then
      (765887196662209204715520000:ℤ)
    else
      (4595323179973255228293120000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (24508390293190694550896640000:ℤ)
    else
      (if j.val < 42 then
      (122541951465953472754483200000:ℤ)
    else
      (588201367036576669221519360000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (382943598331104602357760000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (211752492133167600919746969600000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (1694019937065340807357975756800000:ℤ)
    else
      (if j.val < 49 then
      (10164119622392044844147854540800000:ℤ)
    else
      (54208637986090905835455224217600000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (271043189930454529177276121088000000:ℤ)
    else
      (1301007311666181740050925381222400000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (847009968532670403678987878400000:ℤ)))))))
def rowRow16 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (7741440:ℤ)
    else
      (123863040:ℤ))
    else
      (if j.val < 12 then
      (1981808640:ℤ)
    else
      (31708938240:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (507343011840:ℤ)
    else
      (if j.val < 15 then
      (8117488189440:ℤ)
    else
      (129879811031040:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (59929893273600:ℤ)
    else
      (958878292377600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (15342052678041600:ℤ)
    else
      (if j.val < 22 then
      (245472842848665600:ℤ)
    else
      (3927565485578649600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (62841047769258393600:ℤ)
    else
      (1005456764308134297600:ℤ))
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
      (463943672983977984000:ℤ)
    else
      (if j.val < 29 then
      (7423098767743647744000:ℤ)
    else
      (118769580283898363904000:ℤ)))
    else
      (if j.val < 31 then
      (1900313284542373822464000:ℤ)
    else
      (if j.val < 32 then
      (30405012552677981159424000:ℤ)
    else
      (486480200842847698550784000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (7783683213485563176812544000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (3591592107785086524456960000:ℤ)
    else
      (57465473724561384391311360000:ℤ))
    else
      (if j.val < 39 then
      (919447579592982150260981760000:ℤ)
    else
      (14711161273487714404175708160000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (235378580375803430466811330560000:ℤ)
    else
      (if j.val < 42 then
      (3766057286012854887468981288960000:ℤ)
    else
      (60256916576205678199503700623360000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (27804094806891780223892088422400000:ℤ)
    else
      (444865516910268483582273414758400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (7117848270564295737316374636134400000:ℤ)
    else
      (if j.val < 49 then
      (113885572329028731797061994178150400000:ℤ)
    else
      (1822169157264459708752991906850406400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (29154706516231355340047870509606502400000:ℤ)
    else
      (466475304259701685440765928153704038400000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow17 (j : Fin 54) : ℤ :=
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
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 12 then
      (256:ℤ)
    else
      (4096:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (65536:ℤ)
    else
      (if j.val < 15 then
      (1048576:ℤ)
    else
      (16777216:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (15482880:ℤ)
    else
      (247726080:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (3963617280:ℤ)
    else
      (if j.val < 22 then
      (63417876480:ℤ)
    else
      (1014686023680:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (16234976378880:ℤ)
    else
      (259759622062080:ℤ))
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
      (179789679820800:ℤ)
    else
      (if j.val < 29 then
      (2876634877132800:ℤ)
    else
      (46026158034124800:ℤ)))
    else
      (if j.val < 31 then
      (736418528545996800:ℤ)
    else
      (if j.val < 32 then
      (11782696456735948800:ℤ)
    else
      (188523143307775180800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (3016370292924402892800:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (1855774691935911936000:ℤ)
    else
      (29692395070974590976000:ℤ))
    else
      (if j.val < 39 then
      (475078321135593455616000:ℤ)
    else
      (7601253138169495289856000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (121620050210711924637696000:ℤ)
    else
      (if j.val < 42 then
      (1945920803371390794203136000:ℤ)
    else
      (31134732853942252707250176000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (17957960538925432622284800000:ℤ)
    else
      (287327368622806921956556800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (4597237897964910751304908800000:ℤ)
    else
      (if j.val < 49 then
      (73555806367438572020878540800000:ℤ)
    else
      (1176892901879017152334056652800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (18830286430064274437344906444800000:ℤ)
    else
      (301284582881028390997518503116800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow18 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (15482880:ℤ)
    else
      (247726080:ℤ))
    else
      (if j.val < 12 then
      (3963617280:ℤ)
    else
      (63417876480:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (1014686023680:ℤ)
    else
      (if j.val < 15 then
      (16234976378880:ℤ)
    else
      (259759622062080:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (239719573094400:ℤ)
    else
      (3835513169510400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (61368210712166400:ℤ)
    else
      (if j.val < 22 then
      (981891371394662400:ℤ)
    else
      (15710261942314598400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (251364191077033574400:ℤ)
    else
      (4021827057232537190400:ℤ))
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
      (3711549383871823872000:ℤ)
    else
      (if j.val < 29 then
      (59384790141949181952000:ℤ)
    else
      (950156642271186911232000:ℤ)))
    else
      (if j.val < 31 then
      (15202506276338990579712000:ℤ)
    else
      (if j.val < 32 then
      (243240100421423849275392000:ℤ)
    else
      (3891841606742781588406272000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (62269465707884505414500352000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (57465473724561384391311360000:ℤ)
    else
      (919447579592982150260981760000:ℤ))
    else
      (if j.val < 39 then
      (14711161273487714404175708160000:ℤ)
    else
      (235378580375803430466811330560000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (3766057286012854887468981288960000:ℤ)
    else
      (if j.val < 42 then
      (60256916576205678199503700623360000:ℤ)
    else
      (964110665219290851192059209973760000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (889731033820536967164546829516800000:ℤ)
    else
      (14235696541128591474632749272268800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (227771144658057463594123988356300800000:ℤ)
    else
      (if j.val < 49 then
      (3644338314528919417505983813700812800000:ℤ)
    else
      (58309413032462710680095741019213004800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (932950608519403370881531856307408076800000:ℤ)
    else
      (14927209736310453934104509700918529228800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow19 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (64:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-3870720:ℤ)
    else
      (-61931520:ℤ))
    else
      (if j.val < 12 then
      (-990904320:ℤ)
    else
      (-15854469120:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-253671505920:ℤ)
    else
      (if j.val < 15 then
      (-4058744094720:ℤ)
    else
      (-64939905515520:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (-15482880:ℤ)
    else
      (-247726080:ℤ))
    else
      (if j.val < 19 then
      (14982473318400:ℤ)
    else
      (239719573094400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (3835513169510400:ℤ)
    else
      (if j.val < 22 then
      (61368210712166400:ℤ)
    else
      (981891371394662400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (15710261942314598400:ℤ)
    else
      (251364191077033574400:ℤ))
    else
      (if j.val < 26 then
      (59929893273600:ℤ)
    else
      (958878292377600:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-57992959122997248000:ℤ)
    else
      (if j.val < 29 then
      (-927887345967955968000:ℤ)
    else
      (-14846197535487295488000:ℤ)))
    else
      (if j.val < 31 then
      (-237539160567796727808000:ℤ)
    else
      (if j.val < 32 then
      (-3800626569084747644928000:ℤ)
    else
      (-60810025105355962318848000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-972960401685695397101568000:ℤ)
    else
      (if j.val < 35 then
      (-231971836491988992000:ℤ)
    else
      (-3711549383871823872000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (224474506736567907778560000:ℤ)
    else
      (3591592107785086524456960000:ℤ))
    else
      (if j.val < 39 then
      (57465473724561384391311360000:ℤ)
    else
      (919447579592982150260981760000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (14711161273487714404175708160000:ℤ)
    else
      (if j.val < 42 then
      (235378580375803430466811330560000:ℤ)
    else
      (3766057286012854887468981288960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (897898026946271631114240000:ℤ)
    else
      (14366368431140346097827840000:ℤ))
    else
      (if j.val < 46 then
      (-868877962715368131996627763200000:ℤ)
    else
      (-13902047403445890111946044211200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-222432758455134241791136707379200000:ℤ)
    else
      (if j.val < 49 then
      (-3558924135282147868658187318067200000:ℤ)
    else
      (-56942786164514365898530997089075200000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-911084578632229854376495953425203200000:ℤ)
    else
      (-14577353258115677670023935254803251200000:ℤ))
    else
      (if j.val < 53 then
      (-3475511850861472527986511052800000:ℤ)
    else
      (-55608189613783560447784176844800000:ℤ)))))))
def rowRow20 (j : Fin 54) : ℤ :=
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
      (1:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 12 then
      (256:ℤ)
    else
      (4096:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (65536:ℤ)
    else
      (if j.val < 15 then
      (1048576:ℤ)
    else
      (16777216:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 19 then
      (-7741440:ℤ)
    else
      (-123863040:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (-1981808640:ℤ)
    else
      (if j.val < 22 then
      (-31708938240:ℤ)
    else
      (-507343011840:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-8117488189440:ℤ)
    else
      (-129879811031040:ℤ))
    else
      (if j.val < 26 then
      (-30965760:ℤ)
    else
      (-495452160:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (44947419955200:ℤ)
    else
      (if j.val < 29 then
      (719158719283200:ℤ)
    else
      (11506539508531200:ℤ)))
    else
      (if j.val < 31 then
      (184104632136499200:ℤ)
    else
      (if j.val < 32 then
      (2945674114183987200:ℤ)
    else
      (47130785826943795200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (754092573231100723200:ℤ)
    else
      (if j.val < 35 then
      (179789679820800:ℤ)
    else
      (2876634877132800:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-231971836491988992000:ℤ)
    else
      (-3711549383871823872000:ℤ))
    else
      (if j.val < 39 then
      (-59384790141949181952000:ℤ)
    else
      (-950156642271186911232000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-15202506276338990579712000:ℤ)
    else
      (if j.val < 42 then
      (-243240100421423849275392000:ℤ)
    else
      (-3891841606742781588406272000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-927887345967955968000:ℤ)
    else
      (-14846197535487295488000:ℤ))
    else
      (if j.val < 46 then
      (1122372533682839538892800000:ℤ)
    else
      (17957960538925432622284800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (287327368622806921956556800000:ℤ)
    else
      (if j.val < 49 then
      (4597237897964910751304908800000:ℤ)
    else
      (73555806367438572020878540800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (1176892901879017152334056652800000:ℤ)
    else
      (18830286430064274437344906444800000:ℤ))
    else
      (if j.val < 53 then
      (4489490134731358155571200000:ℤ)
    else
      (71831842155701730489139200000:ℤ)))))))
def rowRow21 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (64:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-7741440:ℤ)
    else
      (-123863040:ℤ))
    else
      (if j.val < 12 then
      (-1981808640:ℤ)
    else
      (-31708938240:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-507343011840:ℤ)
    else
      (if j.val < 15 then
      (-8117488189440:ℤ)
    else
      (-129879811031040:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (-30965760:ℤ)
    else
      (-495452160:ℤ))
    else
      (if j.val < 19 then
      (59929893273600:ℤ)
    else
      (958878292377600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (15342052678041600:ℤ)
    else
      (if j.val < 22 then
      (245472842848665600:ℤ)
    else
      (3927565485578649600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (62841047769258393600:ℤ)
    else
      (1005456764308134297600:ℤ))
    else
      (if j.val < 26 then
      (239719573094400:ℤ)
    else
      (3835513169510400:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-463943672983977984000:ℤ)
    else
      (if j.val < 29 then
      (-7423098767743647744000:ℤ)
    else
      (-118769580283898363904000:ℤ)))
    else
      (if j.val < 31 then
      (-1900313284542373822464000:ℤ)
    else
      (if j.val < 32 then
      (-30405012552677981159424000:ℤ)
    else
      (-486480200842847698550784000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-7783683213485563176812544000:ℤ)
    else
      (if j.val < 35 then
      (-1855774691935911936000:ℤ)
    else
      (-29692395070974590976000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (3591592107785086524456960000:ℤ)
    else
      (57465473724561384391311360000:ℤ))
    else
      (if j.val < 39 then
      (919447579592982150260981760000:ℤ)
    else
      (14711161273487714404175708160000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (235378580375803430466811330560000:ℤ)
    else
      (if j.val < 42 then
      (3766057286012854887468981288960000:ℤ)
    else
      (60256916576205678199503700623360000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (14366368431140346097827840000:ℤ)
    else
      (229861894898245537565245440000:ℤ))
    else
      (if j.val < 46 then
      (-27804094806891780223892088422400000:ℤ)
    else
      (-444865516910268483582273414758400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-7117848270564295737316374636134400000:ℤ)
    else
      (if j.val < 49 then
      (-113885572329028731797061994178150400000:ℤ)
    else
      (-1822169157264459708752991906850406400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-29154706516231355340047870509606502400000:ℤ)
    else
      (-466475304259701685440765928153704038400000:ℤ))
    else
      (if j.val < 53 then
      (-111216379227567120895568353689600000:ℤ)
    else
      (-1779462067641073934329093659033600000:ℤ)))))))
def rowRow22 (j : Fin 54) : ℤ :=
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
      (4:ℤ)
    else
      (64:ℤ)))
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
      (-15482880:ℤ)
    else
      (-247726080:ℤ))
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
      (59929893273600:ℤ)
    else
      (958878292377600:ℤ))))))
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
      (-231971836491988992000:ℤ)
    else
      (-3711549383871823872000:ℤ)))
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
      (897898026946271631114240000:ℤ)
    else
      (14366368431140346097827840000:ℤ))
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
      (-3475511850861472527986511052800000:ℤ)
    else
      (-55608189613783560447784176844800000:ℤ)))))))
def rowRow23 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (61931520:ℤ))
    else
      (if j.val < 12 then
      (1981808640:ℤ)
    else
      (47563407360:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (1014686023680:ℤ)
    else
      (if j.val < 15 then
      (20293720473600:ℤ)
    else
      (389639433093120:ℤ)))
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
      (479439146188800:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (15342052678041600:ℤ)
    else
      (if j.val < 22 then
      (368209264272998400:ℤ)
    else
      (7855130971157299200:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (157102619423145984000:ℤ)
    else
      (3016370292924402892800:ℤ))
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
      (3711549383871823872000:ℤ)
    else
      (118769580283898363904000:ℤ)))
    else
      (if j.val < 31 then
      (2850469926813560733696000:ℤ)
    else
      (if j.val < 32 then
      (60810025105355962318848000:ℤ)
    else
      (1216200502107119246376960000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (23351049640456689530437632000:ℤ)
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
      (28732736862280692195655680000:ℤ))
    else
      (if j.val < 39 then
      (919447579592982150260981760000:ℤ)
    else
      (22066741910231571606263562240000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (470757160751606860933622661120000:ℤ)
    else
      (if j.val < 42 then
      (9415143215032137218672453222400000:ℤ)
    else
      (180770749728617034598511101870080000:ℤ)))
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
      (222432758455134241791136707379200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (7117848270564295737316374636134400000:ℤ)
    else
      (if j.val < 49 then
      (170828358493543097695592991267225600000:ℤ)
    else
      (3644338314528919417505983813700812800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (72886766290578388350119676274016256000000:ℤ)
    else
      (1399425912779105056322297784461112115200000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow24 (j : Fin 54) : ℤ :=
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
      (0:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (-30965760:ℤ))
    else
      (if j.val < 12 then
      (-990904320:ℤ)
    else
      (-23781703680:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-507343011840:ℤ)
    else
      (if j.val < 15 then
      (-10146860236800:ℤ)
    else
      (-194819716546560:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (-123863040:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (119859786547200:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (3835513169510400:ℤ)
    else
      (if j.val < 22 then
      (92052316068249600:ℤ)
    else
      (1963782742789324800:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (39275654855786496000:ℤ)
    else
      (754092573231100723200:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (479439146188800:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-463943672983977984000:ℤ)
    else
      (-14846197535487295488000:ℤ)))
    else
      (if j.val < 31 then
      (-356308740851695091712000:ℤ)
    else
      (if j.val < 32 then
      (-7601253138169495289856000:ℤ)
    else
      (-152025062763389905797120000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-2918881205057086191304704000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (-1855774691935911936000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (1795796053892543262228480000:ℤ))
    else
      (if j.val < 39 then
      (57465473724561384391311360000:ℤ)
    else
      (1379171369389473225391472640000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (29422322546975428808351416320000:ℤ)
    else
      (if j.val < 42 then
      (588446450939508576167028326400000:ℤ)
    else
      (11298171858038564662406943866880000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (7183184215570173048913920000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (-6951023701722945055973022105600000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-222432758455134241791136707379200000:ℤ)
    else
      (if j.val < 49 then
      (-5338386202923221802987280977100800000:ℤ)
    else
      (-113885572329028731797061994178150400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-2277711446580574635941239883563008000000:ℤ)
    else
      (-43732059774347033010071805764409753600000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (-27804094806891780223892088422400000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK11L3D5
