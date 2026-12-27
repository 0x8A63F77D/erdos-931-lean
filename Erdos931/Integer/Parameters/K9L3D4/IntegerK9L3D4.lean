module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 9+3, integer slope 4: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK9L3D4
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
      ⟨0,2,0,by decide⟩
    else
      (if i.val < 8 then
      ⟨2,2,0,by decide⟩
    else
      ⟨0,0,1,by decide⟩))
    else
      (if i.val < 10 then
      ⟨2,0,1,by decide⟩
    else
      (if i.val < 11 then
      ⟨4,0,1,by decide⟩
    else
      ⟨6,0,1,by decide⟩))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      ⟨8,0,1,by decide⟩
    else
      (if i.val < 14 then
      ⟨10,0,1,by decide⟩
    else
      ⟨0,2,1,by decide⟩))
    else
      (if i.val < 16 then
      ⟨2,2,1,by decide⟩
    else
      (if i.val < 17 then
      ⟨0,0,2,by decide⟩
    else
      ⟨2,0,2,by decide⟩)))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      ⟨4,0,2,by decide⟩
    else
      (if i.val < 20 then
      ⟨6,0,2,by decide⟩
    else
      ⟨8,0,2,by decide⟩))
    else
      (if i.val < 22 then
      ⟨10,0,2,by decide⟩
    else
      (if i.val < 23 then
      ⟨0,2,2,by decide⟩
    else
      ⟨2,2,2,by decide⟩)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      ⟨0,0,3,by decide⟩
    else
      (if i.val < 26 then
      ⟨2,0,3,by decide⟩
    else
      ⟨4,0,3,by decide⟩))
    else
      (if i.val < 28 then
      ⟨6,0,3,by decide⟩
    else
      (if i.val < 29 then
      ⟨8,0,3,by decide⟩
    else
      ⟨10,0,3,by decide⟩)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      ⟨0,2,3,by decide⟩
    else
      (if i.val < 32 then
      ⟨2,2,3,by decide⟩
    else
      ⟨0,0,4,by decide⟩))
    else
      (if i.val < 34 then
      ⟨2,0,4,by decide⟩
    else
      (if i.val < 35 then
      ⟨4,0,4,by decide⟩
    else
      ⟨6,0,4,by decide⟩))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      ⟨8,0,4,by decide⟩
    else
      (if i.val < 38 then
      ⟨10,0,4,by decide⟩
    else
      ⟨0,2,4,by decide⟩))
    else
      (if i.val < 40 then
      ⟨2,2,4,by decide⟩
    else
      (if i.val < 41 then
      ⟨0,0,5,by decide⟩
    else
      ⟨2,0,5,by decide⟩)))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      ⟨4,0,5,by decide⟩
    else
      (if i.val < 44 then
      ⟨6,0,5,by decide⟩
    else
      ⟨8,0,5,by decide⟩))
    else
      (if i.val < 46 then
      ⟨10,0,5,by decide⟩
    else
      (if i.val < 47 then
      ⟨0,2,5,by decide⟩
    else
      ⟨2,2,5,by decide⟩))))))
def rowRow0 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (-36864:ℤ)))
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
      (1358954496:ℤ)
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
      (-50096498540544:ℤ)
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
      (1846757322198614016:ℤ)))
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
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (-68078861925529707085824:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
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
      (1:ℤ)))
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
      (-73728:ℤ)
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
      (4076863488:ℤ)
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
      (-200385994162176:ℤ)))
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
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (9233786610993070080:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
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
      (-73728:ℤ)))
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
      (5435817984:ℤ)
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
      (-400771988324352:ℤ)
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
      (29548117155177824256:ℤ)))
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
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (-2178523581616950626746368:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (18432:ℤ)))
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
      (73728:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (339738624:ℤ)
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
      (1358954496:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (6262062317568:ℤ)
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
      (25048249270272:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (115422332637413376:ℤ)))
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
      (461689330549653504:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (2127464435172803346432:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (8509857740691213385728:ℤ)
    else
      (0:ℤ)))))))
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
      (1:ℤ)))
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
      (4:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (36864:ℤ)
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
      (147456:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1019215872:ℤ)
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
      (4076863488:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (25048249270272:ℤ)))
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
      (100192997081088:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (577111663187066880:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (2308446652748267520:ℤ)
    else
      (0:ℤ)))))))
def rowRow5 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (36864:ℤ)))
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
      (147456:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (1358954496:ℤ)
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
      (5435817984:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (50096498540544:ℤ)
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
      (200385994162176:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (1846757322198614016:ℤ)))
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
      (7387029288794456064:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (68078861925529707085824:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (272315447702118828343296:ℤ)
    else
      (0:ℤ)))))))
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
      (4:ℤ)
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
      (73728:ℤ)))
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
      (1358954496:ℤ)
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
      (25048249270272:ℤ)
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
      (461689330549653504:ℤ)))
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (8509857740691213385728:ℤ)
    else
      (0:ℤ)))))))
def rowRow7 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (46080:ℤ)))
    else
      (if j.val < 10 then
      (184320:ℤ)
    else
      (if j.val < 11 then
      (737280:ℤ)
    else
      (2949120:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (11796480:ℤ)
    else
      (if j.val < 14 then
      (47185920:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (2123366400:ℤ)
    else
      (8493465600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (33973862400:ℤ)
    else
      (if j.val < 20 then
      (135895449600:ℤ)
    else
      (543581798400:ℤ)))
    else
      (if j.val < 22 then
      (2174327193600:ℤ)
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
      (97844723712000:ℤ)
    else
      (if j.val < 26 then
      (391378894848000:ℤ)
    else
      (1565515579392000:ℤ)))
    else
      (if j.val < 28 then
      (6262062317568000:ℤ)
    else
      (if j.val < 29 then
      (25048249270272000:ℤ)
    else
      (100192997081088000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (4508684868648960000:ℤ)))
    else
      (if j.val < 34 then
      (18034739474595840000:ℤ)
    else
      (if j.val < 35 then
      (72138957898383360000:ℤ)
    else
      (288555831593533440000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1154223326374133760000:ℤ)
    else
      (if j.val < 38 then
      (4616893305496535040000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (207760198747344076800000:ℤ)
    else
      (831040794989376307200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (3324163179957505228800000:ℤ)
    else
      (if j.val < 44 then
      (13296652719830020915200000:ℤ)
    else
      (53186610879320083660800000:ℤ)))
    else
      (if j.val < 46 then
      (212746443517280334643200000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow8 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (if j.val < 11 then
      (16:ℤ)
    else
      (64:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (256:ℤ)
    else
      (if j.val < 14 then
      (1024:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (92160:ℤ)
    else
      (368640:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1474560:ℤ)
    else
      (if j.val < 20 then
      (5898240:ℤ)
    else
      (23592960:ℤ)))
    else
      (if j.val < 22 then
      (94371840:ℤ)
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
      (6370099200:ℤ)
    else
      (if j.val < 26 then
      (25480396800:ℤ)
    else
      (101921587200:ℤ)))
    else
      (if j.val < 28 then
      (407686348800:ℤ)
    else
      (if j.val < 29 then
      (1630745395200:ℤ)
    else
      (6522981580800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (391378894848000:ℤ)))
    else
      (if j.val < 34 then
      (1565515579392000:ℤ)
    else
      (if j.val < 35 then
      (6262062317568000:ℤ)
    else
      (25048249270272000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (100192997081088000:ℤ)
    else
      (if j.val < 38 then
      (400771988324352000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (22543424343244800000:ℤ)
    else
      (90173697372979200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (360694789491916800000:ℤ)
    else
      (if j.val < 44 then
      (1442779157967667200000:ℤ)
    else
      (5771116631870668800000:ℤ)))
    else
      (if j.val < 46 then
      (23084466527482675200000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow9 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (92160:ℤ)))
    else
      (if j.val < 10 then
      (368640:ℤ)
    else
      (if j.val < 11 then
      (1474560:ℤ)
    else
      (5898240:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (23592960:ℤ)
    else
      (if j.val < 14 then
      (94371840:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (8493465600:ℤ)
    else
      (33973862400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (135895449600:ℤ)
    else
      (if j.val < 20 then
      (543581798400:ℤ)
    else
      (2174327193600:ℤ)))
    else
      (if j.val < 22 then
      (8697308774400:ℤ)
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
      (782757789696000:ℤ)
    else
      (if j.val < 26 then
      (3131031158784000:ℤ)
    else
      (12524124635136000:ℤ)))
    else
      (if j.val < 28 then
      (50096498540544000:ℤ)
    else
      (if j.val < 29 then
      (200385994162176000:ℤ)
    else
      (801543976648704000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (72138957898383360000:ℤ)))
    else
      (if j.val < 34 then
      (288555831593533440000:ℤ)
    else
      (if j.val < 35 then
      (1154223326374133760000:ℤ)
    else
      (4616893305496535040000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (18467573221986140160000:ℤ)
    else
      (if j.val < 38 then
      (73870292887944560640000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (6648326359915010457600000:ℤ)
    else
      (26593305439660041830400000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (106373221758640167321600000:ℤ)
    else
      (if j.val < 44 then
      (425492887034560669286400000:ℤ)
    else
      (1701971548138242677145600000:ℤ)))
    else
      (if j.val < 46 then
      (6807886192552970708582400000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow10 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (16:ℤ)
    else
      (-23040:ℤ)))
    else
      (if j.val < 10 then
      (-92160:ℤ)
    else
      (if j.val < 11 then
      (-368640:ℤ)
    else
      (-1474560:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-5898240:ℤ)
    else
      (if j.val < 14 then
      (-23592960:ℤ)
    else
      (-92160:ℤ)))
    else
      (if j.val < 16 then
      (-368640:ℤ)
    else
      (if j.val < 17 then
      (530841600:ℤ)
    else
      (2123366400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (8493465600:ℤ)
    else
      (if j.val < 20 then
      (33973862400:ℤ)
    else
      (135895449600:ℤ)))
    else
      (if j.val < 22 then
      (543581798400:ℤ)
    else
      (if j.val < 23 then
      (2123366400:ℤ)
    else
      (8493465600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-12230590464000:ℤ)
    else
      (if j.val < 26 then
      (-48922361856000:ℤ)
    else
      (-195689447424000:ℤ)))
    else
      (if j.val < 28 then
      (-782757789696000:ℤ)
    else
      (if j.val < 29 then
      (-3131031158784000:ℤ)
    else
      (-12524124635136000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-48922361856000:ℤ)
    else
      (if j.val < 32 then
      (-195689447424000:ℤ)
    else
      (281792804290560000:ℤ)))
    else
      (if j.val < 34 then
      (1127171217162240000:ℤ)
    else
      (if j.val < 35 then
      (4508684868648960000:ℤ)
    else
      (18034739474595840000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (72138957898383360000:ℤ)
    else
      (if j.val < 38 then
      (288555831593533440000:ℤ)
    else
      (1127171217162240000:ℤ)))
    else
      (if j.val < 40 then
      (4508684868648960000:ℤ)
    else
      (if j.val < 41 then
      (-6492506210854502400000:ℤ)
    else
      (-25970024843418009600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-103880099373672038400000:ℤ)
    else
      (if j.val < 44 then
      (-415520397494688153600000:ℤ)
    else
      (-1662081589978752614400000:ℤ)))
    else
      (if j.val < 46 then
      (-6648326359915010457600000:ℤ)
    else
      (if j.val < 47 then
      (-25970024843418009600000:ℤ)
    else
      (-103880099373672038400000:ℤ)))))))
def rowRow11 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (if j.val < 11 then
      (16:ℤ)
    else
      (64:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (256:ℤ)
    else
      (if j.val < 14 then
      (1024:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 16 then
      (16:ℤ)
    else
      (if j.val < 17 then
      (-46080:ℤ)
    else
      (-184320:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-737280:ℤ)
    else
      (if j.val < 20 then
      (-2949120:ℤ)
    else
      (-11796480:ℤ)))
    else
      (if j.val < 22 then
      (-47185920:ℤ)
    else
      (if j.val < 23 then
      (-184320:ℤ)
    else
      (-737280:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (1592524800:ℤ)
    else
      (if j.val < 26 then
      (6370099200:ℤ)
    else
      (25480396800:ℤ)))
    else
      (if j.val < 28 then
      (101921587200:ℤ)
    else
      (if j.val < 29 then
      (407686348800:ℤ)
    else
      (1630745395200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (6370099200:ℤ)
    else
      (if j.val < 32 then
      (25480396800:ℤ)
    else
      (-48922361856000:ℤ)))
    else
      (if j.val < 34 then
      (-195689447424000:ℤ)
    else
      (if j.val < 35 then
      (-782757789696000:ℤ)
    else
      (-3131031158784000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-12524124635136000:ℤ)
    else
      (if j.val < 38 then
      (-50096498540544000:ℤ)
    else
      (-195689447424000:ℤ)))
    else
      (if j.val < 40 then
      (-782757789696000:ℤ)
    else
      (if j.val < 41 then
      (1408964021452800000:ℤ)
    else
      (5635856085811200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (22543424343244800000:ℤ)
    else
      (if j.val < 44 then
      (90173697372979200000:ℤ)
    else
      (360694789491916800000:ℤ)))
    else
      (if j.val < 46 then
      (1442779157967667200000:ℤ)
    else
      (if j.val < 47 then
      (5635856085811200000:ℤ)
    else
      (22543424343244800000:ℤ)))))))
def rowRow12 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (16:ℤ)
    else
      (-46080:ℤ)))
    else
      (if j.val < 10 then
      (-184320:ℤ)
    else
      (if j.val < 11 then
      (-737280:ℤ)
    else
      (-2949120:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-11796480:ℤ)
    else
      (if j.val < 14 then
      (-47185920:ℤ)
    else
      (-184320:ℤ)))
    else
      (if j.val < 16 then
      (-737280:ℤ)
    else
      (if j.val < 17 then
      (2123366400:ℤ)
    else
      (8493465600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (33973862400:ℤ)
    else
      (if j.val < 20 then
      (135895449600:ℤ)
    else
      (543581798400:ℤ)))
    else
      (if j.val < 22 then
      (2174327193600:ℤ)
    else
      (if j.val < 23 then
      (8493465600:ℤ)
    else
      (33973862400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-97844723712000:ℤ)
    else
      (if j.val < 26 then
      (-391378894848000:ℤ)
    else
      (-1565515579392000:ℤ)))
    else
      (if j.val < 28 then
      (-6262062317568000:ℤ)
    else
      (if j.val < 29 then
      (-25048249270272000:ℤ)
    else
      (-100192997081088000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-391378894848000:ℤ)
    else
      (if j.val < 32 then
      (-1565515579392000:ℤ)
    else
      (4508684868648960000:ℤ)))
    else
      (if j.val < 34 then
      (18034739474595840000:ℤ)
    else
      (if j.val < 35 then
      (72138957898383360000:ℤ)
    else
      (288555831593533440000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1154223326374133760000:ℤ)
    else
      (if j.val < 38 then
      (4616893305496535040000:ℤ)
    else
      (18034739474595840000:ℤ)))
    else
      (if j.val < 40 then
      (72138957898383360000:ℤ)
    else
      (if j.val < 41 then
      (-207760198747344076800000:ℤ)
    else
      (-831040794989376307200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-3324163179957505228800000:ℤ)
    else
      (if j.val < 44 then
      (-13296652719830020915200000:ℤ)
    else
      (-53186610879320083660800000:ℤ)))
    else
      (if j.val < 46 then
      (-212746443517280334643200000:ℤ)
    else
      (if j.val < 47 then
      (-831040794989376307200000:ℤ)
    else
      (-3324163179957505228800000:ℤ)))))))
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (16:ℤ)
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
      (-92160:ℤ)))
    else
      (if j.val < 16 then
      (-368640:ℤ)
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
      (2123366400:ℤ)
    else
      (8493465600:ℤ))))))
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
      (-48922361856000:ℤ)
    else
      (if j.val < 32 then
      (-195689447424000:ℤ)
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
      (1127171217162240000:ℤ)))
    else
      (if j.val < 40 then
      (4508684868648960000:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (-25970024843418009600000:ℤ)
    else
      (-103880099373672038400000:ℤ)))))))
def rowRow14 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (184320:ℤ)
    else
      (if j.val < 11 then
      (1474560:ℤ)
    else
      (8847360:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (47185920:ℤ)
    else
      (if j.val < 14 then
      (235929600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (8493465600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (67947724800:ℤ)
    else
      (if j.val < 20 then
      (407686348800:ℤ)
    else
      (2174327193600:ℤ)))
    else
      (if j.val < 22 then
      (10871635968000:ℤ)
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
      (391378894848000:ℤ)
    else
      (3131031158784000:ℤ)))
    else
      (if j.val < 28 then
      (18786186952704000:ℤ)
    else
      (if j.val < 29 then
      (100192997081088000:ℤ)
    else
      (500964985405440000:ℤ))))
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
      (18034739474595840000:ℤ)
    else
      (if j.val < 35 then
      (144277915796766720000:ℤ)
    else
      (865667494780600320000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4616893305496535040000:ℤ)
    else
      (if j.val < 38 then
      (23084466527482675200000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (831040794989376307200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (6648326359915010457600000:ℤ)
    else
      (if j.val < 44 then
      (39889958159490062745600000:ℤ)
    else
      (212746443517280334643200000:ℤ)))
    else
      (if j.val < 46 then
      (1063732217586401673216000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow15 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (16:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (-92160:ℤ)
    else
      (if j.val < 11 then
      (-737280:ℤ)
    else
      (-4423680:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-23592960:ℤ)
    else
      (if j.val < 14 then
      (-117964800:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (-368640:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (2123366400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (16986931200:ℤ)
    else
      (if j.val < 20 then
      (101921587200:ℤ)
    else
      (543581798400:ℤ)))
    else
      (if j.val < 22 then
      (2717908992000:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (8493465600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (-48922361856000:ℤ)
    else
      (-391378894848000:ℤ)))
    else
      (if j.val < 28 then
      (-2348273369088000:ℤ)
    else
      (if j.val < 29 then
      (-12524124635136000:ℤ)
    else
      (-62620623175680000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (-195689447424000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (1127171217162240000:ℤ)
    else
      (if j.val < 35 then
      (9017369737297920000:ℤ)
    else
      (54104218423787520000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (288555831593533440000:ℤ)
    else
      (if j.val < 38 then
      (1442779157967667200000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (4508684868648960000:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (-25970024843418009600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-207760198747344076800000:ℤ)
    else
      (if j.val < 44 then
      (-1246561192484064460800000:ℤ)
    else
      (-6648326359915010457600000:ℤ)))
    else
      (if j.val < 46 then
      (-33241631799575052288000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (-103880099373672038400000:ℤ)))))))
def rowRow16 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (-92160:ℤ)))
    else
      (if j.val < 10 then
      (-1474560:ℤ)
    else
      (if j.val < 11 then
      (-23592960:ℤ)
    else
      (-377487360:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-6039797760:ℤ)
    else
      (if j.val < 14 then
      (-96636764160:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (8493465600:ℤ)
    else
      (135895449600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2174327193600:ℤ)
    else
      (if j.val < 20 then
      (34789235097600:ℤ)
    else
      (556627761561600:ℤ)))
    else
      (if j.val < 22 then
      (8906044184985600:ℤ)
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
      (-782757789696000:ℤ)
    else
      (if j.val < 26 then
      (-12524124635136000:ℤ)
    else
      (-200385994162176000:ℤ)))
    else
      (if j.val < 28 then
      (-3206175906594816000:ℤ)
    else
      (if j.val < 29 then
      (-51298814505517056000:ℤ)
    else
      (-820781032088272896000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (72138957898383360000:ℤ)))
    else
      (if j.val < 34 then
      (1154223326374133760000:ℤ)
    else
      (if j.val < 35 then
      (18467573221986140160000:ℤ)
    else
      (295481171551778242560000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4727698744828451880960000:ℤ)
    else
      (if j.val < 38 then
      (75643179917255230095360000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (-6648326359915010457600000:ℤ)
    else
      (-106373221758640167321600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-1701971548138242677145600000:ℤ)
    else
      (if j.val < 44 then
      (-27231544770211882834329600000:ℤ)
    else
      (-435704716323390125349273600000:ℤ)))
    else
      (if j.val < 46 then
      (-6971275461174242005588377600000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow17 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (16:ℤ)
    else
      (if j.val < 11 then
      (256:ℤ)
    else
      (4096:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (65536:ℤ)
    else
      (if j.val < 14 then
      (1048576:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (-184320:ℤ)
    else
      (-2949120:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-47185920:ℤ)
    else
      (if j.val < 20 then
      (-754974720:ℤ)
    else
      (-12079595520:ℤ)))
    else
      (if j.val < 22 then
      (-193273528320:ℤ)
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
      (25480396800:ℤ)
    else
      (if j.val < 26 then
      (407686348800:ℤ)
    else
      (6522981580800:ℤ)))
    else
      (if j.val < 28 then
      (104367705292800:ℤ)
    else
      (if j.val < 29 then
      (1669883284684800:ℤ)
    else
      (26718132554956800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (-3131031158784000:ℤ)))
    else
      (if j.val < 34 then
      (-50096498540544000:ℤ)
    else
      (if j.val < 35 then
      (-801543976648704000:ℤ)
    else
      (-12824703626379264000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-205195258022068224000:ℤ)
    else
      (if j.val < 38 then
      (-3283124128353091584000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (360694789491916800000:ℤ)
    else
      (5771116631870668800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (92337866109930700800000:ℤ)
    else
      (if j.val < 44 then
      (1477405857758891212800000:ℤ)
    else
      (23638493724142259404800000:ℤ)))
    else
      (if j.val < 46 then
      (378215899586276150476800000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow18 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (-184320:ℤ)))
    else
      (if j.val < 10 then
      (-2949120:ℤ)
    else
      (if j.val < 11 then
      (-47185920:ℤ)
    else
      (-754974720:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-12079595520:ℤ)
    else
      (if j.val < 14 then
      (-193273528320:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (33973862400:ℤ)
    else
      (543581798400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (8697308774400:ℤ)
    else
      (if j.val < 20 then
      (139156940390400:ℤ)
    else
      (2226511046246400:ℤ)))
    else
      (if j.val < 22 then
      (35624176739942400:ℤ)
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
      (-6262062317568000:ℤ)
    else
      (if j.val < 26 then
      (-100192997081088000:ℤ)
    else
      (-1603087953297408000:ℤ)))
    else
      (if j.val < 28 then
      (-25649407252758528000:ℤ)
    else
      (if j.val < 29 then
      (-410390516044136448000:ℤ)
    else
      (-6566248256706183168000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (1154223326374133760000:ℤ)))
    else
      (if j.val < 34 then
      (18467573221986140160000:ℤ)
    else
      (if j.val < 35 then
      (295481171551778242560000:ℤ)
    else
      (4727698744828451880960000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (75643179917255230095360000:ℤ)
    else
      (if j.val < 38 then
      (1210290878676083681525760000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (-212746443517280334643200000:ℤ)
    else
      (-3403943096276485354291200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-54463089540423765668659200000:ℤ)
    else
      (if j.val < 44 then
      (-871409432646780250698547200000:ℤ)
    else
      (-13942550922348484011176755200000:ℤ)))
    else
      (if j.val < 46 then
      (-223080814757575744178828083200000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow19 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (64:ℤ)
    else
      (46080:ℤ)))
    else
      (if j.val < 10 then
      (737280:ℤ)
    else
      (if j.val < 11 then
      (11796480:ℤ)
    else
      (188743680:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (3019898880:ℤ)
    else
      (if j.val < 14 then
      (48318382080:ℤ)
    else
      (184320:ℤ)))
    else
      (if j.val < 16 then
      (2949120:ℤ)
    else
      (if j.val < 17 then
      (2123366400:ℤ)
    else
      (33973862400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (543581798400:ℤ)
    else
      (if j.val < 20 then
      (8697308774400:ℤ)
    else
      (139156940390400:ℤ)))
    else
      (if j.val < 22 then
      (2226511046246400:ℤ)
    else
      (if j.val < 23 then
      (8493465600:ℤ)
    else
      (135895449600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (97844723712000:ℤ)
    else
      (if j.val < 26 then
      (1565515579392000:ℤ)
    else
      (25048249270272000:ℤ)))
    else
      (if j.val < 28 then
      (400771988324352000:ℤ)
    else
      (if j.val < 29 then
      (6412351813189632000:ℤ)
    else
      (102597629011034112000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (391378894848000:ℤ)
    else
      (if j.val < 32 then
      (6262062317568000:ℤ)
    else
      (4508684868648960000:ℤ)))
    else
      (if j.val < 34 then
      (72138957898383360000:ℤ)
    else
      (if j.val < 35 then
      (1154223326374133760000:ℤ)
    else
      (18467573221986140160000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (295481171551778242560000:ℤ)
    else
      (if j.val < 38 then
      (4727698744828451880960000:ℤ)
    else
      (18034739474595840000:ℤ)))
    else
      (if j.val < 40 then
      (288555831593533440000:ℤ)
    else
      (if j.val < 41 then
      (207760198747344076800000:ℤ)
    else
      (3324163179957505228800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (53186610879320083660800000:ℤ)
    else
      (if j.val < 44 then
      (850985774069121338572800000:ℤ)
    else
      (13615772385105941417164800000:ℤ)))
    else
      (if j.val < 46 then
      (217852358161695062674636800000:ℤ)
    else
      (if j.val < 47 then
      (831040794989376307200000:ℤ)
    else
      (13296652719830020915200000:ℤ)))))))
def rowRow20 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (16:ℤ)
    else
      (if j.val < 11 then
      (256:ℤ)
    else
      (4096:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (65536:ℤ)
    else
      (if j.val < 14 then
      (1048576:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 16 then
      (64:ℤ)
    else
      (if j.val < 17 then
      (92160:ℤ)
    else
      (1474560:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (23592960:ℤ)
    else
      (if j.val < 20 then
      (377487360:ℤ)
    else
      (6039797760:ℤ)))
    else
      (if j.val < 22 then
      (96636764160:ℤ)
    else
      (if j.val < 23 then
      (368640:ℤ)
    else
      (5898240:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (6370099200:ℤ)
    else
      (if j.val < 26 then
      (101921587200:ℤ)
    else
      (1630745395200:ℤ)))
    else
      (if j.val < 28 then
      (26091926323200:ℤ)
    else
      (if j.val < 29 then
      (417470821171200:ℤ)
    else
      (6679533138739200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (25480396800:ℤ)
    else
      (if j.val < 32 then
      (407686348800:ℤ)
    else
      (391378894848000:ℤ)))
    else
      (if j.val < 34 then
      (6262062317568000:ℤ)
    else
      (if j.val < 35 then
      (100192997081088000:ℤ)
    else
      (1603087953297408000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (25649407252758528000:ℤ)
    else
      (if j.val < 38 then
      (410390516044136448000:ℤ)
    else
      (1565515579392000:ℤ)))
    else
      (if j.val < 40 then
      (25048249270272000:ℤ)
    else
      (if j.val < 41 then
      (22543424343244800000:ℤ)
    else
      (360694789491916800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (5771116631870668800000:ℤ)
    else
      (if j.val < 44 then
      (92337866109930700800000:ℤ)
    else
      (1477405857758891212800000:ℤ)))
    else
      (if j.val < 46 then
      (23638493724142259404800000:ℤ)
    else
      (if j.val < 47 then
      (90173697372979200000:ℤ)
    else
      (1442779157967667200000:ℤ)))))))
def rowRow21 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (64:ℤ)
    else
      (92160:ℤ)))
    else
      (if j.val < 10 then
      (1474560:ℤ)
    else
      (if j.val < 11 then
      (23592960:ℤ)
    else
      (377487360:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (6039797760:ℤ)
    else
      (if j.val < 14 then
      (96636764160:ℤ)
    else
      (368640:ℤ)))
    else
      (if j.val < 16 then
      (5898240:ℤ)
    else
      (if j.val < 17 then
      (8493465600:ℤ)
    else
      (135895449600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2174327193600:ℤ)
    else
      (if j.val < 20 then
      (34789235097600:ℤ)
    else
      (556627761561600:ℤ)))
    else
      (if j.val < 22 then
      (8906044184985600:ℤ)
    else
      (if j.val < 23 then
      (33973862400:ℤ)
    else
      (543581798400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (782757789696000:ℤ)
    else
      (if j.val < 26 then
      (12524124635136000:ℤ)
    else
      (200385994162176000:ℤ)))
    else
      (if j.val < 28 then
      (3206175906594816000:ℤ)
    else
      (if j.val < 29 then
      (51298814505517056000:ℤ)
    else
      (820781032088272896000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (3131031158784000:ℤ)
    else
      (if j.val < 32 then
      (50096498540544000:ℤ)
    else
      (72138957898383360000:ℤ)))
    else
      (if j.val < 34 then
      (1154223326374133760000:ℤ)
    else
      (if j.val < 35 then
      (18467573221986140160000:ℤ)
    else
      (295481171551778242560000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (4727698744828451880960000:ℤ)
    else
      (if j.val < 38 then
      (75643179917255230095360000:ℤ)
    else
      (288555831593533440000:ℤ)))
    else
      (if j.val < 40 then
      (4616893305496535040000:ℤ)
    else
      (if j.val < 41 then
      (6648326359915010457600000:ℤ)
    else
      (106373221758640167321600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (1701971548138242677145600000:ℤ)
    else
      (if j.val < 44 then
      (27231544770211882834329600000:ℤ)
    else
      (435704716323390125349273600000:ℤ)))
    else
      (if j.val < 46 then
      (6971275461174242005588377600000:ℤ)
    else
      (if j.val < 47 then
      (26593305439660041830400000:ℤ)
    else
      (425492887034560669286400000:ℤ)))))))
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (64:ℤ)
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
      (184320:ℤ)))
    else
      (if j.val < 16 then
      (2949120:ℤ)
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
      (8493465600:ℤ)
    else
      (135895449600:ℤ))))))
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
      (391378894848000:ℤ)
    else
      (if j.val < 32 then
      (6262062317568000:ℤ)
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
      (18034739474595840000:ℤ)))
    else
      (if j.val < 40 then
      (288555831593533440000:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (831040794989376307200000:ℤ)
    else
      (13296652719830020915200000:ℤ)))))))
def rowRow23 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (-737280:ℤ)
    else
      (if j.val < 11 then
      (-23592960:ℤ)
    else
      (-566231040:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-12079595520:ℤ)
    else
      (if j.val < 14 then
      (-241591910400:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (67947724800:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2174327193600:ℤ)
    else
      (if j.val < 20 then
      (52183852646400:ℤ)
    else
      (1113255523123200:ℤ)))
    else
      (if j.val < 22 then
      (22265110462464000:ℤ)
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
      (-6262062317568000:ℤ)
    else
      (-200385994162176000:ℤ)))
    else
      (if j.val < 28 then
      (-4809263859892224000:ℤ)
    else
      (if j.val < 29 then
      (-102597629011034112000:ℤ)
    else
      (-2051952580220682240000:ℤ))))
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
      (577111663187066880000:ℤ)
    else
      (if j.val < 35 then
      (18467573221986140160000:ℤ)
    else
      (443221757327667363840000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (9455397489656903761920000:ℤ)
    else
      (if j.val < 38 then
      (189107949793138075238400000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (-53186610879320083660800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-1701971548138242677145600000:ℤ)
    else
      (if j.val < 44 then
      (-40847317155317824251494400000:ℤ)
    else
      (-871409432646780250698547200000:ℤ)))
    else
      (if j.val < 46 then
      (-17428188652935605013970944000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow24 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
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
      (0:ℤ)
    else
      (if j.val < 8 then
      (32:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (368640:ℤ)
    else
      (if j.val < 11 then
      (11796480:ℤ)
    else
      (283115520:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (6039797760:ℤ)
    else
      (if j.val < 14 then
      (120795955200:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (1474560:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (16986931200:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (543581798400:ℤ)
    else
      (if j.val < 20 then
      (13045963161600:ℤ)
    else
      (278313880780800:ℤ)))
    else
      (if j.val < 22 then
      (5566277615616000:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (67947724800:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (782757789696000:ℤ)
    else
      (25048249270272000:ℤ)))
    else
      (if j.val < 28 then
      (601157982486528000:ℤ)
    else
      (if j.val < 29 then
      (12824703626379264000:ℤ)
    else
      (256494072527585280000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (3131031158784000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (36069478949191680000:ℤ)
    else
      (if j.val < 35 then
      (1154223326374133760000:ℤ)
    else
      (27701359832979210240000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (590962343103556485120000:ℤ)
    else
      (if j.val < 38 then
      (11819246862071129702400000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (144277915796766720000:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (1662081589978752614400000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (53186610879320083660800000:ℤ)
    else
      (if j.val < 44 then
      (1276478661103682007859200000:ℤ)
    else
      (27231544770211882834329600000:ℤ)))
    else
      (if j.val < 46 then
      (544630895404237656686592000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (6648326359915010457600000:ℤ)))))))
def rowRow25 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (322560:ℤ)))
    else
      (if j.val < 10 then
      (11612160:ℤ)
    else
      (if j.val < 11 then
      (418037760:ℤ)
    else
      (15049359360:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (541776936960:ℤ)
    else
      (if j.val < 14 then
      (19503969730560:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (104044953600:ℤ)
    else
      (3745618329600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (134842259865600:ℤ)
    else
      (if j.val < 20 then
      (4854321355161600:ℤ)
    else
      (174755568785817600:ℤ)))
    else
      (if j.val < 22 then
      (6291200476289433600:ℤ)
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
      (33560740233216000:ℤ)
    else
      (if j.val < 26 then
      (1208186648395776000:ℤ)
    else
      (43494719342247936000:ℤ)))
    else
      (if j.val < 28 then
      (1565809896320925696000:ℤ)
    else
      (if j.val < 29 then
      (56369156267553325056000:ℤ)
    else
      (2029289625631919702016000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (10825352369626152960000:ℤ)))
    else
      (if j.val < 34 then
      (389712685306541506560000:ℤ)
    else
      (if j.val < 35 then
      (14029656671035494236160000:ℤ)
    else
      (505067640157277792501760000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (18182435045662000530063360000:ℤ)
    else
      (if j.val < 38 then
      (654567661643832019082280960000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (3491825660346611898777600000:ℤ)
    else
      (125705723772478028355993600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (4525406055809209020815769600000:ℤ)
    else
      (if j.val < 44 then
      (162914618009131524749367705600000:ℤ)
    else
      (5864926248328734890977237401600000:ℤ)))
    else
      (if j.val < 46 then
      (211137344939834456075180546457600000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow26 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (36:ℤ)
    else
      (if j.val < 11 then
      (1296:ℤ)
    else
      (46656:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (1679616:ℤ)
    else
      (if j.val < 14 then
      (60466176:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (645120:ℤ)
    else
      (23224320:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (836075520:ℤ)
    else
      (if j.val < 20 then
      (30098718720:ℤ)
    else
      (1083553873920:ℤ)))
    else
      (if j.val < 22 then
      (39007939461120:ℤ)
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
      (312134860800:ℤ)
    else
      (if j.val < 26 then
      (11236854988800:ℤ)
    else
      (404526779596800:ℤ)))
    else
      (if j.val < 28 then
      (14562964065484800:ℤ)
    else
      (if j.val < 29 then
      (524266706357452800:ℤ)
    else
      (18873601428868300800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (134242960932864000:ℤ)))
    else
      (if j.val < 34 then
      (4832746593583104000:ℤ)
    else
      (if j.val < 35 then
      (173978877368991744000:ℤ)
    else
      (6263239585283702784000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (225476625070213300224000:ℤ)
    else
      (if j.val < 38 then
      (8117158502527678808064000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (54126761848130764800000:ℤ)
    else
      (1948563426532707532800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (70148283355177471180800000:ℤ)
    else
      (if j.val < 44 then
      (2525338200786388962508800000:ℤ)
    else
      (90912175228310002650316800000:ℤ)))
    else
      (if j.val < 46 then
      (3272838308219160095411404800000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow27 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (645120:ℤ)))
    else
      (if j.val < 10 then
      (23224320:ℤ)
    else
      (if j.val < 11 then
      (836075520:ℤ)
    else
      (30098718720:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (1083553873920:ℤ)
    else
      (if j.val < 14 then
      (39007939461120:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (416179814400:ℤ)
    else
      (14982473318400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (539369039462400:ℤ)
    else
      (if j.val < 20 then
      (19417285420646400:ℤ)
    else
      (699022275143270400:ℤ)))
    else
      (if j.val < 22 then
      (25164801905157734400:ℤ)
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
      (268485921865728000:ℤ)
    else
      (if j.val < 26 then
      (9665493187166208000:ℤ)
    else
      (347957754737983488000:ℤ)))
    else
      (if j.val < 28 then
      (12526479170567405568000:ℤ)
    else
      (if j.val < 29 then
      (450953250140426600448000:ℤ)
    else
      (16234317005055357616128000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (173205637914018447360000:ℤ)))
    else
      (if j.val < 34 then
      (6235402964904664104960000:ℤ)
    else
      (if j.val < 35 then
      (224474506736567907778560000:ℤ)
    else
      (8081082242516444680028160000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (290918960730592008481013760000:ℤ)
    else
      (if j.val < 38 then
      (10473082586301312305316495360000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (111738421131091580760883200000:ℤ)
    else
      (4022583160719296907391795200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (144812993785894688666104627200000:ℤ)
    else
      (if j.val < 44 then
      (5213267776292208791979766579200000:ℤ)
    else
      (187677639946519516511271596851200000:ℤ)))
    else
      (if j.val < 46 then
      (6756395038074702594405777486643200000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow28 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4:ℤ)
    else
      (if j.val < 8 then
      (144:ℤ)
    else
      (-161280:ℤ)))
    else
      (if j.val < 10 then
      (-5806080:ℤ)
    else
      (if j.val < 11 then
      (-209018880:ℤ)
    else
      (-7524679680:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-270888468480:ℤ)
    else
      (if j.val < 14 then
      (-9751984865280:ℤ)
    else
      (-645120:ℤ)))
    else
      (if j.val < 16 then
      (-23224320:ℤ)
    else
      (if j.val < 17 then
      (26011238400:ℤ)
    else
      (936404582400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (33710564966400:ℤ)
    else
      (if j.val < 20 then
      (1213580338790400:ℤ)
    else
      (43688892196454400:ℤ)))
    else
      (if j.val < 22 then
      (1572800119072358400:ℤ)
    else
      (if j.val < 23 then
      (104044953600:ℤ)
    else
      (3745618329600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-4195092529152000:ℤ)
    else
      (if j.val < 26 then
      (-151023331049472000:ℤ)
    else
      (-5436839917780992000:ℤ)))
    else
      (if j.val < 28 then
      (-195726237040115712000:ℤ)
    else
      (if j.val < 29 then
      (-7046144533444165632000:ℤ)
    else
      (-253661203203989962752000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-16780370116608000:ℤ)
    else
      (if j.val < 32 then
      (-604093324197888000:ℤ)
    else
      (676584523101634560000:ℤ)))
    else
      (if j.val < 34 then
      (24357042831658844160000:ℤ)
    else
      (if j.val < 35 then
      (876853541939718389760000:ℤ)
    else
      (31566727509829862031360000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1136402190353875033128960000:ℤ)
    else
      (if j.val < 38 then
      (40910478852739501192642560000:ℤ)
    else
      (2706338092406538240000:ℤ)))
    else
      (if j.val < 40 then
      (97428171326635376640000:ℤ)
    else
      (if j.val < 41 then
      (-109119551885831621836800000:ℤ)
    else
      (-3928303867889938386124800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-141418939244037781900492800000:ℤ)
    else
      (if j.val < 44 then
      (-5091081812785360148417740800000:ℤ)
    else
      (-183278945260272965343038668800000:ℤ)))
    else
      (if j.val < 46 then
      (-6598042029369826752349392076800000:ℤ)
    else
      (if j.val < 47 then
      (-436478207543326487347200000:ℤ)
    else
      (-15713215471559753544499200000:ℤ)))))))
def rowRow29 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (36:ℤ)
    else
      (if j.val < 11 then
      (1296:ℤ)
    else
      (46656:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (1679616:ℤ)
    else
      (if j.val < 14 then
      (60466176:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 16 then
      (144:ℤ)
    else
      (if j.val < 17 then
      (-322560:ℤ)
    else
      (-11612160:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-418037760:ℤ)
    else
      (if j.val < 20 then
      (-15049359360:ℤ)
    else
      (-541776936960:ℤ)))
    else
      (if j.val < 22 then
      (-19503969730560:ℤ)
    else
      (if j.val < 23 then
      (-1290240:ℤ)
    else
      (-46448640:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (78033715200:ℤ)
    else
      (if j.val < 26 then
      (2809213747200:ℤ)
    else
      (101131694899200:ℤ)))
    else
      (if j.val < 28 then
      (3640741016371200:ℤ)
    else
      (if j.val < 29 then
      (131066676589363200:ℤ)
    else
      (4718400357217075200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (312134860800:ℤ)
    else
      (if j.val < 32 then
      (11236854988800:ℤ)
    else
      (-16780370116608000:ℤ)))
    else
      (if j.val < 34 then
      (-604093324197888000:ℤ)
    else
      (if j.val < 35 then
      (-21747359671123968000:ℤ)
    else
      (-782904948160462848000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-28184578133776662528000:ℤ)
    else
      (if j.val < 38 then
      (-1014644812815959851008000:ℤ)
    else
      (-67121480466432000:ℤ)))
    else
      (if j.val < 40 then
      (-2416373296791552000:ℤ)
    else
      (if j.val < 41 then
      (3382922615508172800000:ℤ)
    else
      (121785214158294220800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (4384267709698591948800000:ℤ)
    else
      (if j.val < 44 then
      (157833637549149310156800000:ℤ)
    else
      (5682010951769375165644800000:ℤ)))
    else
      (if j.val < 46 then
      (204552394263697505963212800000:ℤ)
    else
      (if j.val < 47 then
      (13531690462032691200000:ℤ)
    else
      (487140856633176883200000:ℤ)))))))
def rowRow30 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4:ℤ)
    else
      (if j.val < 8 then
      (144:ℤ)
    else
      (-322560:ℤ)))
    else
      (if j.val < 10 then
      (-11612160:ℤ)
    else
      (if j.val < 11 then
      (-418037760:ℤ)
    else
      (-15049359360:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-541776936960:ℤ)
    else
      (if j.val < 14 then
      (-19503969730560:ℤ)
    else
      (-1290240:ℤ)))
    else
      (if j.val < 16 then
      (-46448640:ℤ)
    else
      (if j.val < 17 then
      (104044953600:ℤ)
    else
      (3745618329600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (134842259865600:ℤ)
    else
      (if j.val < 20 then
      (4854321355161600:ℤ)
    else
      (174755568785817600:ℤ)))
    else
      (if j.val < 22 then
      (6291200476289433600:ℤ)
    else
      (if j.val < 23 then
      (416179814400:ℤ)
    else
      (14982473318400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (-33560740233216000:ℤ)
    else
      (if j.val < 26 then
      (-1208186648395776000:ℤ)
    else
      (-43494719342247936000:ℤ)))
    else
      (if j.val < 28 then
      (-1565809896320925696000:ℤ)
    else
      (if j.val < 29 then
      (-56369156267553325056000:ℤ)
    else
      (-2029289625631919702016000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (-134242960932864000:ℤ)
    else
      (if j.val < 32 then
      (-4832746593583104000:ℤ)
    else
      (10825352369626152960000:ℤ)))
    else
      (if j.val < 34 then
      (389712685306541506560000:ℤ)
    else
      (if j.val < 35 then
      (14029656671035494236160000:ℤ)
    else
      (505067640157277792501760000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (18182435045662000530063360000:ℤ)
    else
      (if j.val < 38 then
      (654567661643832019082280960000:ℤ)
    else
      (43301409478504611840000:ℤ)))
    else
      (if j.val < 40 then
      (1558850741226166026240000:ℤ)
    else
      (if j.val < 41 then
      (-3491825660346611898777600000:ℤ)
    else
      (-125705723772478028355993600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-4525406055809209020815769600000:ℤ)
    else
      (if j.val < 44 then
      (-162914618009131524749367705600000:ℤ)
    else
      (-5864926248328734890977237401600000:ℤ)))
    else
      (if j.val < 46 then
      (-211137344939834456075180546457600000:ℤ)
    else
      (if j.val < 47 then
      (-13967302641386447595110400000:ℤ)
    else
      (-502822895089912113423974400000:ℤ)))))))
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (144:ℤ)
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
      (-645120:ℤ)))
    else
      (if j.val < 16 then
      (-23224320:ℤ)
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
      (104044953600:ℤ)
    else
      (3745618329600:ℤ))))))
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
      (-16780370116608000:ℤ)
    else
      (if j.val < 32 then
      (-604093324197888000:ℤ)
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
      (2706338092406538240000:ℤ)))
    else
      (if j.val < 40 then
      (97428171326635376640000:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (-436478207543326487347200000:ℤ)
    else
      (-15713215471559753544499200000:ℤ)))))))
def rowRow32 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (12:ℤ)
    else
      (864:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (2239488:ℤ)
    else
      (100776960:ℤ))))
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
      (3870720:ℤ)
    else
      (if j.val < 11 then
      (278691840:ℤ)
    else
      (15049359360:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (722369249280:ℤ)
    else
      (if j.val < 14 then
      (32506616217600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (1248539443200:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (89894839910400:ℤ)
    else
      (if j.val < 20 then
      (4854321355161600:ℤ)
    else
      (233007425047756800:ℤ)))
    else
      (if j.val < 22 then
      (10485334127149056000:ℤ)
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
      (402728882798592000:ℤ)
    else
      (28996479561498624000:ℤ)))
    else
      (if j.val < 28 then
      (1565809896320925696000:ℤ)
    else
      (if j.val < 29 then
      (75158875023404433408000:ℤ)
    else
      (3382149376053199503360000:ℤ))))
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
      (129904228435513835520000:ℤ)
    else
      (if j.val < 35 then
      (9353104447356996157440000:ℤ)
    else
      (505067640157277792501760000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (24243246727549334040084480000:ℤ)
    else
      (if j.val < 38 then
      (1090946102739720031803801600000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (41901907924159342785331200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (3016937370539472680543846400000:ℤ)
    else
      (if j.val < 44 then
      (162914618009131524749367705600000:ℤ)
    else
      (7819901664438313187969649868800000:ℤ)))
    else
      (if j.val < 46 then
      (351895574899724093458634244096000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow33 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (12:ℤ)
    else
      (864:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (2239488:ℤ)
    else
      (100776960:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (48:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (-1935360:ℤ)
    else
      (if j.val < 11 then
      (-139345920:ℤ)
    else
      (-7524679680:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-361184624640:ℤ)
    else
      (if j.val < 14 then
      (-16253308108800:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (-7741440:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (312134860800:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (22473709977600:ℤ)
    else
      (if j.val < 20 then
      (1213580338790400:ℤ)
    else
      (58251856261939200:ℤ)))
    else
      (if j.val < 22 then
      (2621333531787264000:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (1248539443200:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (-50341110349824000:ℤ)
    else
      (-3624559945187328000:ℤ)))
    else
      (if j.val < 28 then
      (-195726237040115712000:ℤ)
    else
      (if j.val < 29 then
      (-9394859377925554176000:ℤ)
    else
      (-422768672006649937920000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (-201364441399296000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (8119014277219614720000:ℤ)
    else
      (if j.val < 35 then
      (584569027959812259840000:ℤ)
    else
      (31566727509829862031360000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (1515202920471833377505280000:ℤ)
    else
      (if j.val < 38 then
      (68184131421232501987737600000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (32476057108878458880000:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (-1309434622629979462041600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-94279292829358521266995200000:ℤ)
    else
      (if j.val < 44 then
      (-5091081812785360148417740800000:ℤ)
    else
      (-244371927013697287124051558400000:ℤ)))
    else
      (if j.val < 46 then
      (-10996736715616377920582320128000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (-5237738490519917848166400000:ℤ)))))))
def rowRow34 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (-2580480:ℤ)))
    else
      (if j.val < 10 then
      (-165150720:ℤ)
    else
      (if j.val < 11 then
      (-10569646080:ℤ)
    else
      (-676457349120:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-43293270343680:ℤ)
    else
      (if j.val < 14 then
      (-2770769301995520:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (6658877030400:ℤ)
    else
      (426168129945600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (27274760316518400:ℤ)
    else
      (if j.val < 20 then
      (1745584660257177600:ℤ)
    else
      (111717418256459366400:ℤ)))
    else
      (if j.val < 22 then
      (7149914768413399449600:ℤ)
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
      (-17183098999406592000:ℤ)
    else
      (if j.val < 26 then
      (-1099718335962021888000:ℤ)
    else
      (-70381973501569400832000:ℤ)))
    else
      (if j.val < 28 then
      (-4504446304100441653248000:ℤ)
    else
      (if j.val < 29 then
      (-288284563462428265807872000:ℤ)
    else
      (-18450212061595409011703808000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (44340643305988722524160000:ℤ)))
    else
      (if j.val < 34 then
      (2837801171583278241546240000:ℤ)
    else
      (if j.val < 35 then
      (181619274981329807458959360000:ℤ)
    else
      (11623633598805107677373399040000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (743912550323526891351897538560000:ℤ)
    else
      (if j.val < 38 then
      (47610403220705721046521442467840000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (-114420143238237778699144396800000:ℤ)
    else
      (-7322889167247217836745241395200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-468664906703821941551695449292800000:ℤ)
    else
      (if j.val < 44 then
      (-29994554029044604259308508754739200000:ℤ)
    else
      (-1919651457858854672595744560303308800000:ℤ)))
    else
      (if j.val < 46 then
      (-122857693302966699046127651859411763200000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow35 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (64:ℤ)
    else
      (if j.val < 11 then
      (4096:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (1073741824:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (-5160960:ℤ)
    else
      (-330301440:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (-21139292160:ℤ)
    else
      (if j.val < 20 then
      (-1352914698240:ℤ)
    else
      (-86586540687360:ℤ)))
    else
      (if j.val < 22 then
      (-5541538603991040:ℤ)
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
      (19976631091200:ℤ)
    else
      (if j.val < 26 then
      (1278504389836800:ℤ)
    else
      (81824280949555200:ℤ)))
    else
      (if j.val < 28 then
      (5236753980771532800:ℤ)
    else
      (if j.val < 29 then
      (335152254769378099200:ℤ)
    else
      (21449744305240198348800:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (-68732395997626368000:ℤ)))
    else
      (if j.val < 34 then
      (-4398873343848087552000:ℤ)
    else
      (if j.val < 35 then
      (-281527894006277603328000:ℤ)
    else
      (-18017785216401766612992000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (-1153138253849713063231488000:ℤ)
    else
      (if j.val < 38 then
      (-73800848246381636046815232000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (221703216529943612620800000:ℤ)
    else
      (14189005857916391207731200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (908096374906649037294796800000:ℤ)
    else
      (if j.val < 44 then
      (58118167994025538386866995200000:ℤ)
    else
      (3719562751617634456759487692800000:ℤ)))
    else
      (if j.val < 46 then
      (238052016103528605232607212339200000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow36 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (-5160960:ℤ)))
    else
      (if j.val < 10 then
      (-330301440:ℤ)
    else
      (if j.val < 11 then
      (-21139292160:ℤ)
    else
      (-1352914698240:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-86586540687360:ℤ)
    else
      (if j.val < 14 then
      (-5541538603991040:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (26635508121600:ℤ)
    else
      (1704672519782400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (109099041266073600:ℤ)
    else
      (if j.val < 20 then
      (6982338641028710400:ℤ)
    else
      (446869673025837465600:ℤ)))
    else
      (if j.val < 22 then
      (28599659073653597798400:ℤ)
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
      (-137464791995252736000:ℤ)
    else
      (if j.val < 26 then
      (-8797746687696175104000:ℤ)
    else
      (-563055788012555206656000:ℤ)))
    else
      (if j.val < 28 then
      (-36035570432803533225984000:ℤ)
    else
      (if j.val < 29 then
      (-2306276507699426126462976000:ℤ)
    else
      (-147601696492763272093630464000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (709450292895819560386560000:ℤ)))
    else
      (if j.val < 34 then
      (45404818745332451864739840000:ℤ)
    else
      (if j.val < 35 then
      (2905908399701276919343349760000:ℤ)
    else
      (185978137580881722837974384640000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (11902600805176430261630360616960000:ℤ)
    else
      (if j.val < 38 then
      (761766451531291536744343079485440000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (-3661444583623608918372620697600000:ℤ)
    else
      (-234332453351910970775847724646400000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-14997277014522302129654254377369600000:ℤ)
    else
      (if j.val < 44 then
      (-959825728929427336297872280151654400000:ℤ)
    else
      (-61428846651483349523063825929705881600000:ℤ)))
    else
      (if j.val < 46 then
      (-3931446185694934369476084859501176422400000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow37 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4:ℤ)
    else
      (if j.val < 8 then
      (256:ℤ)
    else
      (1290240:ℤ)))
    else
      (if j.val < 10 then
      (82575360:ℤ)
    else
      (if j.val < 11 then
      (5284823040:ℤ)
    else
      (338228674560:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (21646635171840:ℤ)
    else
      (if j.val < 14 then
      (1385384650997760:ℤ)
    else
      (5160960:ℤ)))
    else
      (if j.val < 16 then
      (330301440:ℤ)
    else
      (if j.val < 17 then
      (1664719257600:ℤ)
    else
      (106542032486400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (6818690079129600:ℤ)
    else
      (if j.val < 20 then
      (436396165064294400:ℤ)
    else
      (27929354564114841600:ℤ)))
    else
      (if j.val < 22 then
      (1787478692103349862400:ℤ)
    else
      (if j.val < 23 then
      (6658877030400:ℤ)
    else
      (426168129945600:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (2147887374925824000:ℤ)
    else
      (if j.val < 26 then
      (137464791995252736000:ℤ)
    else
      (8797746687696175104000:ℤ)))
    else
      (if j.val < 28 then
      (563055788012555206656000:ℤ)
    else
      (if j.val < 29 then
      (36035570432803533225984000:ℤ)
    else
      (2306276507699426126462976000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (8591549499703296000:ℤ)
    else
      (if j.val < 32 then
      (549859167981010944000:ℤ)
    else
      (2771290206624295157760000:ℤ)))
    else
      (if j.val < 34 then
      (177362573223954890096640000:ℤ)
    else
      (if j.val < 35 then
      (11351204686333112966184960000:ℤ)
    else
      (726477099925319229835837440000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (46494534395220430709493596160000:ℤ)
    else
      (if j.val < 38 then
      (2975650201294107565407590154240000:ℤ)
    else
      (11085160826497180631040000:ℤ)))
    else
      (if j.val < 40 then
      (709450292895819560386560000:ℤ)
    else
      (if j.val < 41 then
      (3575629476194930584348262400000:ℤ)
    else
      (228840286476475557398288793600000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (14645778334494435673490482790400000:ℤ)
    else
      (if j.val < 44 then
      (937329813407643883103390898585600000:ℤ)
    else
      (59989108058089208518617017509478400000:ℤ)))
    else
      (if j.val < 46 then
      (3839302915717709345191489120606617600000:ℤ)
    else
      (if j.val < 47 then
      (14302517904779722337393049600000:ℤ)
    else
      (915361145905902229593155174400000:ℤ)))))))
def rowRow38 (j : Fin 48) : ℤ :=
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
      (1:ℤ)))
    else
      (if j.val < 10 then
      (64:ℤ)
    else
      (if j.val < 11 then
      (4096:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (16777216:ℤ)
    else
      (if j.val < 14 then
      (1073741824:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 16 then
      (256:ℤ)
    else
      (if j.val < 17 then
      (2580480:ℤ)
    else
      (165150720:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (10569646080:ℤ)
    else
      (if j.val < 20 then
      (676457349120:ℤ)
    else
      (43293270343680:ℤ)))
    else
      (if j.val < 22 then
      (2770769301995520:ℤ)
    else
      (if j.val < 23 then
      (10321920:ℤ)
    else
      (660602880:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (4994157772800:ℤ)
    else
      (if j.val < 26 then
      (319626097459200:ℤ)
    else
      (20456070237388800:ℤ)))
    else
      (if j.val < 28 then
      (1309188495192883200:ℤ)
    else
      (if j.val < 29 then
      (83788063692344524800:ℤ)
    else
      (5362436076310049587200:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (19976631091200:ℤ)
    else
      (if j.val < 32 then
      (1278504389836800:ℤ)
    else
      (8591549499703296000:ℤ)))
    else
      (if j.val < 34 then
      (549859167981010944000:ℤ)
    else
      (if j.val < 35 then
      (35190986750784700416000:ℤ)
    else
      (2252223152050220826624000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (144142281731214132903936000:ℤ)
    else
      (if j.val < 38 then
      (9225106030797704505851904000:ℤ)
    else
      (34366197998813184000:ℤ)))
    else
      (if j.val < 40 then
      (2199436671924043776000:ℤ)
    else
      (if j.val < 41 then
      (13856451033121475788800000:ℤ)
    else
      (886812866119774450483200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (56756023431665564830924800000:ℤ)
    else
      (if j.val < 44 then
      (3632385499626596149179187200000:ℤ)
    else
      (232472671976102153547467980800000:ℤ)))
    else
      (if j.val < 46 then
      (14878251006470537827037950771200000:ℤ)
    else
      (if j.val < 47 then
      (55425804132485903155200000:ℤ)
    else
      (3547251464479097801932800000:ℤ)))))))
def rowRow39 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4:ℤ)
    else
      (if j.val < 8 then
      (256:ℤ)
    else
      (2580480:ℤ)))
    else
      (if j.val < 10 then
      (165150720:ℤ)
    else
      (if j.val < 11 then
      (10569646080:ℤ)
    else
      (676457349120:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (43293270343680:ℤ)
    else
      (if j.val < 14 then
      (2770769301995520:ℤ)
    else
      (10321920:ℤ)))
    else
      (if j.val < 16 then
      (660602880:ℤ)
    else
      (if j.val < 17 then
      (6658877030400:ℤ)
    else
      (426168129945600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (27274760316518400:ℤ)
    else
      (if j.val < 20 then
      (1745584660257177600:ℤ)
    else
      (111717418256459366400:ℤ)))
    else
      (if j.val < 22 then
      (7149914768413399449600:ℤ)
    else
      (if j.val < 23 then
      (26635508121600:ℤ)
    else
      (1704672519782400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (17183098999406592000:ℤ)
    else
      (if j.val < 26 then
      (1099718335962021888000:ℤ)
    else
      (70381973501569400832000:ℤ)))
    else
      (if j.val < 28 then
      (4504446304100441653248000:ℤ)
    else
      (if j.val < 29 then
      (288284563462428265807872000:ℤ)
    else
      (18450212061595409011703808000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (68732395997626368000:ℤ)
    else
      (if j.val < 32 then
      (4398873343848087552000:ℤ)
    else
      (44340643305988722524160000:ℤ)))
    else
      (if j.val < 34 then
      (2837801171583278241546240000:ℤ)
    else
      (if j.val < 35 then
      (181619274981329807458959360000:ℤ)
    else
      (11623633598805107677373399040000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (743912550323526891351897538560000:ℤ)
    else
      (if j.val < 38 then
      (47610403220705721046521442467840000:ℤ)
    else
      (177362573223954890096640000:ℤ)))
    else
      (if j.val < 40 then
      (11351204686333112966184960000:ℤ)
    else
      (if j.val < 41 then
      (114420143238237778699144396800000:ℤ)
    else
      (7322889167247217836745241395200000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (468664906703821941551695449292800000:ℤ)
    else
      (if j.val < 44 then
      (29994554029044604259308508754739200000:ℤ)
    else
      (1919651457858854672595744560303308800000:ℤ)))
    else
      (if j.val < 46 then
      (122857693302966699046127651859411763200000:ℤ)
    else
      (if j.val < 47 then
      (457680572952951114796577587200000:ℤ)
    else
      (29291556668988871346980965580800000:ℤ)))))))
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
      (4:ℤ)
    else
      (if j.val < 8 then
      (256:ℤ)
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
      (5160960:ℤ)))
    else
      (if j.val < 16 then
      (330301440:ℤ)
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
      (6658877030400:ℤ)
    else
      (426168129945600:ℤ))))))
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
      (8591549499703296000:ℤ)
    else
      (if j.val < 32 then
      (549859167981010944000:ℤ)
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
      (11085160826497180631040000:ℤ)))
    else
      (if j.val < 40 then
      (709450292895819560386560000:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (14302517904779722337393049600000:ℤ)
    else
      (915361145905902229593155174400000:ℤ)))))))
def rowRow41 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (2048:ℤ)))
    else
      (if j.val < 4 then
      (196608:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1342177280:ℤ))))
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
      (-41287680:ℤ)
    else
      (if j.val < 11 then
      (-5284823040:ℤ)
    else
      (-507343011840:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (-43293270343680:ℤ)
    else
      (if j.val < 14 then
      (-3463461627494400:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (106542032486400:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (13637380158259200:ℤ)
    else
      (if j.val < 20 then
      (1309188495192883200:ℤ)
    else
      (111717418256459366400:ℤ)))
    else
      (if j.val < 22 then
      (8937393460516749312000:ℤ)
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
      (-274929583990505472000:ℤ)
    else
      (-35190986750784700416000:ℤ)))
    else
      (if j.val < 28 then
      (-3378334728075331239936000:ℤ)
    else
      (if j.val < 29 then
      (-288284563462428265807872000:ℤ)
    else
      (-23062765076994261264629760000:ℤ))))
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
      (709450292895819560386560000:ℤ)
    else
      (if j.val < 35 then
      (90809637490664903729479680000:ℤ)
    else
      (8717725199103830758030049280000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (743912550323526891351897538560000:ℤ)
    else
      (if j.val < 38 then
      (59513004025882151308151803084800000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (-1830722291811804459186310348800000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (-234332453351910970775847724646400000:ℤ)
    else
      (if j.val < 44 then
      (-22495915521783453194481381566054400000:ℤ)
    else
      (-1919651457858854672595744560303308800000:ℤ)))
    else
      (if j.val < 46 then
      (-153572116628708373807659564824264704000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow42 (j : Fin 48) : ℤ :=
  (if j.val < 24 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (2048:ℤ)))
    else
      (if j.val < 4 then
      (196608:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1342177280:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (64:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (20643840:ℤ)
    else
      (if j.val < 11 then
      (2642411520:ℤ)
    else
      (253671505920:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (21646635171840:ℤ)
    else
      (if j.val < 14 then
      (1731730813747200:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (82575360:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (26635508121600:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (3409345039564800:ℤ)
    else
      (if j.val < 20 then
      (327297123798220800:ℤ)
    else
      (27929354564114841600:ℤ)))
    else
      (if j.val < 22 then
      (2234348365129187328000:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (106542032486400:ℤ))))))
    else
      (if j.val < 36 then
      (if j.val < 30 then
      (if j.val < 27 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (if j.val < 26 then
      (34366197998813184000:ℤ)
    else
      (4398873343848087552000:ℤ)))
    else
      (if j.val < 28 then
      (422291841009416404992000:ℤ)
    else
      (if j.val < 29 then
      (36035570432803533225984000:ℤ)
    else
      (2882845634624282658078720000:ℤ))))
    else
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (137464791995252736000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 34 then
      (44340643305988722524160000:ℤ)
    else
      (if j.val < 35 then
      (5675602343166556483092480000:ℤ)
    else
      (544857824943989422376878080000:ℤ)))))
    else
      (if j.val < 42 then
      (if j.val < 39 then
      (if j.val < 37 then
      (46494534395220430709493596160000:ℤ)
    else
      (if j.val < 38 then
      (3719562751617634456759487692800000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (177362573223954890096640000:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (57210071619118889349572198400000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (7322889167247217836745241395200000:ℤ)
    else
      (if j.val < 44 then
      (702997360055732912327543173939200000:ℤ)
    else
      (59989108058089208518617017509478400000:ℤ)))
    else
      (if j.val < 46 then
      (4799128644647136681489361400758272000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (228840286476475557398288793600000:ℤ)))))))
def rowMatrix (i : Fin 43) (j : Fin 48) : ℤ :=
  (if i.val < 21 then
      (if i.val < 10 then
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
      (if i.val < 7 then
      (if i.val < 6 then
      (rowRow5 j)
    else
      (rowRow6 j))
    else
      (if i.val < 8 then
      (rowRow7 j)
    else
      (if i.val < 9 then
      (rowRow8 j)
    else
      (rowRow9 j)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (rowRow10 j)
    else
      (rowRow11 j))
    else
      (if i.val < 13 then
      (rowRow12 j)
    else
      (if i.val < 14 then
      (rowRow13 j)
    else
      (rowRow14 j))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (rowRow15 j)
    else
      (if i.val < 17 then
      (rowRow16 j)
    else
      (rowRow17 j)))
    else
      (if i.val < 19 then
      (rowRow18 j)
    else
      (if i.val < 20 then
      (rowRow19 j)
    else
      (rowRow20 j))))))
    else
      (if i.val < 32 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (rowRow21 j)
    else
      (rowRow22 j))
    else
      (if i.val < 24 then
      (rowRow23 j)
    else
      (if i.val < 25 then
      (rowRow24 j)
    else
      (rowRow25 j))))
    else
      (if i.val < 29 then
      (if i.val < 27 then
      (rowRow26 j)
    else
      (if i.val < 28 then
      (rowRow27 j)
    else
      (rowRow28 j)))
    else
      (if i.val < 30 then
      (rowRow29 j)
    else
      (if i.val < 31 then
      (rowRow30 j)
    else
      (rowRow31 j)))))
    else
      (if i.val < 37 then
      (if i.val < 34 then
      (if i.val < 33 then
      (rowRow32 j)
    else
      (rowRow33 j))
    else
      (if i.val < 35 then
      (rowRow34 j)
    else
      (if i.val < 36 then
      (rowRow35 j)
    else
      (rowRow36 j))))
    else
      (if i.val < 40 then
      (if i.val < 38 then
      (rowRow37 j)
    else
      (if i.val < 39 then
      (rowRow38 j)
    else
      (rowRow39 j)))
    else
      (if i.val < 41 then
      (rowRow40 j)
    else
      (if i.val < 42 then
      (rowRow41 j)
    else
      (rowRow42 j)))))))
def needIndex (a : Need) : ℕ :=
  if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=0 ∧ a.t=0 then 0
    else if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=0 ∧ a.t=1 then 1
    else if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=1 ∧ a.t=0 then 2
    else if a.x=1 ∧ a.y=1 ∧ a.r=1 ∧ a.d=0 ∧ a.t=0 then 3
    else if a.x=1 ∧ a.y=2 ∧ a.r=0 ∧ a.d=0 ∧ a.t=0 then 4
  else 0

def coverTables : Fin 5 → Fin 27 → List (Fin 43×ℚ) :=
  ![
    ![
      [(37,(1:ℚ))],
    [(34,(1:ℚ))],
    [(37,(1:ℚ))],
    [(28,(1:ℚ))],
    [(25,(1:ℚ))],
    [(28,(1:ℚ))],
    [(19,(1:ℚ))],
    [(16,(1:ℚ))],
    [(19,(1:ℚ))],
    [(10,(1:ℚ))],
    [(7,(1:ℚ))],
    [(10,(1:ℚ))],
    [(3,(1:ℚ))],
    [(0,(1:ℚ))],
    [(3,(1:ℚ))],
    [(10,(1:ℚ))],
    [(7,(1:ℚ))],
    [(10,(1:ℚ))],
    [(19,(1:ℚ))],
    [(16,(1:ℚ))],
    [(19,(1:ℚ))],
    [(28,(1:ℚ))],
    [(25,(1:ℚ))],
    [(28,(1:ℚ))],
    [(37,(1:ℚ))],
    [(34,(1:ℚ))],
    [(37,(1:ℚ))]
    ],
    ![
      [(38,(1:ℚ))],
    [(35,(1:ℚ))],
    [(38,(1:ℚ))],
    [(29,(1:ℚ))],
    [(26,(1:ℚ))],
    [(29,(1:ℚ))],
    [(20,(1:ℚ))],
    [(17,(1:ℚ))],
    [(20,(1:ℚ))],
    [(11,(1:ℚ))],
    [(8,(1:ℚ))],
    [(11,(1:ℚ))],
    [(4,(1:ℚ))],
    [(1,(1:ℚ))],
    [(4,(1:ℚ))],
    [(11,(1:ℚ))],
    [(8,(1:ℚ))],
    [(11,(1:ℚ))],
    [(20,(1:ℚ))],
    [(17,(1:ℚ))],
    [(20,(1:ℚ))],
    [(29,(1:ℚ))],
    [(26,(1:ℚ))],
    [(29,(1:ℚ))],
    [(38,(1:ℚ))],
    [(35,(1:ℚ))],
    [(38,(1:ℚ))]
    ],
    ![
      [(40,(-1:ℚ))],
    [],
    [(40,(1:ℚ))],
    [(31,(-1:ℚ))],
    [],
    [(31,(1:ℚ))],
    [(22,(-1:ℚ))],
    [],
    [(22,(1:ℚ))],
    [(13,(-1:ℚ))],
    [],
    [(13,(1:ℚ))],
    [(6,(-1:ℚ))],
    [],
    [(6,(1:ℚ))],
    [(13,(-1:ℚ))],
    [],
    [(13,(1:ℚ))],
    [(22,(-1:ℚ))],
    [],
    [(22,(1:ℚ))],
    [(31,(-1:ℚ))],
    [],
    [(31,(1:ℚ))],
    [(40,(-1:ℚ))],
    [],
    [(40,(1:ℚ))]
    ],
    ![
      [(42,(-1:ℚ))],
    [(41,(-1:ℚ))],
    [(42,(-1:ℚ))],
    [(33,(-1:ℚ))],
    [(32,(-1:ℚ))],
    [(33,(-1:ℚ))],
    [(24,(-1:ℚ))],
    [(23,(-1:ℚ))],
    [(24,(-1:ℚ))],
    [(15,(-1:ℚ))],
    [(14,(-1:ℚ))],
    [(15,(-1:ℚ))],
    [],
    [],
    [],
    [(15,(1:ℚ))],
    [(14,(1:ℚ))],
    [(15,(1:ℚ))],
    [(24,(1:ℚ))],
    [(23,(1:ℚ))],
    [(24,(1:ℚ))],
    [(33,(1:ℚ))],
    [(32,(1:ℚ))],
    [(33,(1:ℚ))],
    [(42,(1:ℚ))],
    [(41,(1:ℚ))],
    [(42,(1:ℚ))]
    ],
    ![
      [(39,(1:ℚ))],
    [(36,(1:ℚ))],
    [(39,(1:ℚ))],
    [(30,(1:ℚ))],
    [(27,(1:ℚ))],
    [(30,(1:ℚ))],
    [(21,(1:ℚ))],
    [(18,(1:ℚ))],
    [(21,(1:ℚ))],
    [(12,(1:ℚ))],
    [(9,(1:ℚ))],
    [(12,(1:ℚ))],
    [(5,(1:ℚ))],
    [(2,(1:ℚ))],
    [(5,(1:ℚ))],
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
    ]
  ]
def comb (a : Need) : List (Fin 43×ℚ) :=
  coverTables ⟨(needIndex a)%5,Nat.mod_lt _ (by decide)⟩
    ⟨(a.i*3+a.j)%27,Nat.mod_lt _ (by decide)⟩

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
  ⟨0,0,1,1,0,0,1⟩,
  ⟨0,1,1,1,0,0,1⟩,
  ⟨0,2,1,1,0,0,1⟩,
  ⟨1,0,1,1,0,0,1⟩,
  ⟨1,1,1,1,0,0,1⟩,
  ⟨1,2,1,1,0,0,1⟩,
  ⟨2,0,1,1,0,0,1⟩,
  ⟨2,1,1,1,0,0,1⟩,
  ⟨2,2,1,1,0,0,1⟩,
  ⟨3,0,1,1,0,0,1⟩,
  ⟨3,1,1,1,0,0,1⟩,
  ⟨3,2,1,1,0,0,1⟩,
  ⟨4,0,1,1,0,0,1⟩
]
private def coverChunk1 : List Need := [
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
  ⟨6,1,1,1,0,1,0⟩,
  ⟨6,2,1,1,0,1,0⟩,
  ⟨7,0,1,1,0,1,0⟩,
  ⟨7,1,1,1,0,1,0⟩,
  ⟨7,2,1,1,0,1,0⟩,
  ⟨8,0,1,1,0,1,0⟩,
  ⟨8,1,1,1,0,1,0⟩
]
private def coverChunk2 : List Need := [
  ⟨8,2,1,1,0,1,0⟩,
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
  ⟨3,2,1,2,0,0,0⟩
]
private def coverChunk3 : List Need := [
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
  ⟨8,2,1,2,0,0,0⟩
]
private theorem coverPart0 : coverChunk0.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 9 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart1 : coverChunk1.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 9 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart2 : coverChunk2.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 9 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart3 : coverChunk3.all (fun a : Need => decide (∀ j : Fin 48,(intEntry 9 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
theorem exactCover_ok : homogeneousCoverCheck 9 3 2 1 cols rowMatrix comb=true := by
  unfold homogeneousCoverCheck
  rw [show needs 9 3 5 2 1 = coverChunk0 ++ (coverChunk1 ++ (coverChunk2 ++ (coverChunk3))) from by decide +kernel]
  simp only [List.all_append, coverPart0, coverPart1, coverPart2, coverPart3]; rfl


def pivot : Fin 43 ⊕ Fin 5 ≃ Fin 48 := finSumFinEquiv

def invRows : List (List ℕ) := [
  [555,948,138,252,967,75,362,1008,48,436,158,999,614,156,585,411,646,564,127,936,187,556,234,493,967,314,72,589,151,233,836,582,349,916,938,474,608,357,789,797,997,359,274],
  [292,726,244,640,626,18,748,525,310,230,586,454,308,11,1,269,880,237,223,759,190,483,165,680,217,585,41,444,857,390,368,731,308,535,914,435,907,550,106,277,562,355,193],
  [207,638,180,926,946,680,69,617,322,548,694,490,35,164,22,449,342,3,105,330,806,269,746,430,346,373,465,195,935,803,171,858,229,413,728,124,232,263,465,242,681,202,25],
  [533,336,842,577,348,515,256,166,262,223,25,455,606,530,153,784,257,143,70,67,525,549,949,282,854,705,626,251,316,289,970,1006,834,870,223,821,413,602,649,162,942,180,780],
  [636,358,703,116,998,405,611,112,67,612,701,539,977,803,816,998,698,527,302,259,911,864,15,540,32,1005,823,590,890,110,148,719,303,760,200,124,141,730,803,1,833,853,314],
  [546,8,272,403,248,831,246,149,568,144,492,744,916,718,616,950,666,59,979,982,436,585,916,313,501,743,183,127,713,167,725,553,963,722,615,911,815,946,556,459,605,133,337],
  [1007,307,1008,97,546,911,593,1002,350,792,886,91,166,0,109,300,395,916,839,311,117,706,292,455,105,749,426,368,916,508,623,39,916,695,570,987,221,945,824,605,730,800,496],
  [683,198,305,614,362,127,828,371,450,418,318,561,54,164,944,1006,800,828,360,110,488,842,895,777,448,619,528,147,787,679,30,103,673,759,528,224,679,129,942,151,902,294,755],
  [111,575,64,715,222,365,298,543,413,179,241,456,160,918,42,240,618,905,350,919,878,391,775,450,362,633,48,921,487,714,786,352,169,653,713,973,254,13,11,618,25,841,412],
  [122,110,65,891,425,696,429,146,559,151,633,431,883,811,672,689,439,941,636,664,238,438,733,25,192,254,448,470,582,409,508,133,146,848,958,74,522,491,965,541,648,136,72],
  [86,499,321,675,543,138,297,609,632,192,514,106,153,31,782,748,67,957,855,835,233,615,736,568,984,775,42,594,557,840,805,119,1005,910,960,974,171,626,265,542,420,47,972],
  [561,827,699,324,589,478,887,67,304,719,582,815,289,411,983,192,800,809,433,825,189,758,611,136,397,168,455,170,575,448,20,65,562,821,163,63,397,100,906,953,185,723,24],
  [265,765,428,377,314,758,986,647,875,761,14,23,91,880,270,724,959,426,143,648,343,0,317,739,867,247,80,788,899,717,364,791,551,592,236,328,355,873,306,228,846,974,708],
  [430,311,247,262,80,705,667,135,666,42,614,460,15,792,880,687,184,711,171,476,460,603,127,894,584,636,357,401,806,418,516,365,706,595,842,727,224,981,428,791,352,163,372],
  [428,1008,948,538,659,928,771,529,891,813,372,54,893,133,105,734,163,579,612,840,170,907,742,127,796,696,236,113,896,905,399,773,736,529,270,700,292,576,974,895,427,420,839],
  [341,486,432,546,110,884,747,879,835,366,99,76,227,509,327,888,528,312,139,864,238,220,205,484,501,62,571,233,350,606,267,311,643,305,511,397,332,684,719,108,33,389,485],
  [112,839,271,509,968,828,911,953,645,510,524,450,669,861,399,355,211,652,2,99,915,164,878,930,501,127,391,197,423,444,369,184,657,215,735,666,999,425,351,954,274,365,136],
  [740,318,986,664,859,912,989,716,819,448,327,339,643,872,205,450,334,659,904,821,610,607,877,989,563,895,844,700,481,761,780,35,636,169,304,880,234,111,231,501,461,527,857],
  [16,984,397,926,696,330,771,750,466,791,971,880,781,85,510,356,985,806,233,908,671,461,636,116,718,122,588,795,41,774,711,956,284,259,86,674,629,98,495,59,338,10,656],
  [509,522,832,222,585,813,45,825,416,876,939,960,343,311,670,106,20,25,498,608,783,797,238,406,77,172,827,970,444,3,396,329,686,411,96,281,177,14,832,539,16,423,499],
  [272,779,683,638,382,18,745,172,235,467,542,568,681,620,874,648,543,885,572,826,939,192,113,1002,309,968,237,336,187,391,532,79,992,353,616,585,704,3,592,129,749,57,75],
  [246,60,400,183,991,438,579,219,1008,51,57,54,120,747,147,902,929,142,382,826,942,710,73,161,34,656,615,848,637,8,693,712,553,831,44,476,413,915,126,314,59,777,917],
  [863,599,190,405,147,88,104,581,158,477,388,1002,78,643,103,17,846,303,557,766,601,643,705,203,122,844,916,198,126,383,802,589,983,988,726,934,99,15,72,389,313,816,359],
  [226,764,501,984,930,259,680,897,667,115,822,172,229,1001,27,214,190,179,336,943,308,97,260,937,912,666,200,67,352,575,93,787,17,666,117,921,575,357,352,246,962,697,254],
  [448,675,484,299,621,815,515,691,858,860,604,60,273,759,969,800,384,4,105,877,456,39,846,653,32,794,77,295,830,734,515,94,953,490,117,544,981,926,518,762,927,241,953],
  [913,73,362,990,931,169,674,128,156,842,62,27,268,402,264,672,412,809,836,428,468,315,393,29,184,546,775,941,535,654,586,601,67,372,923,105,817,374,632,652,614,699,320],
  [598,710,884,506,609,256,980,429,803,971,618,155,616,77,877,192,563,393,915,862,131,688,507,846,877,760,861,148,322,458,253,864,668,584,985,367,211,35,123,479,0,744,478],
  [161,46,803,591,495,548,466,387,360,44,360,645,574,266,166,209,997,897,417,791,215,238,491,519,681,676,674,641,304,259,867,629,951,399,146,564,699,332,669,514,92,20,785],
  [360,776,37,452,287,378,32,353,450,129,820,414,544,758,722,944,949,21,552,398,557,878,603,58,473,799,583,776,872,200,43,632,450,881,791,161,408,457,621,94,102,943,959],
  [537,443,218,894,707,398,394,47,130,501,473,724,400,900,795,155,344,6,15,655,294,633,1004,328,290,525,192,341,801,708,663,1005,204,848,893,873,407,462,270,883,525,457,815],
  [938,543,339,851,630,253,10,401,1002,273,390,305,613,40,329,452,88,547,806,218,115,988,691,975,890,538,677,931,717,651,746,873,615,471,750,746,178,80,315,1001,601,499,82],
  [232,958,255,823,783,173,254,394,873,952,709,288,804,649,13,141,726,875,196,38,383,892,908,128,716,73,94,74,561,14,476,1001,236,722,757,582,361,325,296,260,199,840,821],
  [691,763,72,857,637,110,620,639,432,32,192,343,256,577,13,506,382,228,247,281,273,15,998,709,395,35,144,529,648,0,335,592,957,524,653,288,680,166,234,243,164,711,978],
  [768,450,301,277,37,847,676,421,970,433,776,257,292,525,881,933,107,428,603,778,295,161,189,938,572,399,795,773,228,989,288,855,207,911,521,616,515,625,669,977,578,43,97],
  [194,486,547,151,872,539,161,612,295,14,986,543,735,330,710,786,203,923,156,962,466,96,960,979,473,936,143,384,73,671,437,175,439,113,285,202,861,548,87,362,548,112,425],
  [858,1003,19,272,611,188,94,217,917,562,718,236,390,726,234,84,220,96,588,44,371,766,772,301,73,761,273,747,952,357,130,176,776,388,361,323,553,998,142,746,91,186,53],
  [125,196,496,767,146,375,57,593,440,372,602,487,413,443,752,728,533,536,852,420,476,487,916,113,851,581,265,506,574,187,870,403,527,914,230,621,50,629,532,615,501,376,771],
  [811,787,737,269,902,24,480,655,342,900,660,502,169,996,307,830,980,565,998,734,634,194,666,481,296,740,119,316,408,322,901,232,663,839,680,692,347,222,289,354,754,85,538],
  [998,1006,800,525,776,509,712,742,804,716,228,799,466,937,279,524,407,199,365,13,777,591,948,455,401,429,89,661,235,549,493,578,492,144,624,523,227,584,238,477,776,450,179],
  [397,337,671,410,258,488,1008,713,2,89,723,502,998,935,609,619,1007,632,903,851,306,1001,880,808,540,514,479,440,598,603,651,594,406,763,664,19,722,725,397,552,685,78,513],
  [980,423,63,482,19,574,219,736,753,154,486,226,545,349,421,789,528,183,675,629,91,839,621,637,888,352,692,480,112,952,519,921,447,241,295,199,53,461,867,118,188,102,274],
  [877,158,590,900,192,27,247,556,41,974,369,172,405,638,638,157,450,892,576,621,174,610,729,49,784,472,713,892,174,77,174,608,850,379,652,47,158,150,432,463,948,32,180],
  [645,279,889,706,733,354,362,837,269,930,768,140,742,854,394,253,988,43,372,702,296,958,367,522,412,715,610,855,1003,421,472,477,407,316,758,540,337,861,127,234,221,483,589]
]
def bCols : List (List ℕ) := [
  [1,0,1,1,0,1,0,1,0,1,1,0,1,0,0,0,1,0,1,1,0,1,0,0,0,1,0,1,1,0,1,0,0,0,1,0,1,1,0,1,0,0,0],
  [0,0,0,0,0,0,0,4,0,4,4,0,4,0,4,4,16,0,16,16,0,16,0,8,8,36,0,36,36,0,36,0,12,12,64,0,64,64,0,64,0,16,16],
  [0,0,0,0,0,0,0,16,0,16,16,0,16,0,32,32,256,0,256,256,0,256,0,256,256,287,0,287,287,0,287,0,864,864,60,0,60,60,0,60,0,30,30],
  [0,0,0,0,0,0,0,64,0,64,64,0,64,0,192,192,60,0,60,60,0,60,0,90,90,242,0,242,242,0,242,0,242,242,813,0,813,813,0,813,0,862,862],
  [0,0,0,0,0,0,0,256,0,256,256,0,256,0,15,15,960,0,960,960,0,960,0,911,911,640,0,640,640,0,640,0,517,517,573,0,573,573,0,573,0,573,573],
  [0,0,0,0,0,0,0,15,0,15,15,0,15,0,75,75,225,0,225,225,0,225,0,58,58,842,0,842,842,0,842,0,58,58,348,0,348,348,0,348,0,435,435],
  [0,0,0,4,0,4,4,0,0,0,4,0,4,4,0,0,0,0,0,4,0,4,4,0,0,0,0,0,4,0,4,4,0,0,0,0,0,4,0,4,4,0,0],
  [0,0,0,0,0,0,0,0,0,0,16,0,16,16,0,16,0,0,0,64,0,64,64,0,32,0,0,0,144,0,144,144,0,48,0,0,0,256,0,256,256,0,64],
  [469,1,938,270,1,540,0,675,1,341,167,1,334,0,0,0,668,1,327,675,1,341,0,0,0,689,1,369,160,1,320,0,0,0,542,1,75,738,1,467,0,0,0],
  [0,0,0,0,0,0,0,682,4,355,668,4,327,0,682,668,598,16,187,710,16,411,0,299,355,588,36,167,715,36,421,0,196,911,382,64,764,818,64,627,0,600,709],
  [0,0,0,0,0,0,0,710,16,411,654,16,299,0,411,299,487,256,974,261,256,522,0,487,261,988,287,967,515,287,21,0,995,7,232,60,464,893,60,777,0,116,951],
  [0,0,0,0,0,0,0,822,64,635,598,64,187,0,448,785,729,60,449,140,60,280,0,589,210,253,242,506,378,242,756,0,253,378,722,813,435,648,813,287,0,37,486],
  [0,0,0,0,0,0,0,261,256,522,374,256,748,0,35,487,565,960,121,222,960,444,0,121,444,27,640,54,491,640,982,0,36,991,803,573,597,103,573,206,0,803,103],
  [0,0,0,0,0,0,0,35,15,70,487,15,974,0,175,417,968,225,927,525,225,41,0,402,808,972,842,935,523,842,37,0,611,199,942,348,875,538,348,67,0,673,168],
  [0,0,0,71,4,142,71,0,0,0,668,4,327,668,0,0,0,0,0,682,4,355,682,0,0,0,0,0,640,4,271,640,0,0,0,0,0,934,4,859,934,0,0],
  [0,0,0,0,0,0,0,0,0,0,654,16,299,654,0,654,0,0,0,822,64,635,822,0,411,0,0,0,842,144,675,842,0,617,0,0,0,245,256,490,245,0,818],
  [1008,938,1005,252,540,1008,0,566,341,246,646,334,566,0,0,0,246,327,984,566,341,246,0,0,0,491,369,955,375,320,491,0,0,0,145,75,580,793,467,145,0,0,0],
  [0,0,0,0,0,0,0,246,355,984,566,327,246,0,246,566,909,187,609,984,411,909,0,959,492,523,167,74,383,421,523,0,847,464,199,764,796,302,627,199,0,302,580],
  [0,0,0,0,0,0,0,984,411,909,246,299,984,0,959,492,418,974,663,609,522,418,0,418,609,666,967,646,671,21,666,0,444,111,628,464,494,157,777,628,0,314,583],
  [0,0,0,0,0,0,0,909,635,609,984,187,909,0,709,934,634,449,518,663,280,634,0,951,490,769,506,49,949,756,769,0,769,949,841,435,337,967,287,841,0,883,473],
  [0,0,0,0,0,0,0,609,522,418,909,748,609,0,418,609,54,121,216,518,444,54,0,108,27,441,54,755,867,982,441,0,588,147,347,597,379,339,206,347,0,347,339],
  [0,0,0,0,0,0,0,418,70,663,609,974,418,0,72,18,864,927,429,216,41,864,0,142,540,741,935,946,942,37,741,0,226,561,10,875,40,507,67,10,0,517,886],
  [0,0,0,1008,142,1005,1008,0,0,0,566,327,246,566,0,0,0,0,0,246,355,984,246,0,0,0,0,0,491,271,955,491,0,0,0,0,0,145,859,580,145,0,0],
  [0,0,0,0,0,0,0,0,0,0,246,299,984,246,0,246,0,0,0,909,635,609,909,0,959,0,0,0,523,675,74,523,0,847,0,0,0,199,490,796,199,0,302],
  [540,1006,284,437,756,469,0,648,689,139,928,929,361,0,0,0,870,738,906,648,689,139,0,0,0,284,464,254,469,116,725,0,0,0,897,435,113,14,361,112,0,0,0],
  [0,0,0,0,0,0,0,574,738,556,685,689,435,0,574,685,803,709,370,278,934,206,0,906,139,134,560,63,740,140,875,0,381,583,904,597,169,896,906,105,0,226,224],
  [0,0,0,0,0,0,0,278,934,206,722,738,731,0,556,435,740,245,875,412,818,269,0,740,412,788,989,250,406,1004,221,0,189,607,343,875,726,840,471,666,0,676,420],
  [0,0,0,0,0,0,0,103,709,824,870,934,906,0,309,592,741,893,883,538,980,268,0,607,807,116,289,928,490,829,893,0,116,490,763,505,50,283,883,246,0,320,969],
  [0,0,0,0,0,0,0,412,818,269,453,709,597,0,639,803,757,162,2,536,545,252,0,505,63,140,314,111,487,583,869,0,523,313,400,32,173,959,8,609,0,400,959],
  [0,0,0,0,0,0,0,639,245,67,803,818,370,0,168,988,4,574,32,504,648,1005,0,10,251,1004,205,969,379,808,5,0,328,968,375,30,982,836,512,634,0,721,36],
  [0,0,0,739,1006,867,739,0,0,0,685,689,435,685,0,0,0,0,0,574,738,556,574,0,0,0,0,0,867,464,882,867,0,0,0,0,0,56,435,448,56,0,0],
  [0,0,0,0,0,0,0,0,0,0,722,738,731,722,0,722,0,0,0,103,709,824,103,0,556,0,0,0,942,560,473,942,0,314,0,0,0,557,597,420,557,0,896],
  [1,142,16,946,739,1,0,503,574,985,599,685,503,0,0,0,985,453,625,503,574,985,0,0,0,939,127,898,374,867,939,0,0,0,845,561,403,242,56,845,0,0,0],
  [0,0,0,0,0,0,0,1003,278,913,378,722,1003,0,1003,378,625,185,919,985,103,625,0,817,997,507,536,40,347,942,507,0,169,452,603,589,567,353,557,603,0,403,845],
  [0,0,0,0,0,0,0,985,103,625,503,870,985,0,961,1006,919,942,578,625,639,919,0,919,625,90,125,431,384,615,90,0,60,256,250,363,973,394,333,250,0,125,197],
  [0,0,0,0,0,0,0,913,412,482,1003,453,913,0,721,991,578,946,167,919,134,578,0,867,874,213,464,381,707,951,213,0,213,707,865,25,723,1000,123,865,0,901,750],
  [0,0,0,0,0,0,0,625,639,919,985,803,625,0,482,913,167,1,654,578,126,167,0,334,147,605,560,599,227,939,605,0,134,639,874,591,867,433,809,874,0,874,433],
  [0,0,0,0,0,0,0,482,538,649,913,185,482,0,392,529,654,16,374,167,1007,654,0,626,922,591,989,375,100,507,591,0,985,503,441,491,1002,469,317,441,0,299,334],
  [0,0,0,757,938,4,757,0,0,0,378,722,1003,378,0,0,0,0,0,1003,278,913,1003,0,0,0,0,0,487,441,729,487,0,0,0,0,0,968,224,353,968,0,0],
  [0,0,0,0,0,0,0,0,0,0,503,870,985,503,0,503,0,0,0,913,412,482,913,0,961,0,0,0,379,741,10,379,0,799,0,0,0,403,210,394,403,0,353],
  [469,5,882,143,694,540,0,501,497,897,142,977,508,0,0,0,112,889,557,501,497,897,0,0,0,202,659,410,309,861,807,0,0,0,913,189,964,3,201,96,0,0,0],
  [0,0,0,0,0,0,0,995,979,561,568,881,14,0,995,568,783,98,840,953,889,226,0,896,981,209,517,634,25,726,800,0,406,681,919,997,147,192,756,90,0,482,48],
  [0,0,0,0,0,0,0,953,889,226,254,497,56,0,897,508,420,559,323,113,98,589,0,420,113,461,450,626,900,911,548,0,980,600,294,241,327,180,961,715,0,147,90]
]
def inverse : Matrix (Fin 43) (Fin 43) (ZMod 1009) :=
  matrixOfRows invRows
private theorem invRows_ok : rowsOK 1009 43 43 invRows = true := by decide +kernel
private theorem bCols_ok : rowsOK 1009 43 43 bCols = true := by decide +kernel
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
theorem inverse_ok : inverse * reduceMat 1009 (pivotBlock rowMatrix pivot) = 1 := by
  change matrixOfRows (p := 1009) (R := 43) invRows * reduceMat 1009 (pivotBlock rowMatrix pivot) = 1
  have hbOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 43) bCols_ok
  have hb : reduceMat 1009 (pivotBlock rowMatrix pivot) = matrixOfCols (p := 1009) (R := 43) bCols := by
    apply eq_matrixOfCols (p := 1009) (R := 43) _ bCols hbOK.1 hbOK.2.1 hbOK.2.2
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
  rw [hb]
  have hinOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 43) invRows_ok
  have hchk : ∀ i : Fin 43, checkCols 1009 i.val (invRows.getD i.val []) 0 bCols = true := by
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
  exact inverse_of_checks (p := 1009) (R := 43) (by decide) invRows bCols
    hinOK.1 hinOK.2.1 hinOK.2.2 hbOK.1 hbOK.2.1 hbOK.2.2 hchk


def uRowsMod : List (List ℕ) := [
  [1,0,0,0,0,0,0,0,469,0,0,0,0,0,0,0,1008,0,0,0,0,0,0,0,540,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,469,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,938,0,0,0,0,0,0,0,1006,0,0,0,0,0,0,0,142,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,0,938,0,0,0,0,0,0,0,1005,0,0,0,0,0,0,0,284,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,882,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,4,0,270,0,0,0,0,0,71,0,252,0,0,0,0,0,1008,0,437,0,0,0,0,0,739,0,946,0,0,0,0,0,757,0,143,0,0,0,0,0,572,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,4,0,540,0,0,0,0,0,142,0,756,0,0,0,0,0,1006,0,739,0,0,0,0,0,938,0,694,0,0,0,0,0,758,0],
  [1,0,0,0,0,0,4,0,540,0,0,0,0,0,142,0,1008,0,0,0,0,0,1005,0,469,0,0,0,0,0,867,0,1,0,0,0,0,0,4,0,540,0,0,0,0,0,142,0],
  [0,0,0,0,0,0,4,0,0,0,0,0,0,0,71,0,0,0,0,0,0,0,1008,0,0,0,0,0,0,0,739,0,0,0,0,0,0,0,757,0,0,0,0,0,0,0,572,0],
  [1,4,16,64,256,15,0,0,675,682,710,822,261,35,0,0,566,246,984,909,609,418,0,0,648,574,278,103,412,639,0,0,503,1003,985,913,625,482,0,0,501,995,953,785,113,452,0,0],
  [0,0,0,0,0,0,0,0,1,4,16,64,256,15,0,0,341,355,411,635,522,70,0,0,689,738,934,709,818,245,0,0,574,278,103,412,639,538,0,0,497,979,889,529,98,392,0,0],
  [1,4,16,64,256,15,0,0,341,355,411,635,522,70,0,0,246,984,909,609,418,663,0,0,139,556,206,824,269,67,0,0,985,913,625,482,919,649,0,0,897,561,226,904,589,338,0,0],
  [1,4,16,64,256,15,4,16,167,668,654,598,374,487,668,654,646,566,246,984,909,609,566,246,928,685,722,870,453,803,685,722,599,378,503,1003,985,913,378,503,142,568,254,7,28,112,568,254],
  [0,0,0,0,0,0,0,0,1,4,16,64,256,15,4,16,334,327,299,187,748,974,327,299,929,689,738,934,709,818,689,738,685,722,870,453,803,185,722,870,977,881,497,979,889,529,881,497],
  [1,4,16,64,256,15,4,16,334,327,299,187,748,974,327,299,566,246,984,909,609,418,246,984,361,435,731,906,597,370,435,731,503,1003,985,913,625,482,1003,985,508,14,56,224,896,557,14,56],
  [0,0,0,0,0,0,4,16,0,0,0,0,0,0,668,654,0,0,0,0,0,0,566,246,0,0,0,0,0,0,685,722,0,0,0,0,0,0,378,503,0,0,0,0,0,0,568,254],
  [0,4,32,192,15,75,0,0,0,682,411,448,35,175,0,0,0,246,959,709,418,72,0,0,0,574,556,309,639,168,0,0,0,1003,961,721,482,392,0,0,0,995,897,337,452,242,0,0],
  [0,4,32,192,15,75,0,16,0,668,299,785,487,417,0,654,0,566,492,934,609,18,0,246,0,685,435,592,803,988,0,722,0,378,1006,991,913,529,0,503,0,568,508,21,112,560,0,254],
  [1,16,256,60,960,225,0,0,668,598,487,729,565,968,0,0,246,909,418,634,54,864,0,0,870,803,740,741,757,4,0,0,985,625,919,578,167,654,0,0,112,783,420,666,566,984,0,0],
  [0,0,0,0,0,0,0,0,1,16,256,60,960,225,0,0,327,187,974,449,121,927,0,0,738,709,245,893,162,574,0,0,453,185,942,946,1,16,0,0,889,98,559,872,835,243,0,0],
  [1,16,256,60,960,225,0,0,327,187,974,449,121,927,0,0,984,609,663,518,216,429,0,0,906,370,875,883,2,32,0,0,625,919,578,167,654,374,0,0,557,840,323,123,959,209,0,0],
  [1,16,256,60,960,225,4,64,675,710,261,140,222,525,682,822,566,984,609,663,518,216,246,909,648,278,412,538,536,504,574,103,503,985,625,919,578,167,1003,913,501,953,113,799,676,726,995,785],
  [0,0,0,0,0,0,0,0,1,16,256,60,960,225,4,64,341,411,522,280,444,41,355,635,689,934,818,980,545,648,738,709,574,103,639,134,126,1007,278,412,497,889,98,559,872,835,979,529],
  [1,16,256,60,960,225,4,64,341,411,522,280,444,41,355,635,246,909,418,634,54,864,984,609,139,206,269,268,252,1005,556,824,985,625,919,578,167,654,913,482,897,226,589,343,443,25,561,904],
  [0,0,0,0,0,0,4,64,0,0,0,0,0,0,682,822,0,0,0,0,0,0,246,909,0,0,0,0,0,0,574,103,0,0,0,0,0,0,1003,913,0,0,0,0,0,0,995,785],
  [0,8,256,90,911,58,0,0,0,299,487,589,121,402,0,0,0,959,418,951,108,142,0,0,0,906,740,607,505,10,0,0,0,817,919,867,334,626,0,0,0,896,420,999,123,442,0,0],
  [0,8,256,90,911,58,0,32,0,355,261,210,444,808,0,411,0,492,609,490,27,540,0,959,0,139,412,807,63,251,0,556,0,997,625,874,147,922,0,961,0,981,113,694,343,806,0,897],
  [1,36,287,242,640,842,0,0,689,588,988,253,27,972,0,0,491,523,666,769,441,741,0,0,284,134,788,116,140,1004,0,0,939,507,90,213,605,591,0,0,202,209,461,452,128,572,0,0],
  [0,0,0,0,0,0,0,0,1,36,287,242,640,842,0,0,369,167,967,506,54,935,0,0,464,560,989,289,314,205,0,0,127,536,125,464,560,989,0,0,659,517,450,56,1007,937,0,0],
  [1,36,287,242,640,842,0,0,369,167,967,506,54,935,0,0,955,74,646,49,755,946,0,0,254,63,250,928,111,969,0,0,898,40,431,381,599,375,0,0,410,634,626,338,60,142,0,0],
  [1,36,287,242,640,842,4,144,160,715,515,378,491,523,640,842,375,383,671,949,867,942,491,523,469,740,406,490,487,379,867,942,374,347,384,707,227,100,487,379,309,25,900,112,1005,865,227,100],
  [0,0,0,0,0,0,0,0,1,36,287,242,640,842,4,144,320,421,21,756,982,37,271,675,116,140,1004,829,583,808,464,560,867,942,615,951,939,507,441,741,861,726,911,508,126,500,417,886],
  [1,36,287,242,640,842,4,144,320,421,21,756,982,37,271,675,491,523,666,769,441,741,955,74,725,875,221,893,869,5,882,473,939,507,90,213,605,591,729,10,807,800,548,557,881,437,201,173],
  [0,0,0,0,0,0,4,144,0,0,0,0,0,0,640,842,0,0,0,0,0,0,491,523,0,0,0,0,0,0,867,942,0,0,0,0,0,0,487,379,0,0,0,0,0,0,227,100],
  [0,12,864,242,517,58,0,0,0,196,995,253,36,611,0,0,0,847,444,769,588,226,0,0,0,381,189,116,523,328,0,0,0,169,60,213,134,985,0,0,0,406,980,452,507,617,0,0],
  [0,12,864,242,517,58,0,48,0,911,7,378,991,199,0,617,0,464,111,949,147,561,0,847,0,583,607,490,313,968,0,314,0,452,256,707,639,503,0,799,0,681,600,112,331,769,0,706],
  [1,64,60,813,573,348,0,0,542,382,232,722,803,942,0,0,145,199,628,841,347,10,0,0,897,904,343,763,400,375,0,0,845,603,250,865,874,441,0,0,913,919,294,654,487,898,0,0],
  [0,0,0,0,0,0,0,0,1,64,60,813,573,348,0,0,75,764,464,435,597,875,0,0,435,597,875,505,32,30,0,0,561,589,363,25,591,491,0,0,189,997,241,289,334,187,0,0],
  [1,64,60,813,573,348,0,0,75,764,464,435,597,875,0,0,580,796,494,337,379,40,0,0,113,169,726,50,173,982,0,0,403,567,973,723,867,1002,0,0,964,147,327,748,449,484,0,0],
  [1,64,60,813,573,348,4,256,738,818,893,648,103,538,934,245,793,302,157,967,339,507,145,199,14,896,840,283,959,836,56,557,242,353,394,1000,433,469,968,403,3,192,180,421,710,35,12,768],
  [0,0,0,0,0,0,0,0,1,64,60,813,573,348,4,256,467,627,777,287,206,67,859,490,361,906,471,883,8,512,435,597,56,557,333,123,809,317,224,210,201,756,961,964,147,327,804,1006],
  [1,64,60,813,573,348,4,256,467,627,777,287,206,67,859,490,145,199,628,841,347,10,580,796,112,105,666,246,609,634,448,420,845,603,250,865,874,441,353,394,96,90,715,355,522,111,384,360],
  [0,0,0,0,0,0,4,256,0,0,0,0,0,0,934,245,0,0,0,0,0,0,145,199,0,0,0,0,0,0,56,557,0,0,0,0,0,0,968,403,0,0,0,0,0,0,12,768],
  [0,16,30,862,573,435,0,0,0,600,116,37,803,673,0,0,0,302,314,883,347,517,0,0,0,226,676,320,400,721,0,0,0,403,125,901,874,299,0,0,0,482,147,995,487,618,0,0],
  [0,16,30,862,573,435,0,64,0,709,951,486,103,168,0,818,0,580,583,473,339,886,0,302,0,224,420,969,959,36,0,896,0,845,197,750,433,334,0,353,0,48,90,568,710,296,0,192]
]
private theorem uRowsOK : rowsOK 1009 43 48 uRowsMod = true := by decide +kernel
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
theorem rowMatrix_eq : reduceMat 1009 rowMatrix = matrixOfRowsRect (p := 1009) (R := 43) (N := 48) uRowsMod := by
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 48) uRowsOK
  apply eq_matrixOfRowsRect (p := 1009) (R := 43) (N := 48) _ uRowsMod hOK.1 hOK.2.1 hOK.2.2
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
def kernel0 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (554:ZMod 1009)
    else
      (if i.val < 2 then
      (835:ZMod 1009)
    else
      (428:ZMod 1009)))
    else
      (if i.val < 4 then
      (664:ZMod 1009)
    else
      (if i.val < 5 then
      (6:ZMod 1009)
    else
      (128:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (203:ZMod 1009)
    else
      (if i.val < 8 then
      (583:ZMod 1009)
    else
      (565:ZMod 1009)))
    else
      (if i.val < 10 then
      (268:ZMod 1009)
    else
      (if i.val < 11 then
      (249:ZMod 1009)
    else
      (800:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (196:ZMod 1009)
    else
      (if i.val < 14 then
      (862:ZMod 1009)
    else
      (96:ZMod 1009)))
    else
      (if i.val < 16 then
      (471:ZMod 1009)
    else
      (if i.val < 17 then
      (96:ZMod 1009)
    else
      (368:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (397:ZMod 1009)
    else
      (if i.val < 20 then
      (938:ZMod 1009)
    else
      (380:ZMod 1009)))
    else
      (if i.val < 22 then
      (135:ZMod 1009)
    else
      (if i.val < 23 then
      (653:ZMod 1009)
    else
      (750:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (703:ZMod 1009)
    else
      (if i.val < 26 then
      (436:ZMod 1009)
    else
      (9:ZMod 1009)))
    else
      (if i.val < 28 then
      (913:ZMod 1009)
    else
      (if i.val < 29 then
      (177:ZMod 1009)
    else
      (712:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (432:ZMod 1009)
    else
      (if i.val < 32 then
      (694:ZMod 1009)
    else
      (592:ZMod 1009)))
    else
      (if i.val < 34 then
      (863:ZMod 1009)
    else
      (if i.val < 35 then
      (464:ZMod 1009)
    else
      (172:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (974:ZMod 1009)
    else
      (if i.val < 38 then
      (692:ZMod 1009)
    else
      (754:ZMod 1009)))
    else
      (if i.val < 40 then
      (603:ZMod 1009)
    else
      (if i.val < 41 then
      (196:ZMod 1009)
    else
      (86:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (12:ZMod 1009)
    else
      (if i.val < 44 then
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals0 : List ℕ := [554,835,428,664,6,128,203,583,565,268,249,800,196,862,96,471,96,368,397,938,380,135,653,750,703,436,9,913,177,712,432,694,592,863,464,172,974,692,754,603,196,86,12,1,0,0,0,0]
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
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 43) (N := 48) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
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
def kernel1 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (224:ZMod 1009)
    else
      (if i.val < 2 then
      (520:ZMod 1009)
    else
      (890:ZMod 1009)))
    else
      (if i.val < 4 then
      (891:ZMod 1009)
    else
      (if i.val < 5 then
      (771:ZMod 1009)
    else
      (416:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (105:ZMod 1009)
    else
      (if i.val < 8 then
      (187:ZMod 1009)
    else
      (96:ZMod 1009)))
    else
      (if i.val < 10 then
      (48:ZMod 1009)
    else
      (if i.val < 11 then
      (99:ZMod 1009)
    else
      (755:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (269:ZMod 1009)
    else
      (if i.val < 14 then
      (392:ZMod 1009)
    else
      (943:ZMod 1009)))
    else
      (if i.val < 16 then
      (634:ZMod 1009)
    else
      (if i.val < 17 then
      (33:ZMod 1009)
    else
      (445:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (261:ZMod 1009)
    else
      (if i.val < 20 then
      (532:ZMod 1009)
    else
      (828:ZMod 1009)))
    else
      (if i.val < 22 then
      (2:ZMod 1009)
    else
      (if i.val < 23 then
      (365:ZMod 1009)
    else
      (392:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (528:ZMod 1009)
    else
      (if i.val < 26 then
      (380:ZMod 1009)
    else
      (325:ZMod 1009)))
    else
      (if i.val < 28 then
      (843:ZMod 1009)
    else
      (if i.val < 29 then
      (100:ZMod 1009)
    else
      (780:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (894:ZMod 1009)
    else
      (if i.val < 32 then
      (588:ZMod 1009)
    else
      (348:ZMod 1009)))
    else
      (if i.val < 34 then
      (202:ZMod 1009)
    else
      (if i.val < 35 then
      (113:ZMod 1009)
    else
      (468:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (789:ZMod 1009)
    else
      (if i.val < 38 then
      (929:ZMod 1009)
    else
      (269:ZMod 1009)))
    else
      (if i.val < 40 then
      (266:ZMod 1009)
    else
      (if i.val < 41 then
      (973:ZMod 1009)
    else
      (255:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (516:ZMod 1009)
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals1 : List ℕ := [224,520,890,891,771,416,105,187,96,48,99,755,269,392,943,634,33,445,261,532,828,2,365,392,528,380,325,843,100,780,894,588,348,202,113,468,789,929,269,266,973,255,516,0,1,0,0,0]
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
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 43) (N := 48) _ kernel1 uRowsMod kerVals1 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals1_eq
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
def kernel2 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (943:ZMod 1009)
    else
      (if i.val < 2 then
      (989:ZMod 1009)
    else
      (613:ZMod 1009)))
    else
      (if i.val < 4 then
      (489:ZMod 1009)
    else
      (if i.val < 5 then
      (503:ZMod 1009)
    else
      (221:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (889:ZMod 1009)
    else
      (if i.val < 8 then
      (599:ZMod 1009)
    else
      (477:ZMod 1009)))
    else
      (if i.val < 10 then
      (417:ZMod 1009)
    else
      (if i.val < 11 then
      (387:ZMod 1009)
    else
      (423:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (129:ZMod 1009)
    else
      (if i.val < 14 then
      (875:ZMod 1009)
    else
      (367:ZMod 1009)))
    else
      (if i.val < 16 then
      (62:ZMod 1009)
    else
      (if i.val < 17 then
      (652:ZMod 1009)
    else
      (298:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (628:ZMod 1009)
    else
      (if i.val < 20 then
      (52:ZMod 1009)
    else
      (310:ZMod 1009)))
    else
      (if i.val < 22 then
      (434:ZMod 1009)
    else
      (if i.val < 23 then
      (59:ZMod 1009)
    else
      (416:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (63:ZMod 1009)
    else
      (if i.val < 26 then
      (188:ZMod 1009)
    else
      (770:ZMod 1009)))
    else
      (if i.val < 28 then
      (639:ZMod 1009)
    else
      (if i.val < 29 then
      (817:ZMod 1009)
    else
      (306:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (307:ZMod 1009)
    else
      (if i.val < 32 then
      (185:ZMod 1009)
    else
      (971:ZMod 1009)))
    else
      (if i.val < 34 then
      (194:ZMod 1009)
    else
      (if i.val < 35 then
      (916:ZMod 1009)
    else
      (292:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (224:ZMod 1009)
    else
      (if i.val < 38 then
      (946:ZMod 1009)
    else
      (445:ZMod 1009)))
    else
      (if i.val < 40 then
      (138:ZMod 1009)
    else
      (if i.val < 41 then
      (190:ZMod 1009)
    else
      (358:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (859:ZMod 1009)
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 46 then
      (1:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals2 : List ℕ := [943,989,613,489,503,221,889,599,477,417,387,423,129,875,367,62,652,298,628,52,310,434,59,416,63,188,770,639,817,306,307,185,971,194,916,292,224,946,445,138,190,358,859,0,0,1,0,0]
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
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 43) (N := 48) _ kernel2 uRowsMod kerVals2 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals2_eq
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
def kernel3 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (177:ZMod 1009)
    else
      (if i.val < 2 then
      (659:ZMod 1009)
    else
      (418:ZMod 1009)))
    else
      (if i.val < 4 then
      (979:ZMod 1009)
    else
      (if i.val < 5 then
      (57:ZMod 1009)
    else
      (971:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (596:ZMod 1009)
    else
      (if i.val < 8 then
      (947:ZMod 1009)
    else
      (168:ZMod 1009)))
    else
      (if i.val < 10 then
      (491:ZMod 1009)
    else
      (if i.val < 11 then
      (477:ZMod 1009)
    else
      (101:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (653:ZMod 1009)
    else
      (if i.val < 14 then
      (562:ZMod 1009)
    else
      (523:ZMod 1009)))
    else
      (if i.val < 16 then
      (888:ZMod 1009)
    else
      (if i.val < 17 then
      (368:ZMod 1009)
    else
      (75:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (187:ZMod 1009)
    else
      (if i.val < 20 then
      (520:ZMod 1009)
    else
      (982:ZMod 1009)))
    else
      (if i.val < 22 then
      (891:ZMod 1009)
    else
      (if i.val < 23 then
      (835:ZMod 1009)
    else
      (717:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (45:ZMod 1009)
    else
      (if i.val < 26 then
      (95:ZMod 1009)
    else
      (76:ZMod 1009)))
    else
      (if i.val < 28 then
      (736:ZMod 1009)
    else
      (if i.val < 29 then
      (937:ZMod 1009)
    else
      (997:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (431:ZMod 1009)
    else
      (if i.val < 32 then
      (305:ZMod 1009)
    else
      (700:ZMod 1009)))
    else
      (if i.val < 34 then
      (641:ZMod 1009)
    else
      (if i.val < 35 then
      (928:ZMod 1009)
    else
      (950:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (327:ZMod 1009)
    else
      (if i.val < 38 then
      (777:ZMod 1009)
    else
      (719:ZMod 1009)))
    else
      (if i.val < 40 then
      (451:ZMod 1009)
    else
      (if i.val < 41 then
      (474:ZMod 1009)
    else
      (902:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (354:ZMod 1009)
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
      (1:ZMod 1009)
    else
      (0:ZMod 1009)))))))
def kerVals3 : List ℕ := [177,659,418,979,57,971,596,947,168,491,477,101,653,562,523,888,368,75,187,520,982,891,835,717,45,95,76,736,937,997,431,305,700,641,928,950,327,777,719,451,474,902,354,0,0,0,1,0]
private theorem kerVals3_eq : List.ofFn (fun k : Fin 48 => (kernel3 k).val) = kerVals3 := by decide +kernel
private theorem k3row0 : dotZ (uRowsMod.getD 0 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row1 : dotZ (uRowsMod.getD 1 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row2 : dotZ (uRowsMod.getD 2 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row3 : dotZ (uRowsMod.getD 3 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row4 : dotZ (uRowsMod.getD 4 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row5 : dotZ (uRowsMod.getD 5 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row6 : dotZ (uRowsMod.getD 6 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row7 : dotZ (uRowsMod.getD 7 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row8 : dotZ (uRowsMod.getD 8 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row9 : dotZ (uRowsMod.getD 9 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row10 : dotZ (uRowsMod.getD 10 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row11 : dotZ (uRowsMod.getD 11 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row12 : dotZ (uRowsMod.getD 12 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row13 : dotZ (uRowsMod.getD 13 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row14 : dotZ (uRowsMod.getD 14 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row15 : dotZ (uRowsMod.getD 15 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row16 : dotZ (uRowsMod.getD 16 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row17 : dotZ (uRowsMod.getD 17 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row18 : dotZ (uRowsMod.getD 18 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row19 : dotZ (uRowsMod.getD 19 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row20 : dotZ (uRowsMod.getD 20 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row21 : dotZ (uRowsMod.getD 21 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row22 : dotZ (uRowsMod.getD 22 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row23 : dotZ (uRowsMod.getD 23 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row24 : dotZ (uRowsMod.getD 24 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row25 : dotZ (uRowsMod.getD 25 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row26 : dotZ (uRowsMod.getD 26 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row27 : dotZ (uRowsMod.getD 27 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row28 : dotZ (uRowsMod.getD 28 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row29 : dotZ (uRowsMod.getD 29 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row30 : dotZ (uRowsMod.getD 30 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row31 : dotZ (uRowsMod.getD 31 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row32 : dotZ (uRowsMod.getD 32 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row33 : dotZ (uRowsMod.getD 33 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row34 : dotZ (uRowsMod.getD 34 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row35 : dotZ (uRowsMod.getD 35 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row36 : dotZ (uRowsMod.getD 36 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row37 : dotZ (uRowsMod.getD 37 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row38 : dotZ (uRowsMod.getD 38 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row39 : dotZ (uRowsMod.getD 39 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row40 : dotZ (uRowsMod.getD 40 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row41 : dotZ (uRowsMod.getD 41 []) kerVals3 % 1009 = 0 := by decide +kernel
private theorem k3row42 : dotZ (uRowsMod.getD 42 []) kerVals3 % 1009 = 0 := by decide +kernel
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 43) (N := 48) _ kernel3 uRowsMod kerVals3 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals3_eq
  intro i
  fin_cases i
  · exact k3row0
  · exact k3row1
  · exact k3row2
  · exact k3row3
  · exact k3row4
  · exact k3row5
  · exact k3row6
  · exact k3row7
  · exact k3row8
  · exact k3row9
  · exact k3row10
  · exact k3row11
  · exact k3row12
  · exact k3row13
  · exact k3row14
  · exact k3row15
  · exact k3row16
  · exact k3row17
  · exact k3row18
  · exact k3row19
  · exact k3row20
  · exact k3row21
  · exact k3row22
  · exact k3row23
  · exact k3row24
  · exact k3row25
  · exact k3row26
  · exact k3row27
  · exact k3row28
  · exact k3row29
  · exact k3row30
  · exact k3row31
  · exact k3row32
  · exact k3row33
  · exact k3row34
  · exact k3row35
  · exact k3row36
  · exact k3row37
  · exact k3row38
  · exact k3row39
  · exact k3row40
  · exact k3row41
  · exact k3row42
def kernel4 : Fin 48→ZMod 1009 := fun i =>
  (if i.val < 24 then
      (if i.val < 12 then
      (if i.val < 6 then
      (if i.val < 3 then
      (if i.val < 1 then
      (990:ZMod 1009)
    else
      (if i.val < 2 then
      (229:ZMod 1009)
    else
      (34:ZMod 1009)))
    else
      (if i.val < 4 then
      (54:ZMod 1009)
    else
      (if i.val < 5 then
      (517:ZMod 1009)
    else
      (827:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (513:ZMod 1009)
    else
      (if i.val < 8 then
      (571:ZMod 1009)
    else
      (391:ZMod 1009)))
    else
      (if i.val < 10 then
      (748:ZMod 1009)
    else
      (if i.val < 11 then
      (576:ZMod 1009)
    else
      (347:ZMod 1009)))))
    else
      (if i.val < 18 then
      (if i.val < 15 then
      (if i.val < 13 then
      (661:ZMod 1009)
    else
      (if i.val < 14 then
      (744:ZMod 1009)
    else
      (610:ZMod 1009)))
    else
      (if i.val < 16 then
      (165:ZMod 1009)
    else
      (if i.val < 17 then
      (61:ZMod 1009)
    else
      (156:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (546:ZMod 1009)
    else
      (if i.val < 20 then
      (193:ZMod 1009)
    else
      (399:ZMod 1009)))
    else
      (if i.val < 22 then
      (145:ZMod 1009)
    else
      (if i.val < 23 then
      (699:ZMod 1009)
    else
      (961:ZMod 1009))))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (504:ZMod 1009)
    else
      (if i.val < 26 then
      (686:ZMod 1009)
    else
      (514:ZMod 1009)))
    else
      (if i.val < 28 then
      (253:ZMod 1009)
    else
      (if i.val < 29 then
      (941:ZMod 1009)
    else
      (474:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (992:ZMod 1009)
    else
      (if i.val < 32 then
      (839:ZMod 1009)
    else
      (845:ZMod 1009)))
    else
      (if i.val < 34 then
      (801:ZMod 1009)
    else
      (if i.val < 35 then
      (704:ZMod 1009)
    else
      (153:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (674:ZMod 1009)
    else
      (if i.val < 38 then
      (588:ZMod 1009)
    else
      (752:ZMod 1009)))
    else
      (if i.val < 40 then
      (383:ZMod 1009)
    else
      (if i.val < 41 then
      (703:ZMod 1009)
    else
      (730:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (271:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (1:ZMod 1009)))))))
def kerVals4 : List ℕ := [990,229,34,54,517,827,513,571,391,748,576,347,661,744,610,165,61,156,546,193,399,145,699,961,504,686,514,253,941,474,992,839,845,801,704,153,674,588,752,383,703,730,271,0,0,0,0,1]
private theorem kerVals4_eq : List.ofFn (fun k : Fin 48 => (kernel4 k).val) = kerVals4 := by decide +kernel
private theorem k4row0 : dotZ (uRowsMod.getD 0 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row1 : dotZ (uRowsMod.getD 1 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row2 : dotZ (uRowsMod.getD 2 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row3 : dotZ (uRowsMod.getD 3 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row4 : dotZ (uRowsMod.getD 4 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row5 : dotZ (uRowsMod.getD 5 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row6 : dotZ (uRowsMod.getD 6 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row7 : dotZ (uRowsMod.getD 7 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row8 : dotZ (uRowsMod.getD 8 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row9 : dotZ (uRowsMod.getD 9 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row10 : dotZ (uRowsMod.getD 10 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row11 : dotZ (uRowsMod.getD 11 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row12 : dotZ (uRowsMod.getD 12 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row13 : dotZ (uRowsMod.getD 13 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row14 : dotZ (uRowsMod.getD 14 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row15 : dotZ (uRowsMod.getD 15 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row16 : dotZ (uRowsMod.getD 16 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row17 : dotZ (uRowsMod.getD 17 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row18 : dotZ (uRowsMod.getD 18 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row19 : dotZ (uRowsMod.getD 19 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row20 : dotZ (uRowsMod.getD 20 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row21 : dotZ (uRowsMod.getD 21 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row22 : dotZ (uRowsMod.getD 22 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row23 : dotZ (uRowsMod.getD 23 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row24 : dotZ (uRowsMod.getD 24 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row25 : dotZ (uRowsMod.getD 25 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row26 : dotZ (uRowsMod.getD 26 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row27 : dotZ (uRowsMod.getD 27 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row28 : dotZ (uRowsMod.getD 28 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row29 : dotZ (uRowsMod.getD 29 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row30 : dotZ (uRowsMod.getD 30 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row31 : dotZ (uRowsMod.getD 31 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row32 : dotZ (uRowsMod.getD 32 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row33 : dotZ (uRowsMod.getD 33 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row34 : dotZ (uRowsMod.getD 34 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row35 : dotZ (uRowsMod.getD 35 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row36 : dotZ (uRowsMod.getD 36 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row37 : dotZ (uRowsMod.getD 37 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row38 : dotZ (uRowsMod.getD 38 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row39 : dotZ (uRowsMod.getD 39 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row40 : dotZ (uRowsMod.getD 40 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row41 : dotZ (uRowsMod.getD 41 []) kerVals4 % 1009 = 0 := by decide +kernel
private theorem k4row42 : dotZ (uRowsMod.getD 42 []) kerVals4 % 1009 = 0 := by decide +kernel
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 43) (colsLen := 48) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 43) (N := 48) _ kernel4 uRowsMod kerVals4 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals4_eq
  intro i
  fin_cases i
  · exact k4row0
  · exact k4row1
  · exact k4row2
  · exact k4row3
  · exact k4row4
  · exact k4row5
  · exact k4row6
  · exact k4row7
  · exact k4row8
  · exact k4row9
  · exact k4row10
  · exact k4row11
  · exact k4row12
  · exact k4row13
  · exact k4row14
  · exact k4row15
  · exact k4row16
  · exact k4row17
  · exact k4row18
  · exact k4row19
  · exact k4row20
  · exact k4row21
  · exact k4row22
  · exact k4row23
  · exact k4row24
  · exact k4row25
  · exact k4row26
  · exact k4row27
  · exact k4row28
  · exact k4row29
  · exact k4row30
  · exact k4row31
  · exact k4row32
  · exact k4row33
  · exact k4row34
  · exact k4row35
  · exact k4row36
  · exact k4row37
  · exact k4row38
  · exact k4row39
  · exact k4row40
  · exact k4row41
  · exact k4row42


def system : MonomialSystem 9 3 4 1009 where
  n := 5
  N := 48
  R := 43
  free := 5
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
  W := 10
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 48) :=
  topIndices Finset.univ 9 3 4 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 10
theorem top_ok : topColumns=({5,7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48)) := by decide +kernel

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
      (128:ZMod 1009)*a^10*b^2)))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (0:ZMod 1009)
    else
      (if i.val < 8 then
      (583:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (0:ZMod 1009)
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
      (421:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (875:ZMod 1009)*a^10*b^2
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (142:ZMod 1009)*a^6*b^6
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (901:ZMod 1009)*a^8*b^4)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (163:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (20:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (577:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (1000:ZMod 1009)*a^4*b^8
    else
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  128*a^10*b^2+583*a^12*b^0+421*a^8*b^4+875*a^10*b^2+142*a^6*b^6+901*a^8*b^4+163*a^4*b^8+20*a^6*b^6+577*a^2*b^10+1000*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({5,7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (128:ZMod 1009)*4^0*a^10*b^2=(128:ZMod 1009)*a^10*b^2
      rw [show (128:ZMod 1009)*4^0=128 by decide]
    · change (583:ZMod 1009)*4^0*a^12*b^0=(583:ZMod 1009)*a^12*b^0
      rw [show (583:ZMod 1009)*4^0=583 by decide]
    · change (862:ZMod 1009)*4^1*a^8*b^4=(421:ZMod 1009)*a^8*b^4
      rw [show (862:ZMod 1009)*4^1=421 by decide]
    · change (471:ZMod 1009)*4^1*a^10*b^2=(875:ZMod 1009)*a^10*b^2
      rw [show (471:ZMod 1009)*4^1=875 by decide]
    · change (135:ZMod 1009)*4^2*a^6*b^6=(142:ZMod 1009)*a^6*b^6
      rw [show (135:ZMod 1009)*4^2=142 by decide]
    · change (750:ZMod 1009)*4^2*a^8*b^4=(901:ZMod 1009)*a^8*b^4
      rw [show (750:ZMod 1009)*4^2=901 by decide]
    · change (712:ZMod 1009)*4^3*a^4*b^8=(163:ZMod 1009)*a^4*b^8
      rw [show (712:ZMod 1009)*4^3=163 by decide]
    · change (694:ZMod 1009)*4^3*a^6*b^6=(20:ZMod 1009)*a^6*b^6
      rw [show (694:ZMod 1009)*4^3=20 by decide]
    · change (692:ZMod 1009)*4^4*a^2*b^10=(577:ZMod 1009)*a^2*b^10
      rw [show (692:ZMod 1009)*4^4=577 by decide]
    · change (603:ZMod 1009)*4^4*a^4*b^8=(1000:ZMod 1009)*a^4*b^8
      rw [show (603:ZMod 1009)*4^4=1000 by decide]
    · change (0:ZMod 1009)*4^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*4^5=0 by decide]
    · change (0:ZMod 1009)*4^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*4^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (5:Fin 48)∉({7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (7:Fin 48)∉({13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (13:Fin 48)∉({15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (15:Fin 48)∉({21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (21:Fin 48)∉({23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (23:Fin 48)∉({29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (29:Fin 48)∉({31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (31:Fin 48)∉({37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (37:Fin 48)∉({39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (39:Fin 48)∉({45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (45:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec0 a b 5=(128:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 7=(583:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 13=(421:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 15=(875:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 21=(142:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 23=(901:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 29=(163:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 31=(20:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 37=(577:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 39=(1000:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 45=(0:ZMod 1009)*a^0*b^12 from rfl,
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
      (416:ZMod 1009)*a^10*b^2)))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (0:ZMod 1009)
    else
      (if i.val < 8 then
      (187:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (0:ZMod 1009)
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
      (559:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (518:ZMod 1009)*a^10*b^2
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (32:ZMod 1009)*a^6*b^6
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (218:ZMod 1009)*a^8*b^4)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (479:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (299:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (709:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (493:ZMod 1009)*a^4*b^8
    else
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  416*a^10*b^2+187*a^12*b^0+559*a^8*b^4+518*a^10*b^2+32*a^6*b^6+218*a^8*b^4+479*a^4*b^8+299*a^6*b^6+709*a^2*b^10+493*a^4*b^8
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({5,7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (416:ZMod 1009)*4^0*a^10*b^2=(416:ZMod 1009)*a^10*b^2
      rw [show (416:ZMod 1009)*4^0=416 by decide]
    · change (187:ZMod 1009)*4^0*a^12*b^0=(187:ZMod 1009)*a^12*b^0
      rw [show (187:ZMod 1009)*4^0=187 by decide]
    · change (392:ZMod 1009)*4^1*a^8*b^4=(559:ZMod 1009)*a^8*b^4
      rw [show (392:ZMod 1009)*4^1=559 by decide]
    · change (634:ZMod 1009)*4^1*a^10*b^2=(518:ZMod 1009)*a^10*b^2
      rw [show (634:ZMod 1009)*4^1=518 by decide]
    · change (2:ZMod 1009)*4^2*a^6*b^6=(32:ZMod 1009)*a^6*b^6
      rw [show (2:ZMod 1009)*4^2=32 by decide]
    · change (392:ZMod 1009)*4^2*a^8*b^4=(218:ZMod 1009)*a^8*b^4
      rw [show (392:ZMod 1009)*4^2=218 by decide]
    · change (780:ZMod 1009)*4^3*a^4*b^8=(479:ZMod 1009)*a^4*b^8
      rw [show (780:ZMod 1009)*4^3=479 by decide]
    · change (588:ZMod 1009)*4^3*a^6*b^6=(299:ZMod 1009)*a^6*b^6
      rw [show (588:ZMod 1009)*4^3=299 by decide]
    · change (929:ZMod 1009)*4^4*a^2*b^10=(709:ZMod 1009)*a^2*b^10
      rw [show (929:ZMod 1009)*4^4=709 by decide]
    · change (266:ZMod 1009)*4^4*a^4*b^8=(493:ZMod 1009)*a^4*b^8
      rw [show (266:ZMod 1009)*4^4=493 by decide]
    · change (0:ZMod 1009)*4^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*4^5=0 by decide]
    · change (0:ZMod 1009)*4^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*4^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (5:Fin 48)∉({7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (7:Fin 48)∉({13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (13:Fin 48)∉({15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (15:Fin 48)∉({21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (21:Fin 48)∉({23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (23:Fin 48)∉({29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (29:Fin 48)∉({31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (31:Fin 48)∉({37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (37:Fin 48)∉({39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (39:Fin 48)∉({45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (45:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec1 a b 5=(416:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 7=(187:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 13=(559:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 15=(518:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 21=(32:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 23=(218:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 29=(479:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 31=(299:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 37=(709:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 39=(493:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 45=(0:ZMod 1009)*a^0*b^12 from rfl,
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
      (221:ZMod 1009)*a^10*b^2)))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (0:ZMod 1009)
    else
      (if i.val < 8 then
      (599:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (0:ZMod 1009)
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
      (473:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (248:ZMod 1009)*a^10*b^2
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (890:ZMod 1009)*a^6*b^6
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (602:ZMod 1009)*a^8*b^4)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (413:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (741:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (16:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (13:ZMod 1009)*a^4*b^8
    else
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (15:ZMod 1009)*a^0*b^12
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  221*a^10*b^2+599*a^12*b^0+473*a^8*b^4+248*a^10*b^2+890*a^6*b^6+602*a^8*b^4+413*a^4*b^8+741*a^6*b^6+16*a^2*b^10+13*a^4*b^8+15*a^0*b^12
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({5,7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (221:ZMod 1009)*4^0*a^10*b^2=(221:ZMod 1009)*a^10*b^2
      rw [show (221:ZMod 1009)*4^0=221 by decide]
    · change (599:ZMod 1009)*4^0*a^12*b^0=(599:ZMod 1009)*a^12*b^0
      rw [show (599:ZMod 1009)*4^0=599 by decide]
    · change (875:ZMod 1009)*4^1*a^8*b^4=(473:ZMod 1009)*a^8*b^4
      rw [show (875:ZMod 1009)*4^1=473 by decide]
    · change (62:ZMod 1009)*4^1*a^10*b^2=(248:ZMod 1009)*a^10*b^2
      rw [show (62:ZMod 1009)*4^1=248 by decide]
    · change (434:ZMod 1009)*4^2*a^6*b^6=(890:ZMod 1009)*a^6*b^6
      rw [show (434:ZMod 1009)*4^2=890 by decide]
    · change (416:ZMod 1009)*4^2*a^8*b^4=(602:ZMod 1009)*a^8*b^4
      rw [show (416:ZMod 1009)*4^2=602 by decide]
    · change (306:ZMod 1009)*4^3*a^4*b^8=(413:ZMod 1009)*a^4*b^8
      rw [show (306:ZMod 1009)*4^3=413 by decide]
    · change (185:ZMod 1009)*4^3*a^6*b^6=(741:ZMod 1009)*a^6*b^6
      rw [show (185:ZMod 1009)*4^3=741 by decide]
    · change (946:ZMod 1009)*4^4*a^2*b^10=(16:ZMod 1009)*a^2*b^10
      rw [show (946:ZMod 1009)*4^4=16 by decide]
    · change (138:ZMod 1009)*4^4*a^4*b^8=(13:ZMod 1009)*a^4*b^8
      rw [show (138:ZMod 1009)*4^4=13 by decide]
    · change (1:ZMod 1009)*4^5*a^0*b^12=(15:ZMod 1009)*a^0*b^12
      rw [show (1:ZMod 1009)*4^5=15 by decide]
    · change (0:ZMod 1009)*4^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*4^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (5:Fin 48)∉({7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (7:Fin 48)∉({13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (13:Fin 48)∉({15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (15:Fin 48)∉({21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (21:Fin 48)∉({23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (23:Fin 48)∉({29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (29:Fin 48)∉({31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (31:Fin 48)∉({37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (37:Fin 48)∉({39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (39:Fin 48)∉({45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (45:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec2 a b 5=(221:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 7=(599:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 13=(473:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 15=(248:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 21=(890:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 23=(602:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 29=(413:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 31=(741:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 37=(16:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 39=(13:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 45=(15:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 47=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly2
    ring

def termVec3 (a b : ZMod 1009) : Fin 48 → ZMod 1009 := fun i =>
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
      (971:ZMod 1009)*a^10*b^2)))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (0:ZMod 1009)
    else
      (if i.val < 8 then
      (947:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (0:ZMod 1009)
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
      (230:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (525:ZMod 1009)*a^10*b^2
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (130:ZMod 1009)*a^6*b^6
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (373:ZMod 1009)*a^8*b^4)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (241:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (349:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (139:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (430:ZMod 1009)*a^4*b^8
    else
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  971*a^10*b^2+947*a^12*b^0+230*a^8*b^4+525*a^10*b^2+130*a^6*b^6+373*a^8*b^4+241*a^4*b^8+349*a^6*b^6+139*a^2*b^10+430*a^4*b^8
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({5,7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (971:ZMod 1009)*4^0*a^10*b^2=(971:ZMod 1009)*a^10*b^2
      rw [show (971:ZMod 1009)*4^0=971 by decide]
    · change (947:ZMod 1009)*4^0*a^12*b^0=(947:ZMod 1009)*a^12*b^0
      rw [show (947:ZMod 1009)*4^0=947 by decide]
    · change (562:ZMod 1009)*4^1*a^8*b^4=(230:ZMod 1009)*a^8*b^4
      rw [show (562:ZMod 1009)*4^1=230 by decide]
    · change (888:ZMod 1009)*4^1*a^10*b^2=(525:ZMod 1009)*a^10*b^2
      rw [show (888:ZMod 1009)*4^1=525 by decide]
    · change (891:ZMod 1009)*4^2*a^6*b^6=(130:ZMod 1009)*a^6*b^6
      rw [show (891:ZMod 1009)*4^2=130 by decide]
    · change (717:ZMod 1009)*4^2*a^8*b^4=(373:ZMod 1009)*a^8*b^4
      rw [show (717:ZMod 1009)*4^2=373 by decide]
    · change (997:ZMod 1009)*4^3*a^4*b^8=(241:ZMod 1009)*a^4*b^8
      rw [show (997:ZMod 1009)*4^3=241 by decide]
    · change (305:ZMod 1009)*4^3*a^6*b^6=(349:ZMod 1009)*a^6*b^6
      rw [show (305:ZMod 1009)*4^3=349 by decide]
    · change (777:ZMod 1009)*4^4*a^2*b^10=(139:ZMod 1009)*a^2*b^10
      rw [show (777:ZMod 1009)*4^4=139 by decide]
    · change (451:ZMod 1009)*4^4*a^4*b^8=(430:ZMod 1009)*a^4*b^8
      rw [show (451:ZMod 1009)*4^4=430 by decide]
    · change (0:ZMod 1009)*4^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*4^5=0 by decide]
    · change (0:ZMod 1009)*4^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*4^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (5:Fin 48)∉({7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (7:Fin 48)∉({13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (13:Fin 48)∉({15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (15:Fin 48)∉({21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (21:Fin 48)∉({23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (23:Fin 48)∉({29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (29:Fin 48)∉({31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (31:Fin 48)∉({37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (37:Fin 48)∉({39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (39:Fin 48)∉({45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (45:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec3 a b 5=(971:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 7=(947:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 13=(230:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 15=(525:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 21=(130:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 23=(373:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 29=(241:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 31=(349:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 37=(139:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 39=(430:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 45=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec3 a b 47=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly3
    ring

def termVec4 (a b : ZMod 1009) : Fin 48 → ZMod 1009 := fun i =>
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
      (827:ZMod 1009)*a^10*b^2)))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (0:ZMod 1009)
    else
      (if i.val < 8 then
      (571:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 10 then
      (0:ZMod 1009)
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
      (958:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (660:ZMod 1009)*a^10*b^2
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 21 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (302:ZMod 1009)*a^6*b^6
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (241:ZMod 1009)*a^8*b^4)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (66:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (219:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (187:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (175:ZMod 1009)*a^4*b^8
    else
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (15:ZMod 1009)*a^2*b^10))))))
def poly4 (a b : ZMod 1009) : ZMod 1009 :=
  827*a^10*b^2+571*a^12*b^0+958*a^8*b^4+660*a^10*b^2+302*a^6*b^6+241*a^8*b^4+66*a^4*b^8+219*a^6*b^6+187*a^2*b^10+175*a^4*b^8+15*a^2*b^10
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b=poly4 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel4 (-10) 2 a b=poly4 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({5,7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48)), termVec4 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (827:ZMod 1009)*4^0*a^10*b^2=(827:ZMod 1009)*a^10*b^2
      rw [show (827:ZMod 1009)*4^0=827 by decide]
    · change (571:ZMod 1009)*4^0*a^12*b^0=(571:ZMod 1009)*a^12*b^0
      rw [show (571:ZMod 1009)*4^0=571 by decide]
    · change (744:ZMod 1009)*4^1*a^8*b^4=(958:ZMod 1009)*a^8*b^4
      rw [show (744:ZMod 1009)*4^1=958 by decide]
    · change (165:ZMod 1009)*4^1*a^10*b^2=(660:ZMod 1009)*a^10*b^2
      rw [show (165:ZMod 1009)*4^1=660 by decide]
    · change (145:ZMod 1009)*4^2*a^6*b^6=(302:ZMod 1009)*a^6*b^6
      rw [show (145:ZMod 1009)*4^2=302 by decide]
    · change (961:ZMod 1009)*4^2*a^8*b^4=(241:ZMod 1009)*a^8*b^4
      rw [show (961:ZMod 1009)*4^2=241 by decide]
    · change (474:ZMod 1009)*4^3*a^4*b^8=(66:ZMod 1009)*a^4*b^8
      rw [show (474:ZMod 1009)*4^3=66 by decide]
    · change (839:ZMod 1009)*4^3*a^6*b^6=(219:ZMod 1009)*a^6*b^6
      rw [show (839:ZMod 1009)*4^3=219 by decide]
    · change (588:ZMod 1009)*4^4*a^2*b^10=(187:ZMod 1009)*a^2*b^10
      rw [show (588:ZMod 1009)*4^4=187 by decide]
    · change (383:ZMod 1009)*4^4*a^4*b^8=(175:ZMod 1009)*a^4*b^8
      rw [show (383:ZMod 1009)*4^4=175 by decide]
    · change (0:ZMod 1009)*4^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*4^5=0 by decide]
    · change (1:ZMod 1009)*4^5*a^2*b^10=(15:ZMod 1009)*a^2*b^10
      rw [show (1:ZMod 1009)*4^5=15 by decide]
  · rw [Finset.sum_insert (by decide : (5:Fin 48)∉({7,13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (7:Fin 48)∉({13,15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (13:Fin 48)∉({15,21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (15:Fin 48)∉({21,23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (21:Fin 48)∉({23,29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (23:Fin 48)∉({29,31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (29:Fin 48)∉({31,37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (31:Fin 48)∉({37,39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (37:Fin 48)∉({39,45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (39:Fin 48)∉({45,47}:Finset (Fin 48))),
    Finset.sum_insert (by decide : (45:Fin 48)∉({47}:Finset (Fin 48))),
    Finset.sum_singleton]
    rw [show termVec4 a b 5=(827:ZMod 1009)*a^10*b^2 from rfl,
      show termVec4 a b 7=(571:ZMod 1009)*a^12*b^0 from rfl,
      show termVec4 a b 13=(958:ZMod 1009)*a^8*b^4 from rfl,
      show termVec4 a b 15=(660:ZMod 1009)*a^10*b^2 from rfl,
      show termVec4 a b 21=(302:ZMod 1009)*a^6*b^6 from rfl,
      show termVec4 a b 23=(241:ZMod 1009)*a^8*b^4 from rfl,
      show termVec4 a b 29=(66:ZMod 1009)*a^4*b^8 from rfl,
      show termVec4 a b 31=(219:ZMod 1009)*a^6*b^6 from rfl,
      show termVec4 a b 37=(187:ZMod 1009)*a^2*b^10 from rfl,
      show termVec4 a b 39=(175:ZMod 1009)*a^4*b^8 from rfl,
      show termVec4 a b 45=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec4 a b 47=(15:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly4
    ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 ∨ poly1 t 1≠0 ∨ poly2 t 1≠0 ∨ poly3 t 1≠0 ∨ poly4 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 9 3 4 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    rcases affine_nonzero t with h0|h1|h2|h3|h4
    · refine ⟨system,kernel0,kernel0_ok,?_⟩
      rw [value0_formula]
      exact h0
    · refine ⟨system,kernel1,kernel1_ok,?_⟩
      rw [value1_formula]
      exact h1
    · refine ⟨system,kernel2,kernel2_ok,?_⟩
      rw [value2_formula]
      exact h2
    · refine ⟨system,kernel3,kernel3_ok,?_⟩
      rw [value3_formula]
      exact h3
    · refine ⟨system,kernel4,kernel4_ok,?_⟩
      rw [value4_formula]
      exact h4
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 9) (centeredLabels 3) F G).card≤1)
    (hD : G.M=4*F.M) : False :=
  no_centered_of_projective_exclusion 9 3 4 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK9L3D4

#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.value4_formula
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK9L3D4.no_centered
