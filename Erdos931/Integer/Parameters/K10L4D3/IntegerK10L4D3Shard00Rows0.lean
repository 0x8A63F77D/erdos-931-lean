module
public import Erdos931.Integer.IntegerPermutationChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 10+4, integer slope 3: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 63→Col 4 := fun i =>
  (if i.val < 31 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      ⟨0,0,0,by decide⟩
    else
      (if i.val < 2 then
      ⟨2,0,0,by decide⟩
    else
      ⟨4,0,0,by decide⟩))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      ⟨6,0,0,by decide⟩
    else
      ⟨8,0,0,by decide⟩)
    else
      (if i.val < 6 then
      ⟨10,0,0,by decide⟩
    else
      ⟨12,0,0,by decide⟩)))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      ⟨14,0,0,by decide⟩
    else
      ⟨0,2,0,by decide⟩)
    else
      (if i.val < 10 then
      ⟨2,2,0,by decide⟩
    else
      ⟨4,2,0,by decide⟩))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      ⟨6,2,0,by decide⟩
    else
      ⟨8,2,0,by decide⟩)
    else
      (if i.val < 14 then
      ⟨0,4,0,by decide⟩
    else
      ⟨2,4,0,by decide⟩))))
    else
      (if i.val < 23 then
      (if i.val < 19 then
      (if i.val < 17 then
      (if i.val < 16 then
      ⟨1,1,1,by decide⟩
    else
      ⟨3,1,1,by decide⟩)
    else
      (if i.val < 18 then
      ⟨5,1,1,by decide⟩
    else
      ⟨7,1,1,by decide⟩))
    else
      (if i.val < 21 then
      (if i.val < 20 then
      ⟨9,1,1,by decide⟩
    else
      ⟨11,1,1,by decide⟩)
    else
      (if i.val < 22 then
      ⟨1,3,1,by decide⟩
    else
      ⟨3,3,1,by decide⟩)))
    else
      (if i.val < 27 then
      (if i.val < 25 then
      (if i.val < 24 then
      ⟨5,3,1,by decide⟩
    else
      ⟨0,0,2,by decide⟩)
    else
      (if i.val < 26 then
      ⟨2,0,2,by decide⟩
    else
      ⟨4,0,2,by decide⟩))
    else
      (if i.val < 29 then
      (if i.val < 28 then
      ⟨6,0,2,by decide⟩
    else
      ⟨8,0,2,by decide⟩)
    else
      (if i.val < 30 then
      ⟨10,0,2,by decide⟩
    else
      ⟨12,0,2,by decide⟩)))))
    else
      (if i.val < 47 then
      (if i.val < 39 then
      (if i.val < 35 then
      (if i.val < 33 then
      (if i.val < 32 then
      ⟨14,0,2,by decide⟩
    else
      ⟨0,2,2,by decide⟩)
    else
      (if i.val < 34 then
      ⟨2,2,2,by decide⟩
    else
      ⟨4,2,2,by decide⟩))
    else
      (if i.val < 37 then
      (if i.val < 36 then
      ⟨6,2,2,by decide⟩
    else
      ⟨8,2,2,by decide⟩)
    else
      (if i.val < 38 then
      ⟨0,4,2,by decide⟩
    else
      ⟨2,4,2,by decide⟩)))
    else
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      ⟨1,1,3,by decide⟩
    else
      ⟨3,1,3,by decide⟩)
    else
      (if i.val < 42 then
      ⟨5,1,3,by decide⟩
    else
      ⟨7,1,3,by decide⟩))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      ⟨9,1,3,by decide⟩
    else
      ⟨11,1,3,by decide⟩)
    else
      (if i.val < 46 then
      ⟨1,3,3,by decide⟩
    else
      ⟨3,3,3,by decide⟩))))
    else
      (if i.val < 55 then
      (if i.val < 51 then
      (if i.val < 49 then
      (if i.val < 48 then
      ⟨5,3,3,by decide⟩
    else
      ⟨0,0,4,by decide⟩)
    else
      (if i.val < 50 then
      ⟨2,0,4,by decide⟩
    else
      ⟨4,0,4,by decide⟩))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      ⟨6,0,4,by decide⟩
    else
      ⟨8,0,4,by decide⟩)
    else
      (if i.val < 54 then
      ⟨10,0,4,by decide⟩
    else
      ⟨12,0,4,by decide⟩)))
    else
      (if i.val < 59 then
      (if i.val < 57 then
      (if i.val < 56 then
      ⟨14,0,4,by decide⟩
    else
      ⟨0,2,4,by decide⟩)
    else
      (if i.val < 58 then
      ⟨2,2,4,by decide⟩
    else
      ⟨4,2,4,by decide⟩))
    else
      (if i.val < 61 then
      (if i.val < 60 then
      ⟨6,2,4,by decide⟩
    else
      ⟨8,2,4,by decide⟩)
    else
      (if i.val < 62 then
      ⟨0,4,4,by decide⟩
    else
      ⟨2,4,4,by decide⟩))))))
def rowRow0 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-92160:ℤ)
    else
      (-92160:ℤ))
    else
      (if j.val < 18 then
      (-92160:ℤ)
    else
      (-92160:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-92160:ℤ)
    else
      (-92160:ℤ))
    else
      (if j.val < 22 then
      (-92160:ℤ)
    else
      (-92160:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-92160:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 26 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 30 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 34 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 38 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-782757789696000:ℤ)
    else
      (-782757789696000:ℤ))
    else
      (if j.val < 42 then
      (-782757789696000:ℤ)
    else
      (-782757789696000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-782757789696000:ℤ)
    else
      (-782757789696000:ℤ))
    else
      (if j.val < 46 then
      (-782757789696000:ℤ)
    else
      (-782757789696000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-782757789696000:ℤ)
    else
      (72138957898383360000:ℤ))
    else
      (if j.val < 50 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ))
    else
      (if j.val < 54 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ))
    else
      (if j.val < 58 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ))
    else
      (if j.val < 62 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ)))))))
def rowRow1 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 18 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 22 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (1:ℤ)
    else
      (-184320:ℤ))
    else
      (if j.val < 26 then
      (-184320:ℤ)
    else
      (-184320:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (-184320:ℤ)
    else
      (-184320:ℤ))
    else
      (if j.val < 30 then
      (-184320:ℤ)
    else
      (-184320:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-184320:ℤ)
    else
      (-184320:ℤ))
    else
      (if j.val < 34 then
      (-184320:ℤ)
    else
      (-184320:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (-184320:ℤ)
    else
      (-184320:ℤ))
    else
      (if j.val < 38 then
      (-184320:ℤ)
    else
      (-184320:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (25480396800:ℤ)
    else
      (25480396800:ℤ))
    else
      (if j.val < 42 then
      (25480396800:ℤ)
    else
      (25480396800:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (25480396800:ℤ)
    else
      (25480396800:ℤ))
    else
      (if j.val < 46 then
      (25480396800:ℤ)
    else
      (25480396800:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (25480396800:ℤ)
    else
      (-3131031158784000:ℤ))
    else
      (if j.val < 50 then
      (-3131031158784000:ℤ)
    else
      (-3131031158784000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (-3131031158784000:ℤ)
    else
      (-3131031158784000:ℤ))
    else
      (if j.val < 54 then
      (-3131031158784000:ℤ)
    else
      (-3131031158784000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (-3131031158784000:ℤ)
    else
      (-3131031158784000:ℤ))
    else
      (if j.val < 58 then
      (-3131031158784000:ℤ)
    else
      (-3131031158784000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (-3131031158784000:ℤ)
    else
      (-3131031158784000:ℤ))
    else
      (if j.val < 62 then
      (-3131031158784000:ℤ)
    else
      (-3131031158784000:ℤ)))))))
def rowRow2 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-184320:ℤ)
    else
      (-184320:ℤ))
    else
      (if j.val < 18 then
      (-184320:ℤ)
    else
      (-184320:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-184320:ℤ)
    else
      (-184320:ℤ))
    else
      (if j.val < 22 then
      (-184320:ℤ)
    else
      (-184320:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-184320:ℤ)
    else
      (33973862400:ℤ))
    else
      (if j.val < 26 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))
    else
      (if j.val < 30 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))
    else
      (if j.val < 34 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))
    else
      (if j.val < 38 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-6262062317568000:ℤ)
    else
      (-6262062317568000:ℤ))
    else
      (if j.val < 42 then
      (-6262062317568000:ℤ)
    else
      (-6262062317568000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-6262062317568000:ℤ)
    else
      (-6262062317568000:ℤ))
    else
      (if j.val < 46 then
      (-6262062317568000:ℤ)
    else
      (-6262062317568000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-6262062317568000:ℤ)
    else
      (1154223326374133760000:ℤ))
    else
      (if j.val < 50 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ))
    else
      (if j.val < 54 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ))
    else
      (if j.val < 58 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ))
    else
      (if j.val < 62 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ)))))))
def rowRow3 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-46080:ℤ)
    else
      (-46080:ℤ))
    else
      (if j.val < 18 then
      (-46080:ℤ)
    else
      (-46080:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-46080:ℤ)
    else
      (-46080:ℤ))
    else
      (if j.val < 22 then
      (-46080:ℤ)
    else
      (-46080:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-46080:ℤ)
    else
      (2123366400:ℤ))
    else
      (if j.val < 26 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ))
    else
      (if j.val < 30 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ))
    else
      (if j.val < 34 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ))
    else
      (if j.val < 38 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-97844723712000:ℤ)
    else
      (-97844723712000:ℤ))
    else
      (if j.val < 42 then
      (-97844723712000:ℤ)
    else
      (-97844723712000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-97844723712000:ℤ)
    else
      (-97844723712000:ℤ))
    else
      (if j.val < 46 then
      (-97844723712000:ℤ)
    else
      (-97844723712000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-97844723712000:ℤ)
    else
      (4508684868648960000:ℤ))
    else
      (if j.val < 50 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ))
    else
      (if j.val < 54 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ))
    else
      (if j.val < 58 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ))
    else
      (if j.val < 62 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ)))))))
def rowRow4 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 10 then
      (2:ℤ)
    else
      (2:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (4:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-92160:ℤ)
    else
      (-92160:ℤ))
    else
      (if j.val < 18 then
      (-92160:ℤ)
    else
      (-92160:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-92160:ℤ)
    else
      (-92160:ℤ))
    else
      (if j.val < 22 then
      (-276480:ℤ)
    else
      (-276480:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-276480:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (16986931200:ℤ))
    else
      (if j.val < 34 then
      (16986931200:ℤ)
    else
      (16986931200:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (16986931200:ℤ)
    else
      (16986931200:ℤ))
    else
      (if j.val < 38 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-782757789696000:ℤ)
    else
      (-782757789696000:ℤ))
    else
      (if j.val < 42 then
      (-782757789696000:ℤ)
    else
      (-782757789696000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-782757789696000:ℤ)
    else
      (-782757789696000:ℤ))
    else
      (if j.val < 46 then
      (-2348273369088000:ℤ)
    else
      (-2348273369088000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-2348273369088000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (144277915796766720000:ℤ))
    else
      (if j.val < 58 then
      (144277915796766720000:ℤ)
    else
      (144277915796766720000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (144277915796766720000:ℤ)
    else
      (144277915796766720000:ℤ))
    else
      (if j.val < 62 then
      (288555831593533440000:ℤ)
    else
      (288555831593533440000:ℤ)))))))
def rowRow5 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (9:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (81:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (92160:ℤ)
    else
      (92160:ℤ))
    else
      (if j.val < 18 then
      (92160:ℤ)
    else
      (92160:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (92160:ℤ)
    else
      (92160:ℤ))
    else
      (if j.val < 22 then
      (829440:ℤ)
    else
      (829440:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (829440:ℤ)
    else
      (943718400:ℤ))
    else
      (if j.val < 26 then
      (943718400:ℤ)
    else
      (943718400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (943718400:ℤ)
    else
      (943718400:ℤ))
    else
      (if j.val < 30 then
      (943718400:ℤ)
    else
      (943718400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (943718400:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 34 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 38 then
      (76441190400:ℤ)
    else
      (76441190400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (86973087744000:ℤ)
    else
      (86973087744000:ℤ))
    else
      (if j.val < 42 then
      (86973087744000:ℤ)
    else
      (86973087744000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (86973087744000:ℤ)
    else
      (86973087744000:ℤ))
    else
      (if j.val < 46 then
      (782757789696000:ℤ)
    else
      (782757789696000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (782757789696000:ℤ)
    else
      (890604418498560000:ℤ))
    else
      (if j.val < 50 then
      (890604418498560000:ℤ)
    else
      (890604418498560000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (890604418498560000:ℤ)
    else
      (890604418498560000:ℤ))
    else
      (if j.val < 54 then
      (890604418498560000:ℤ)
    else
      (890604418498560000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (890604418498560000:ℤ)
    else
      (8015439766487040000:ℤ))
    else
      (if j.val < 58 then
      (8015439766487040000:ℤ)
    else
      (8015439766487040000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (8015439766487040000:ℤ)
    else
      (8015439766487040000:ℤ))
    else
      (if j.val < 62 then
      (72138957898383360000:ℤ)
    else
      (72138957898383360000:ℤ)))))))
def rowRow6 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (3:ℤ)
    else
      (3:ℤ))
    else
      (if j.val < 18 then
      (3:ℤ)
    else
      (3:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (3:ℤ)
    else
      (3:ℤ))
    else
      (if j.val < 22 then
      (27:ℤ)
    else
      (27:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (27:ℤ)
    else
      (61440:ℤ))
    else
      (if j.val < 26 then
      (61440:ℤ)
    else
      (61440:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (61440:ℤ)
    else
      (61440:ℤ))
    else
      (if j.val < 30 then
      (61440:ℤ)
    else
      (61440:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (61440:ℤ)
    else
      (552960:ℤ))
    else
      (if j.val < 34 then
      (552960:ℤ)
    else
      (552960:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (552960:ℤ)
    else
      (552960:ℤ))
    else
      (if j.val < 38 then
      (4976640:ℤ)
    else
      (4976640:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 42 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (8493465600:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 46 then
      (76441190400:ℤ)
    else
      (76441190400:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (76441190400:ℤ)
    else
      (115964116992000:ℤ))
    else
      (if j.val < 50 then
      (115964116992000:ℤ)
    else
      (115964116992000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (115964116992000:ℤ)
    else
      (115964116992000:ℤ))
    else
      (if j.val < 54 then
      (115964116992000:ℤ)
    else
      (115964116992000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (115964116992000:ℤ)
    else
      (1043677052928000:ℤ))
    else
      (if j.val < 58 then
      (1043677052928000:ℤ)
    else
      (1043677052928000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (1043677052928000:ℤ)
    else
      (1043677052928000:ℤ))
    else
      (if j.val < 62 then
      (9393093476352000:ℤ)
    else
      (9393093476352000:ℤ)))))))
def rowRow7 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (9:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (81:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (184320:ℤ)
    else
      (184320:ℤ))
    else
      (if j.val < 18 then
      (184320:ℤ)
    else
      (184320:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (184320:ℤ)
    else
      (184320:ℤ))
    else
      (if j.val < 22 then
      (1658880:ℤ)
    else
      (1658880:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (1658880:ℤ)
    else
      (3774873600:ℤ))
    else
      (if j.val < 26 then
      (3774873600:ℤ)
    else
      (3774873600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (3774873600:ℤ)
    else
      (3774873600:ℤ))
    else
      (if j.val < 30 then
      (3774873600:ℤ)
    else
      (3774873600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (3774873600:ℤ)
    else
      (33973862400:ℤ))
    else
      (if j.val < 34 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (33973862400:ℤ)
    else
      (33973862400:ℤ))
    else
      (if j.val < 38 then
      (305764761600:ℤ)
    else
      (305764761600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (695784701952000:ℤ)
    else
      (695784701952000:ℤ))
    else
      (if j.val < 42 then
      (695784701952000:ℤ)
    else
      (695784701952000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (695784701952000:ℤ)
    else
      (695784701952000:ℤ))
    else
      (if j.val < 46 then
      (6262062317568000:ℤ)
    else
      (6262062317568000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (6262062317568000:ℤ)
    else
      (14249670695976960000:ℤ))
    else
      (if j.val < 50 then
      (14249670695976960000:ℤ)
    else
      (14249670695976960000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (14249670695976960000:ℤ)
    else
      (14249670695976960000:ℤ))
    else
      (if j.val < 54 then
      (14249670695976960000:ℤ)
    else
      (14249670695976960000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (14249670695976960000:ℤ)
    else
      (128247036263792640000:ℤ))
    else
      (if j.val < 58 then
      (128247036263792640000:ℤ)
    else
      (128247036263792640000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (128247036263792640000:ℤ)
    else
      (128247036263792640000:ℤ))
    else
      (if j.val < 62 then
      (1154223326374133760000:ℤ)
    else
      (1154223326374133760000:ℤ)))))))
def rowRow8 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (9:ℤ)
    else
      (9:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (9:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (81:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (46080:ℤ)
    else
      (46080:ℤ))
    else
      (if j.val < 18 then
      (46080:ℤ)
    else
      (46080:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (46080:ℤ)
    else
      (46080:ℤ))
    else
      (if j.val < 22 then
      (414720:ℤ)
    else
      (414720:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (414720:ℤ)
    else
      (235929600:ℤ))
    else
      (if j.val < 26 then
      (235929600:ℤ)
    else
      (235929600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (235929600:ℤ)
    else
      (235929600:ℤ))
    else
      (if j.val < 30 then
      (235929600:ℤ)
    else
      (235929600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (235929600:ℤ)
    else
      (2123366400:ℤ))
    else
      (if j.val < 34 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (2123366400:ℤ)
    else
      (2123366400:ℤ))
    else
      (if j.val < 38 then
      (19110297600:ℤ)
    else
      (19110297600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (10871635968000:ℤ)
    else
      (10871635968000:ℤ))
    else
      (if j.val < 42 then
      (10871635968000:ℤ)
    else
      (10871635968000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (10871635968000:ℤ)
    else
      (10871635968000:ℤ))
    else
      (if j.val < 46 then
      (97844723712000:ℤ)
    else
      (97844723712000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (97844723712000:ℤ)
    else
      (55662776156160000:ℤ))
    else
      (if j.val < 50 then
      (55662776156160000:ℤ)
    else
      (55662776156160000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (55662776156160000:ℤ)
    else
      (55662776156160000:ℤ))
    else
      (if j.val < 54 then
      (55662776156160000:ℤ)
    else
      (55662776156160000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (55662776156160000:ℤ)
    else
      (500964985405440000:ℤ))
    else
      (if j.val < 58 then
      (500964985405440000:ℤ)
    else
      (500964985405440000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (500964985405440000:ℤ)
    else
      (500964985405440000:ℤ))
    else
      (if j.val < 62 then
      (4508684868648960000:ℤ)
    else
      (4508684868648960000:ℤ)))))))
def rowRow9 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 10 then
      (6:ℤ)
    else
      (6:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 14 then
      (108:ℤ)
    else
      (108:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (30720:ℤ)
    else
      (30720:ℤ))
    else
      (if j.val < 18 then
      (30720:ℤ)
    else
      (30720:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (30720:ℤ)
    else
      (30720:ℤ))
    else
      (if j.val < 22 then
      (829440:ℤ)
    else
      (829440:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (829440:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (5662310400:ℤ))
    else
      (if j.val < 34 then
      (5662310400:ℤ)
    else
      (5662310400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (5662310400:ℤ)
    else
      (5662310400:ℤ))
    else
      (if j.val < 38 then
      (101921587200:ℤ)
    else
      (101921587200:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (28991029248000:ℤ)
    else
      (28991029248000:ℤ))
    else
      (if j.val < 42 then
      (28991029248000:ℤ)
    else
      (28991029248000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (28991029248000:ℤ)
    else
      (28991029248000:ℤ))
    else
      (if j.val < 46 then
      (782757789696000:ℤ)
    else
      (782757789696000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (782757789696000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (5343626510991360000:ℤ))
    else
      (if j.val < 58 then
      (5343626510991360000:ℤ)
    else
      (5343626510991360000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (5343626510991360000:ℤ)
    else
      (5343626510991360000:ℤ))
    else
      (if j.val < 62 then
      (96185277197844480000:ℤ)
    else
      (96185277197844480000:ℤ)))))))
def rowRow10 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (2:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (6:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 6 then
      (10:ℤ)
    else
      (12:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (14:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (2:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (2:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-92160:ℤ)
    else
      (-276480:ℤ))
    else
      (if j.val < 18 then
      (-460800:ℤ)
    else
      (-645120:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-829440:ℤ)
    else
      (-1013760:ℤ))
    else
      (if j.val < 22 then
      (-92160:ℤ)
    else
      (-276480:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-460800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (16986931200:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (50960793600:ℤ)
    else
      (67947724800:ℤ))
    else
      (if j.val < 30 then
      (84934656000:ℤ)
    else
      (101921587200:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (118908518400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (16986931200:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (50960793600:ℤ)
    else
      (67947724800:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (16986931200:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-782757789696000:ℤ)
    else
      (-2348273369088000:ℤ))
    else
      (if j.val < 42 then
      (-3913788948480000:ℤ)
    else
      (-5479304527872000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-7044820107264000:ℤ)
    else
      (-8610335686656000:ℤ))
    else
      (if j.val < 46 then
      (-782757789696000:ℤ)
    else
      (-2348273369088000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-3913788948480000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (144277915796766720000:ℤ)
    else
      (288555831593533440000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (432833747390300160000:ℤ)
    else
      (577111663187066880000:ℤ))
    else
      (if j.val < 54 then
      (721389578983833600000:ℤ)
    else
      (865667494780600320000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (1009945410577367040000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (144277915796766720000:ℤ)
    else
      (288555831593533440000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (432833747390300160000:ℤ)
    else
      (577111663187066880000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (144277915796766720000:ℤ)))))))
def rowRow11 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (2:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (6:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 6 then
      (10:ℤ)
    else
      (12:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (14:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (18:ℤ)
    else
      (36:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (54:ℤ)
    else
      (72:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (162:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (92160:ℤ)
    else
      (276480:ℤ))
    else
      (if j.val < 18 then
      (460800:ℤ)
    else
      (645120:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (829440:ℤ)
    else
      (1013760:ℤ))
    else
      (if j.val < 22 then
      (829440:ℤ)
    else
      (2488320:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (4147200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (1887436800:ℤ)
    else
      (3774873600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (5662310400:ℤ)
    else
      (7549747200:ℤ))
    else
      (if j.val < 30 then
      (9437184000:ℤ)
    else
      (11324620800:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (13212057600:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (16986931200:ℤ)
    else
      (33973862400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (50960793600:ℤ)
    else
      (67947724800:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (152882380800:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (86973087744000:ℤ)
    else
      (260919263232000:ℤ))
    else
      (if j.val < 42 then
      (434865438720000:ℤ)
    else
      (608811614208000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (782757789696000:ℤ)
    else
      (956703965184000:ℤ))
    else
      (if j.val < 46 then
      (782757789696000:ℤ)
    else
      (2348273369088000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (3913788948480000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (1781208836997120000:ℤ)
    else
      (3562417673994240000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (5343626510991360000:ℤ)
    else
      (7124835347988480000:ℤ))
    else
      (if j.val < 54 then
      (8906044184985600000:ℤ)
    else
      (10687253021982720000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (12468461858979840000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (16030879532974080000:ℤ)
    else
      (32061759065948160000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (48092638598922240000:ℤ)
    else
      (64123518131896320000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (144277915796766720000:ℤ)))))))
def rowRow12 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (9:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (414720:ℤ)
    else
      (3732480:ℤ))
    else
      (if j.val < 18 then
      (33592320:ℤ)
    else
      (302330880:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (2720977920:ℤ)
    else
      (24488801280:ℤ))
    else
      (if j.val < 22 then
      (414720:ℤ)
    else
      (3732480:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (33592320:ℤ)
    else
      (19110297600:ℤ))
    else
      (if j.val < 26 then
      (171992678400:ℤ)
    else
      (1547934105600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (13931406950400:ℤ)
    else
      (125382662553600:ℤ))
    else
      (if j.val < 30 then
      (1128443962982400:ℤ)
    else
      (10155995666841600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (91403961001574400:ℤ)
    else
      (19110297600:ℤ))
    else
      (if j.val < 34 then
      (171992678400:ℤ)
    else
      (1547934105600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (13931406950400:ℤ)
    else
      (125382662553600:ℤ))
    else
      (if j.val < 38 then
      (19110297600:ℤ)
    else
      (171992678400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (7925422620672000:ℤ)
    else
      (71328803586048000:ℤ))
    else
      (if j.val < 42 then
      (641959232274432000:ℤ)
    else
      (5777633090469888000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (51998697814228992000:ℤ)
    else
      (467988280328060928000:ℤ))
    else
      (if j.val < 46 then
      (7925422620672000:ℤ)
    else
      (71328803586048000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (641959232274432000:ℤ)
    else
      (365203474360565760000:ℤ))
    else
      (if j.val < 50 then
      (3286831269245091840000:ℤ)
    else
      (29581481423205826560000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (266233332808852439040000:ℤ)
    else
      (2396099995279671951360000:ℤ))
    else
      (if j.val < 54 then
      (21564899957517047562240000:ℤ)
    else
      (194084099617653428060160000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (1746756896558880852541440000:ℤ)
    else
      (365203474360565760000:ℤ))
    else
      (if j.val < 58 then
      (3286831269245091840000:ℤ)
    else
      (29581481423205826560000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (266233332808852439040000:ℤ)
    else
      (2396099995279671951360000:ℤ))
    else
      (if j.val < 62 then
      (365203474360565760000:ℤ)
    else
      (3286831269245091840000:ℤ)))))))
def rowRow13 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (3:ℤ)
    else
      (27:ℤ))
    else
      (if j.val < 18 then
      (243:ℤ)
    else
      (2187:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (19683:ℤ)
    else
      (177147:ℤ))
    else
      (if j.val < 22 then
      (3:ℤ)
    else
      (27:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (243:ℤ)
    else
      (276480:ℤ))
    else
      (if j.val < 26 then
      (2488320:ℤ)
    else
      (22394880:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (201553920:ℤ)
    else
      (1813985280:ℤ))
    else
      (if j.val < 30 then
      (16325867520:ℤ)
    else
      (146932807680:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (1322395269120:ℤ)
    else
      (276480:ℤ))
    else
      (if j.val < 34 then
      (2488320:ℤ)
    else
      (22394880:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (201553920:ℤ)
    else
      (1813985280:ℤ))
    else
      (if j.val < 38 then
      (276480:ℤ)
    else
      (2488320:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (171992678400:ℤ)
    else
      (1547934105600:ℤ))
    else
      (if j.val < 42 then
      (13931406950400:ℤ)
    else
      (125382662553600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1128443962982400:ℤ)
    else
      (10155995666841600:ℤ))
    else
      (if j.val < 46 then
      (171992678400:ℤ)
    else
      (1547934105600:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (13931406950400:ℤ)
    else
      (10567230160896000:ℤ))
    else
      (if j.val < 50 then
      (95105071448064000:ℤ)
    else
      (855945643032576000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (7703510787293184000:ℤ)
    else
      (69331597085638656000:ℤ))
    else
      (if j.val < 54 then
      (623984373770747904000:ℤ)
    else
      (5615859363936731136000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (50542734275430580224000:ℤ)
    else
      (10567230160896000:ℤ))
    else
      (if j.val < 58 then
      (95105071448064000:ℤ)
    else
      (855945643032576000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (7703510787293184000:ℤ)
    else
      (69331597085638656000:ℤ))
    else
      (if j.val < 62 then
      (10567230160896000:ℤ)
    else
      (95105071448064000:ℤ)))))))
def rowRow14 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (9:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (829440:ℤ)
    else
      (7464960:ℤ))
    else
      (if j.val < 18 then
      (67184640:ℤ)
    else
      (604661760:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (5441955840:ℤ)
    else
      (48977602560:ℤ))
    else
      (if j.val < 22 then
      (829440:ℤ)
    else
      (7464960:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (67184640:ℤ)
    else
      (76441190400:ℤ))
    else
      (if j.val < 26 then
      (687970713600:ℤ)
    else
      (6191736422400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (55725627801600:ℤ)
    else
      (501530650214400:ℤ))
    else
      (if j.val < 30 then
      (4513775851929600:ℤ)
    else
      (40623982667366400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (365615844006297600:ℤ)
    else
      (76441190400:ℤ))
    else
      (if j.val < 34 then
      (687970713600:ℤ)
    else
      (6191736422400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (55725627801600:ℤ)
    else
      (501530650214400:ℤ))
    else
      (if j.val < 38 then
      (76441190400:ℤ)
    else
      (687970713600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (63403380965376000:ℤ)
    else
      (570630428688384000:ℤ))
    else
      (if j.val < 42 then
      (5135673858195456000:ℤ)
    else
      (46221064723759104000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (415989582513831936000:ℤ)
    else
      (3743906242624487424000:ℤ))
    else
      (if j.val < 46 then
      (63403380965376000:ℤ)
    else
      (570630428688384000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (5135673858195456000:ℤ)
    else
      (5843255589769052160000:ℤ))
    else
      (if j.val < 50 then
      (52589300307921469440000:ℤ)
    else
      (473303702771293224960000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (4259733324941639024640000:ℤ)
    else
      (38337599924474751221760000:ℤ))
    else
      (if j.val < 54 then
      (345038399320272760995840000:ℤ)
    else
      (3105345593882454848962560000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (27948110344942093640663040000:ℤ)
    else
      (5843255589769052160000:ℤ))
    else
      (if j.val < 58 then
      (52589300307921469440000:ℤ)
    else
      (473303702771293224960000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (4259733324941639024640000:ℤ)
    else
      (38337599924474751221760000:ℤ))
    else
      (if j.val < 62 then
      (5843255589769052160000:ℤ)
    else
      (52589300307921469440000:ℤ)))))))
def rowRow15 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (9:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (207360:ℤ)
    else
      (1866240:ℤ))
    else
      (if j.val < 18 then
      (16796160:ℤ)
    else
      (151165440:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (1360488960:ℤ)
    else
      (12244400640:ℤ))
    else
      (if j.val < 22 then
      (207360:ℤ)
    else
      (1866240:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (16796160:ℤ)
    else
      (4777574400:ℤ))
    else
      (if j.val < 26 then
      (42998169600:ℤ)
    else
      (386983526400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (3482851737600:ℤ)
    else
      (31345665638400:ℤ))
    else
      (if j.val < 30 then
      (282110990745600:ℤ)
    else
      (2538998916710400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (22850990250393600:ℤ)
    else
      (4777574400:ℤ))
    else
      (if j.val < 34 then
      (42998169600:ℤ)
    else
      (386983526400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (3482851737600:ℤ)
    else
      (31345665638400:ℤ))
    else
      (if j.val < 38 then
      (4777574400:ℤ)
    else
      (42998169600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (990677827584000:ℤ)
    else
      (8916100448256000:ℤ))
    else
      (if j.val < 42 then
      (80244904034304000:ℤ)
    else
      (722204136308736000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (6499837226778624000:ℤ)
    else
      (58498535041007616000:ℤ))
    else
      (if j.val < 46 then
      (990677827584000:ℤ)
    else
      (8916100448256000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (80244904034304000:ℤ)
    else
      (22825217147535360000:ℤ))
    else
      (if j.val < 50 then
      (205426954327818240000:ℤ)
    else
      (1848842588950364160000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (16639583300553277440000:ℤ)
    else
      (149756249704979496960000:ℤ))
    else
      (if j.val < 54 then
      (1347806247344815472640000:ℤ)
    else
      (12130256226103339253760000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (109172306034930053283840000:ℤ)
    else
      (22825217147535360000:ℤ))
    else
      (if j.val < 58 then
      (205426954327818240000:ℤ)
    else
      (1848842588950364160000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (16639583300553277440000:ℤ)
    else
      (149756249704979496960000:ℤ))
    else
      (if j.val < 62 then
      (22825217147535360000:ℤ)
    else
      (205426954327818240000:ℤ)))))))
def rowRow16 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 10 then
      (18:ℤ)
    else
      (162:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1458:ℤ)
    else
      (13122:ℤ))
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (36:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (414720:ℤ)
    else
      (3732480:ℤ))
    else
      (if j.val < 18 then
      (33592320:ℤ)
    else
      (302330880:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (2720977920:ℤ)
    else
      (24488801280:ℤ))
    else
      (if j.val < 22 then
      (1244160:ℤ)
    else
      (11197440:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (100776960:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (38220595200:ℤ))
    else
      (if j.val < 34 then
      (343985356800:ℤ)
    else
      (3095868211200:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (27862813900800:ℤ)
    else
      (250765325107200:ℤ))
    else
      (if j.val < 38 then
      (76441190400:ℤ)
    else
      (687970713600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (7925422620672000:ℤ)
    else
      (71328803586048000:ℤ))
    else
      (if j.val < 42 then
      (641959232274432000:ℤ)
    else
      (5777633090469888000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (51998697814228992000:ℤ)
    else
      (467988280328060928000:ℤ))
    else
      (if j.val < 46 then
      (23776267862016000:ℤ)
    else
      (213986410758144000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (1925877696823296000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (730406948721131520000:ℤ))
    else
      (if j.val < 58 then
      (6573662538490183680000:ℤ)
    else
      (59162962846411653120000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (532466665617704878080000:ℤ)
    else
      (4792199990559343902720000:ℤ))
    else
      (if j.val < 62 then
      (1460813897442263040000:ℤ)
    else
      (13147325076980367360000:ℤ)))))))
def rowRow17 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (81:ℤ)
    else
      (729:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6561:ℤ)
    else
      (59049:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (729:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-414720:ℤ)
    else
      (-3732480:ℤ))
    else
      (if j.val < 18 then
      (-33592320:ℤ)
    else
      (-302330880:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-2720977920:ℤ)
    else
      (-24488801280:ℤ))
    else
      (if j.val < 22 then
      (-3732480:ℤ)
    else
      (-33592320:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-302330880:ℤ)
    else
      (2123366400:ℤ))
    else
      (if j.val < 26 then
      (19110297600:ℤ)
    else
      (171992678400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (1547934105600:ℤ)
    else
      (13931406950400:ℤ))
    else
      (if j.val < 30 then
      (125382662553600:ℤ)
    else
      (1128443962982400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (10155995666841600:ℤ)
    else
      (19110297600:ℤ))
    else
      (if j.val < 34 then
      (171992678400:ℤ)
    else
      (1547934105600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (13931406950400:ℤ)
    else
      (125382662553600:ℤ))
    else
      (if j.val < 38 then
      (171992678400:ℤ)
    else
      (1547934105600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-880602513408000:ℤ)
    else
      (-7925422620672000:ℤ))
    else
      (if j.val < 42 then
      (-71328803586048000:ℤ)
    else
      (-641959232274432000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-5777633090469888000:ℤ)
    else
      (-51998697814228992000:ℤ))
    else
      (if j.val < 46 then
      (-7925422620672000:ℤ)
    else
      (-71328803586048000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-641959232274432000:ℤ)
    else
      (4508684868648960000:ℤ))
    else
      (if j.val < 50 then
      (40578163817840640000:ℤ)
    else
      (365203474360565760000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (3286831269245091840000:ℤ)
    else
      (29581481423205826560000:ℤ))
    else
      (if j.val < 54 then
      (266233332808852439040000:ℤ)
    else
      (2396099995279671951360000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (21564899957517047562240000:ℤ)
    else
      (40578163817840640000:ℤ))
    else
      (if j.val < 58 then
      (365203474360565760000:ℤ)
    else
      (3286831269245091840000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (29581481423205826560000:ℤ)
    else
      (266233332808852439040000:ℤ))
    else
      (if j.val < 62 then
      (365203474360565760000:ℤ)
    else
      (3286831269245091840000:ℤ)))))))
def rowRow18 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (9:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 18 then
      (729:ℤ)
    else
      (6561:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (59049:ℤ)
    else
      (531441:ℤ))
    else
      (if j.val < 22 then
      (81:ℤ)
    else
      (729:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (6561:ℤ)
    else
      (-92160:ℤ))
    else
      (if j.val < 26 then
      (-829440:ℤ)
    else
      (-7464960:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (-67184640:ℤ)
    else
      (-604661760:ℤ))
    else
      (if j.val < 30 then
      (-5441955840:ℤ)
    else
      (-48977602560:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-440798423040:ℤ)
    else
      (-829440:ℤ))
    else
      (if j.val < 34 then
      (-7464960:ℤ)
    else
      (-67184640:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (-604661760:ℤ)
    else
      (-5441955840:ℤ))
    else
      (if j.val < 38 then
      (-7464960:ℤ)
    else
      (-67184640:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (57330892800:ℤ)
    else
      (515978035200:ℤ))
    else
      (if j.val < 42 then
      (4643802316800:ℤ)
    else
      (41794220851200:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (376147987660800:ℤ)
    else
      (3385331888947200:ℤ))
    else
      (if j.val < 46 then
      (515978035200:ℤ)
    else
      (4643802316800:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (41794220851200:ℤ)
    else
      (-391378894848000:ℤ))
    else
      (if j.val < 50 then
      (-3522410053632000:ℤ)
    else
      (-31701690482688000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (-285315214344192000:ℤ)
    else
      (-2567836929097728000:ℤ))
    else
      (if j.val < 54 then
      (-23110532361879552000:ℤ)
    else
      (-207994791256915968000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (-1871953121312243712000:ℤ)
    else
      (-3522410053632000:ℤ))
    else
      (if j.val < 58 then
      (-31701690482688000:ℤ)
    else
      (-285315214344192000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (-2567836929097728000:ℤ)
    else
      (-23110532361879552000:ℤ))
    else
      (if j.val < 62 then
      (-31701690482688000:ℤ)
    else
      (-285315214344192000:ℤ)))))))
def rowRow19 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (81:ℤ)
    else
      (729:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6561:ℤ)
    else
      (59049:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (729:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-829440:ℤ)
    else
      (-7464960:ℤ))
    else
      (if j.val < 18 then
      (-67184640:ℤ)
    else
      (-604661760:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-5441955840:ℤ)
    else
      (-48977602560:ℤ))
    else
      (if j.val < 22 then
      (-7464960:ℤ)
    else
      (-67184640:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-604661760:ℤ)
    else
      (8493465600:ℤ))
    else
      (if j.val < 26 then
      (76441190400:ℤ)
    else
      (687970713600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (6191736422400:ℤ)
    else
      (55725627801600:ℤ))
    else
      (if j.val < 30 then
      (501530650214400:ℤ)
    else
      (4513775851929600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (40623982667366400:ℤ)
    else
      (76441190400:ℤ))
    else
      (if j.val < 34 then
      (687970713600:ℤ)
    else
      (6191736422400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (55725627801600:ℤ)
    else
      (501530650214400:ℤ))
    else
      (if j.val < 38 then
      (687970713600:ℤ)
    else
      (6191736422400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-7044820107264000:ℤ)
    else
      (-63403380965376000:ℤ))
    else
      (if j.val < 42 then
      (-570630428688384000:ℤ)
    else
      (-5135673858195456000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-46221064723759104000:ℤ)
    else
      (-415989582513831936000:ℤ))
    else
      (if j.val < 46 then
      (-63403380965376000:ℤ)
    else
      (-570630428688384000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-5135673858195456000:ℤ)
    else
      (72138957898383360000:ℤ))
    else
      (if j.val < 50 then
      (649250621085450240000:ℤ)
    else
      (5843255589769052160000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (52589300307921469440000:ℤ)
    else
      (473303702771293224960000:ℤ))
    else
      (if j.val < 54 then
      (4259733324941639024640000:ℤ)
    else
      (38337599924474751221760000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (345038399320272760995840000:ℤ)
    else
      (649250621085450240000:ℤ))
    else
      (if j.val < 58 then
      (5843255589769052160000:ℤ)
    else
      (52589300307921469440000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (473303702771293224960000:ℤ)
    else
      (4259733324941639024640000:ℤ))
    else
      (if j.val < 62 then
      (5843255589769052160000:ℤ)
    else
      (52589300307921469440000:ℤ)))))))
def rowRow20 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (81:ℤ)
    else
      (729:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6561:ℤ)
    else
      (59049:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (729:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-207360:ℤ)
    else
      (-1866240:ℤ))
    else
      (if j.val < 18 then
      (-16796160:ℤ)
    else
      (-151165440:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-1360488960:ℤ)
    else
      (-12244400640:ℤ))
    else
      (if j.val < 22 then
      (-1866240:ℤ)
    else
      (-16796160:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-151165440:ℤ)
    else
      (530841600:ℤ))
    else
      (if j.val < 26 then
      (4777574400:ℤ)
    else
      (42998169600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (386983526400:ℤ)
    else
      (3482851737600:ℤ))
    else
      (if j.val < 30 then
      (31345665638400:ℤ)
    else
      (282110990745600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (2538998916710400:ℤ)
    else
      (4777574400:ℤ))
    else
      (if j.val < 34 then
      (42998169600:ℤ)
    else
      (386983526400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (3482851737600:ℤ)
    else
      (31345665638400:ℤ))
    else
      (if j.val < 38 then
      (42998169600:ℤ)
    else
      (386983526400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-110075314176000:ℤ)
    else
      (-990677827584000:ℤ))
    else
      (if j.val < 42 then
      (-8916100448256000:ℤ)
    else
      (-80244904034304000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-722204136308736000:ℤ)
    else
      (-6499837226778624000:ℤ))
    else
      (if j.val < 46 then
      (-990677827584000:ℤ)
    else
      (-8916100448256000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-80244904034304000:ℤ)
    else
      (281792804290560000:ℤ))
    else
      (if j.val < 50 then
      (2536135238615040000:ℤ)
    else
      (22825217147535360000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (205426954327818240000:ℤ)
    else
      (1848842588950364160000:ℤ))
    else
      (if j.val < 54 then
      (16639583300553277440000:ℤ)
    else
      (149756249704979496960000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (1347806247344815472640000:ℤ)
    else
      (2536135238615040000:ℤ))
    else
      (if j.val < 58 then
      (22825217147535360000:ℤ)
    else
      (205426954327818240000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (1848842588950364160000:ℤ)
    else
      (16639583300553277440000:ℤ))
    else
      (if j.val < 62 then
      (22825217147535360000:ℤ)
    else
      (205426954327818240000:ℤ)))))))
def rowRow21 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 10 then
      (54:ℤ)
    else
      (486:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4374:ℤ)
    else
      (39366:ℤ))
    else
      (if j.val < 14 then
      (108:ℤ)
    else
      (972:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-138240:ℤ)
    else
      (-1244160:ℤ))
    else
      (if j.val < 18 then
      (-11197440:ℤ)
    else
      (-100776960:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-906992640:ℤ)
    else
      (-8162933760:ℤ))
    else
      (if j.val < 22 then
      (-3732480:ℤ)
    else
      (-33592320:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-302330880:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (12740198400:ℤ))
    else
      (if j.val < 34 then
      (114661785600:ℤ)
    else
      (1031956070400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (9287604633600:ℤ)
    else
      (83588441702400:ℤ))
    else
      (if j.val < 38 then
      (229323571200:ℤ)
    else
      (2063912140800:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-293534171136000:ℤ)
    else
      (-2641807540224000:ℤ))
    else
      (if j.val < 42 then
      (-23776267862016000:ℤ)
    else
      (-213986410758144000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-1925877696823296000:ℤ)
    else
      (-17332899271409664000:ℤ))
    else
      (if j.val < 46 then
      (-7925422620672000:ℤ)
    else
      (-71328803586048000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-641959232274432000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (27052109211893760000:ℤ))
    else
      (if j.val < 58 then
      (243468982907043840000:ℤ)
    else
      (2191220846163394560000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (19720987615470551040000:ℤ)
    else
      (177488888539234959360000:ℤ))
    else
      (if j.val < 62 then
      (486937965814087680000:ℤ)
    else
      (4382441692326789120000:ℤ)))))))
def rowRow22 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (6:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1458:ℤ)
    else
      (17496:ℤ))
    else
      (if j.val < 6 then
      (196830:ℤ)
    else
      (2125764:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (6:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1458:ℤ)
    else
      (17496:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (6:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (138240:ℤ)
    else
      (3732480:ℤ))
    else
      (if j.val < 18 then
      (55987200:ℤ)
    else
      (705438720:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (8162933760:ℤ)
    else
      (89792271360:ℤ))
    else
      (if j.val < 22 then
      (138240:ℤ)
    else
      (3732480:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (55987200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (114661785600:ℤ)
    else
      (2063912140800:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (27862813900800:ℤ)
    else
      (334353766809600:ℤ))
    else
      (if j.val < 30 then
      (3761479876608000:ℤ)
    else
      (40623982667366400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (426551818007347200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (114661785600:ℤ)
    else
      (2063912140800:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (27862813900800:ℤ)
    else
      (334353766809600:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (114661785600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (2641807540224000:ℤ)
    else
      (71328803586048000:ℤ))
    else
      (if j.val < 42 then
      (1069932053790720000:ℤ)
    else
      (13481143877763072000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (155996093442686976000:ℤ)
    else
      (1715957027869556736000:ℤ))
    else
      (if j.val < 46 then
      (2641807540224000:ℤ)
    else
      (71328803586048000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (1069932053790720000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (2191220846163394560000:ℤ)
    else
      (39441975230941102080000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (532466665617704878080000:ℤ)
    else
      (6389599987412458536960000:ℤ))
    else
      (if j.val < 54 then
      (71882999858390158540800000:ℤ)
    else
      (776336398470613712240640000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (8151532183941443978526720000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (2191220846163394560000:ℤ)
    else
      (39441975230941102080000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (532466665617704878080000:ℤ)
    else
      (6389599987412458536960000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (2191220846163394560000:ℤ)))))))
def rowRow23 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (6:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1458:ℤ)
    else
      (17496:ℤ))
    else
      (if j.val < 6 then
      (196830:ℤ)
    else
      (2125764:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (54:ℤ)
    else
      (972:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (13122:ℤ)
    else
      (157464:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (486:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-138240:ℤ)
    else
      (-3732480:ℤ))
    else
      (if j.val < 18 then
      (-55987200:ℤ)
    else
      (-705438720:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-8162933760:ℤ)
    else
      (-89792271360:ℤ))
    else
      (if j.val < 22 then
      (-1244160:ℤ)
    else
      (-33592320:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-503884800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (12740198400:ℤ)
    else
      (229323571200:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (3095868211200:ℤ)
    else
      (37150418534400:ℤ))
    else
      (if j.val < 30 then
      (417942208512000:ℤ)
    else
      (4513775851929600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (47394646445260800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (114661785600:ℤ)
    else
      (2063912140800:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (27862813900800:ℤ)
    else
      (334353766809600:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (1031956070400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-293534171136000:ℤ)
    else
      (-7925422620672000:ℤ))
    else
      (if j.val < 42 then
      (-118881339310080000:ℤ)
    else
      (-1497904875307008000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-17332899271409664000:ℤ)
    else
      (-190661891985506304000:ℤ))
    else
      (if j.val < 46 then
      (-2641807540224000:ℤ)
    else
      (-71328803586048000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-1069932053790720000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (27052109211893760000:ℤ)
    else
      (486937965814087680000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (6573662538490183680000:ℤ)
    else
      (78883950461882204160000:ℤ))
    else
      (if j.val < 54 then
      (887444442696174796800000:ℤ)
    else
      (9584399981118687805440000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (100636199801746221957120000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (243468982907043840000:ℤ)
    else
      (4382441692326789120000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (59162962846411653120000:ℤ)
    else
      (709955554156939837440000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (2191220846163394560000:ℤ)))))))
def rowRow24 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (25:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-1612800:ℤ)
    else
      (-40320000:ℤ))
    else
      (if j.val < 18 then
      (-1008000000:ℤ)
    else
      (-25200000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-630000000000:ℤ)
    else
      (-15750000000000:ℤ))
    else
      (if j.val < 22 then
      (-1612800:ℤ)
    else
      (-40320000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-1008000000:ℤ)
    else
      (104044953600:ℤ))
    else
      (if j.val < 26 then
      (2601123840000:ℤ)
    else
      (65028096000000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (1625702400000000:ℤ)
    else
      (40642560000000000:ℤ))
    else
      (if j.val < 30 then
      (1016064000000000000:ℤ)
    else
      (25401600000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (635040000000000000000:ℤ)
    else
      (104044953600:ℤ))
    else
      (if j.val < 34 then
      (2601123840000:ℤ)
    else
      (65028096000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (1625702400000000:ℤ)
    else
      (40642560000000000:ℤ))
    else
      (if j.val < 38 then
      (104044953600:ℤ)
    else
      (2601123840000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-167803701166080000:ℤ)
    else
      (-4195092529152000000:ℤ))
    else
      (if j.val < 42 then
      (-104877313228800000000:ℤ)
    else
      (-2621932830720000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-65548320768000000000000:ℤ)
    else
      (-1638708019200000000000000:ℤ))
    else
      (if j.val < 46 then
      (-167803701166080000:ℤ)
    else
      (-4195092529152000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-104877313228800000000:ℤ)
    else
      (10825352369626152960000:ℤ))
    else
      (if j.val < 50 then
      (270633809240653824000000:ℤ)
    else
      (6765845231016345600000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (169146130775408640000000000:ℤ)
    else
      (4228653269385216000000000000:ℤ))
    else
      (if j.val < 54 then
      (105716331734630400000000000000:ℤ)
    else
      (2642908293365760000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (66072707334144000000000000000000:ℤ)
    else
      (10825352369626152960000:ℤ))
    else
      (if j.val < 58 then
      (270633809240653824000000:ℤ)
    else
      (6765845231016345600000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (169146130775408640000000000:ℤ)
    else
      (4228653269385216000000000000:ℤ))
    else
      (if j.val < 62 then
      (10825352369626152960000:ℤ)
    else
      (270633809240653824000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK10L4D3
