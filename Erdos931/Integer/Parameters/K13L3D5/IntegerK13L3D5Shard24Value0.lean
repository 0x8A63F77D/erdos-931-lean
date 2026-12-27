module
public import Erdos931.Integer.Parameters.K13L3D5.IntegerK13L3D5Shard23System

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK13L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 60 → ZMod 1009 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 10 then
      (996:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (879:ZMod 1009)*a^12*b^0))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (354:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (719:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 36 then
      (651:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (904:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (231:ZMod 1009)*a^4*b^8
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (334:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (609:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 55 then
      (929:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  996*a^10*b^2+879*a^12*b^0+354*a^8*b^4+719*a^10*b^2+651*a^6*b^6+904*a^8*b^4+231*a^4*b^8+334*a^6*b^6+609*a^2*b^10+929*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (996:ZMod 1009)*5^0*a^10*b^2=(996:ZMod 1009)*a^10*b^2
      rw [show (996:ZMod 1009)*5^0=996 by decide]
    · change (879:ZMod 1009)*5^0*a^12*b^0=(879:ZMod 1009)*a^12*b^0
      rw [show (879:ZMod 1009)*5^0=879 by decide]
    · change (878:ZMod 1009)*5^1*a^8*b^4=(354:ZMod 1009)*a^8*b^4
      rw [show (878:ZMod 1009)*5^1=354 by decide]
    · change (951:ZMod 1009)*5^1*a^10*b^2=(719:ZMod 1009)*a^10*b^2
      rw [show (951:ZMod 1009)*5^1=719 by decide]
    · change (470:ZMod 1009)*5^2*a^6*b^6=(651:ZMod 1009)*a^6*b^6
      rw [show (470:ZMod 1009)*5^2=651 by decide]
    · change (803:ZMod 1009)*5^2*a^8*b^4=(904:ZMod 1009)*a^8*b^4
      rw [show (803:ZMod 1009)*5^2=904 by decide]
    · change (131:ZMod 1009)*5^3*a^4*b^8=(231:ZMod 1009)*a^4*b^8
      rw [show (131:ZMod 1009)*5^3=231 by decide]
    · change (600:ZMod 1009)*5^3*a^6*b^6=(334:ZMod 1009)*a^6*b^6
      rw [show (600:ZMod 1009)*5^3=334 by decide]
    · change (968:ZMod 1009)*5^4*a^2*b^10=(609:ZMod 1009)*a^2*b^10
      rw [show (968:ZMod 1009)*5^4=609 by decide]
    · change (799:ZMod 1009)*5^4*a^4*b^8=(929:ZMod 1009)*a^4*b^8
      rw [show (799:ZMod 1009)*5^4=929 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (9:Fin 60)∉({14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (14:Fin 60)∉({23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (27:Fin 60)∉({35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (35:Fin 60)∉({38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (38:Fin 60)∉({45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (45:Fin 60)∉({47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (47:Fin 60)∉({53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (53:Fin 60)∉({54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (54:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec0 a b 9=(996:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 14=(879:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 23=(354:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 27=(719:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 35=(651:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 38=(904:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 45=(231:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 47=(334:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 53=(609:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 54=(929:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 59=(0:ZMod 1009)*a^0*b^12 from rfl]
    unfold poly0
    ring

def termVec1 (a b : ZMod 1009) : Fin 60 → ZMod 1009 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 10 then
      (881:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (457:ZMod 1009)*a^12*b^0))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (1:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (329:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 36 then
      (468:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (822:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (4:ZMod 1009)*a^4*b^8
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (449:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (556:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 55 then
      (761:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  881*a^10*b^2+457*a^12*b^0+1*a^8*b^4+329*a^10*b^2+468*a^6*b^6+822*a^8*b^4+4*a^4*b^8+449*a^6*b^6+556*a^2*b^10+761*a^4*b^8
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (881:ZMod 1009)*5^0*a^10*b^2=(881:ZMod 1009)*a^10*b^2
      rw [show (881:ZMod 1009)*5^0=881 by decide]
    · change (457:ZMod 1009)*5^0*a^12*b^0=(457:ZMod 1009)*a^12*b^0
      rw [show (457:ZMod 1009)*5^0=457 by decide]
    · change (202:ZMod 1009)*5^1*a^8*b^4=(1:ZMod 1009)*a^8*b^4
      rw [show (202:ZMod 1009)*5^1=1 by decide]
    · change (873:ZMod 1009)*5^1*a^10*b^2=(329:ZMod 1009)*a^10*b^2
      rw [show (873:ZMod 1009)*5^1=329 by decide]
    · change (947:ZMod 1009)*5^2*a^6*b^6=(468:ZMod 1009)*a^6*b^6
      rw [show (947:ZMod 1009)*5^2=468 by decide]
    · change (719:ZMod 1009)*5^2*a^8*b^4=(822:ZMod 1009)*a^8*b^4
      rw [show (719:ZMod 1009)*5^2=822 by decide]
    · change (557:ZMod 1009)*5^3*a^4*b^8=(4:ZMod 1009)*a^4*b^8
      rw [show (557:ZMod 1009)*5^3=4 by decide]
    · change (722:ZMod 1009)*5^3*a^6*b^6=(449:ZMod 1009)*a^6*b^6
      rw [show (722:ZMod 1009)*5^3=449 by decide]
    · change (955:ZMod 1009)*5^4*a^2*b^10=(556:ZMod 1009)*a^2*b^10
      rw [show (955:ZMod 1009)*5^4=556 by decide]
    · change (358:ZMod 1009)*5^4*a^4*b^8=(761:ZMod 1009)*a^4*b^8
      rw [show (358:ZMod 1009)*5^4=761 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (9:Fin 60)∉({14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (14:Fin 60)∉({23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (27:Fin 60)∉({35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (35:Fin 60)∉({38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (38:Fin 60)∉({45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (45:Fin 60)∉({47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (47:Fin 60)∉({53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (53:Fin 60)∉({54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (54:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec1 a b 9=(881:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 14=(457:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 23=(1:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 27=(329:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 35=(468:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 38=(822:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 45=(4:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 47=(449:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 53=(556:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 54=(761:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 59=(0:ZMod 1009)*a^0*b^12 from rfl]
    unfold poly1
    ring

def termVec2 (a b : ZMod 1009) : Fin 60 → ZMod 1009 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 10 then
      (78:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (550:ZMod 1009)*a^12*b^0))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (343:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (84:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 36 then
      (221:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (57:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (393:ZMod 1009)*a^4*b^8
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (230:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (622:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 55 then
      (589:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  78*a^10*b^2+550*a^12*b^0+343*a^8*b^4+84*a^10*b^2+221*a^6*b^6+57*a^8*b^4+393*a^4*b^8+230*a^6*b^6+622*a^2*b^10+589*a^4*b^8
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (78:ZMod 1009)*5^0*a^10*b^2=(78:ZMod 1009)*a^10*b^2
      rw [show (78:ZMod 1009)*5^0=78 by decide]
    · change (550:ZMod 1009)*5^0*a^12*b^0=(550:ZMod 1009)*a^12*b^0
      rw [show (550:ZMod 1009)*5^0=550 by decide]
    · change (674:ZMod 1009)*5^1*a^8*b^4=(343:ZMod 1009)*a^8*b^4
      rw [show (674:ZMod 1009)*5^1=343 by decide]
    · change (824:ZMod 1009)*5^1*a^10*b^2=(84:ZMod 1009)*a^10*b^2
      rw [show (824:ZMod 1009)*5^1=84 by decide]
    · change (251:ZMod 1009)*5^2*a^6*b^6=(221:ZMod 1009)*a^6*b^6
      rw [show (251:ZMod 1009)*5^2=221 by decide]
    · change (83:ZMod 1009)*5^2*a^8*b^4=(57:ZMod 1009)*a^8*b^4
      rw [show (83:ZMod 1009)*5^2=57 by decide]
    · change (996:ZMod 1009)*5^3*a^4*b^8=(393:ZMod 1009)*a^4*b^8
      rw [show (996:ZMod 1009)*5^3=393 by decide]
    · change (244:ZMod 1009)*5^3*a^6*b^6=(230:ZMod 1009)*a^6*b^6
      rw [show (244:ZMod 1009)*5^3=230 by decide]
    · change (876:ZMod 1009)*5^4*a^2*b^10=(622:ZMod 1009)*a^2*b^10
      rw [show (876:ZMod 1009)*5^4=622 by decide]
    · change (411:ZMod 1009)*5^4*a^4*b^8=(589:ZMod 1009)*a^4*b^8
      rw [show (411:ZMod 1009)*5^4=589 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (9:Fin 60)∉({14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (14:Fin 60)∉({23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (27:Fin 60)∉({35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (35:Fin 60)∉({38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (38:Fin 60)∉({45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (45:Fin 60)∉({47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (47:Fin 60)∉({53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (53:Fin 60)∉({54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (54:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec2 a b 9=(78:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 14=(550:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 23=(343:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 27=(84:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 35=(221:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 38=(57:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 45=(393:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 47=(230:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 53=(622:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 54=(589:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 59=(0:ZMod 1009)*a^0*b^12 from rfl]
    unfold poly2
    ring

def termVec3 (a b : ZMod 1009) : Fin 60 → ZMod 1009 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 10 then
      (170:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (115:ZMod 1009)*a^12*b^0))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (71:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (358:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 36 then
      (165:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (676:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (227:ZMod 1009)*a^4*b^8
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (717:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (200:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 55 then
      (471:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (98:ZMod 1009)*a^0*b^12))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  170*a^10*b^2+115*a^12*b^0+71*a^8*b^4+358*a^10*b^2+165*a^6*b^6+676*a^8*b^4+227*a^4*b^8+717*a^6*b^6+200*a^2*b^10+471*a^4*b^8+98*a^0*b^12
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (170:ZMod 1009)*5^0*a^10*b^2=(170:ZMod 1009)*a^10*b^2
      rw [show (170:ZMod 1009)*5^0=170 by decide]
    · change (115:ZMod 1009)*5^0*a^12*b^0=(115:ZMod 1009)*a^12*b^0
      rw [show (115:ZMod 1009)*5^0=115 by decide]
    · change (216:ZMod 1009)*5^1*a^8*b^4=(71:ZMod 1009)*a^8*b^4
      rw [show (216:ZMod 1009)*5^1=71 by decide]
    · change (677:ZMod 1009)*5^1*a^10*b^2=(358:ZMod 1009)*a^10*b^2
      rw [show (677:ZMod 1009)*5^1=358 by decide]
    · change (612:ZMod 1009)*5^2*a^6*b^6=(165:ZMod 1009)*a^6*b^6
      rw [show (612:ZMod 1009)*5^2=165 by decide]
    · change (471:ZMod 1009)*5^2*a^8*b^4=(676:ZMod 1009)*a^8*b^4
      rw [show (471:ZMod 1009)*5^2=676 by decide]
    · change (583:ZMod 1009)*5^3*a^4*b^8=(227:ZMod 1009)*a^4*b^8
      rw [show (583:ZMod 1009)*5^3=227 by decide]
    · change (708:ZMod 1009)*5^3*a^6*b^6=(717:ZMod 1009)*a^6*b^6
      rw [show (708:ZMod 1009)*5^3=717 by decide]
    · change (525:ZMod 1009)*5^4*a^2*b^10=(200:ZMod 1009)*a^2*b^10
      rw [show (525:ZMod 1009)*5^4=200 by decide]
    · change (858:ZMod 1009)*5^4*a^4*b^8=(471:ZMod 1009)*a^4*b^8
      rw [show (858:ZMod 1009)*5^4=471 by decide]
    · change (1:ZMod 1009)*5^5*a^0*b^12=(98:ZMod 1009)*a^0*b^12
      rw [show (1:ZMod 1009)*5^5=98 by decide]
  · rw [Finset.sum_insert (by decide : (9:Fin 60)∉({14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (14:Fin 60)∉({23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (27:Fin 60)∉({35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (35:Fin 60)∉({38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (38:Fin 60)∉({45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (45:Fin 60)∉({47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (47:Fin 60)∉({53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (53:Fin 60)∉({54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (54:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec3 a b 9=(170:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 14=(115:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 23=(71:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 27=(358:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 35=(165:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 38=(676:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 45=(227:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 47=(717:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 53=(200:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 54=(471:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 59=(98:ZMod 1009)*a^0*b^12 from rfl]
    unfold poly3
    ring
end
end Conjectures.Erdos.P931.IntegerK13L3D5
