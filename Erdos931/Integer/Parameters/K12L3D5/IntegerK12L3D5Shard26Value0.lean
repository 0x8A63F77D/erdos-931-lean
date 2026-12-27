module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard25System

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK12L3D5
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
      (742:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (570:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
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
      (517:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (576:ZMod 1009)*a^10*b^2)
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
      (0:ZMod 1009))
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
      (998:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (687:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (93:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (523:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (644:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (680:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  742*a^10*b^2+570*a^12*b^0+517*a^8*b^4+576*a^10*b^2+998*a^6*b^6+687*a^8*b^4+93*a^4*b^8+523*a^6*b^6+644*a^2*b^10+680*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({8,12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (742:ZMod 1009)*5^0*a^10*b^2=(742:ZMod 1009)*a^10*b^2
      rw [show (742:ZMod 1009)*5^0=742 by decide]
    · change (570:ZMod 1009)*5^0*a^12*b^0=(570:ZMod 1009)*a^12*b^0
      rw [show (570:ZMod 1009)*5^0=570 by decide]
    · change (507:ZMod 1009)*5^1*a^8*b^4=(517:ZMod 1009)*a^8*b^4
      rw [show (507:ZMod 1009)*5^1=517 by decide]
    · change (317:ZMod 1009)*5^1*a^10*b^2=(576:ZMod 1009)*a^10*b^2
      rw [show (317:ZMod 1009)*5^1=576 by decide]
    · change (161:ZMod 1009)*5^2*a^6*b^6=(998:ZMod 1009)*a^6*b^6
      rw [show (161:ZMod 1009)*5^2=998 by decide]
    · change (310:ZMod 1009)*5^2*a^8*b^4=(687:ZMod 1009)*a^8*b^4
      rw [show (310:ZMod 1009)*5^2=687 by decide]
    · change (590:ZMod 1009)*5^3*a^4*b^8=(93:ZMod 1009)*a^4*b^8
      rw [show (590:ZMod 1009)*5^3=93 by decide]
    · change (432:ZMod 1009)*5^3*a^6*b^6=(523:ZMod 1009)*a^6*b^6
      rw [show (432:ZMod 1009)*5^3=523 by decide]
    · change (177:ZMod 1009)*5^4*a^2*b^10=(644:ZMod 1009)*a^2*b^10
      rw [show (177:ZMod 1009)*5^4=644 by decide]
    · change (776:ZMod 1009)*5^4*a^4*b^8=(680:ZMod 1009)*a^4*b^8
      rw [show (776:ZMod 1009)*5^4=680 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
    · change (0:ZMod 1009)*5^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (8:Fin 60)∉({12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (12:Fin 60)∉({20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (20:Fin 60)∉({23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (31:Fin 60)∉({34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (34:Fin 60)∉({41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (41:Fin 60)∉({43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (43:Fin 60)∉({50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (50:Fin 60)∉({52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (52:Fin 60)∉({58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (58:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec0 a b 8=(742:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 12=(570:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 20=(517:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 23=(576:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 31=(998:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 34=(687:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 41=(93:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 43=(523:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 50=(644:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 52=(680:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 58=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 59=(0:ZMod 1009)*a^2*b^10 from rfl]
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
      (31:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (847:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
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
      (603:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (673:ZMod 1009)*a^10*b^2)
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
      (0:ZMod 1009))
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
      (178:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (487:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (59:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (773:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (711:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (806:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  31*a^10*b^2+847*a^12*b^0+603*a^8*b^4+673*a^10*b^2+178*a^6*b^6+487*a^8*b^4+59*a^4*b^8+773*a^6*b^6+711*a^2*b^10+806*a^4*b^8
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({8,12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (31:ZMod 1009)*5^0*a^10*b^2=(31:ZMod 1009)*a^10*b^2
      rw [show (31:ZMod 1009)*5^0=31 by decide]
    · change (847:ZMod 1009)*5^0*a^12*b^0=(847:ZMod 1009)*a^12*b^0
      rw [show (847:ZMod 1009)*5^0=847 by decide]
    · change (726:ZMod 1009)*5^1*a^8*b^4=(603:ZMod 1009)*a^8*b^4
      rw [show (726:ZMod 1009)*5^1=603 by decide]
    · change (740:ZMod 1009)*5^1*a^10*b^2=(673:ZMod 1009)*a^10*b^2
      rw [show (740:ZMod 1009)*5^1=673 by decide]
    · change (330:ZMod 1009)*5^2*a^6*b^6=(178:ZMod 1009)*a^6*b^6
      rw [show (330:ZMod 1009)*5^2=178 by decide]
    · change (302:ZMod 1009)*5^2*a^8*b^4=(487:ZMod 1009)*a^8*b^4
      rw [show (302:ZMod 1009)*5^2=487 by decide]
    · change (396:ZMod 1009)*5^3*a^4*b^8=(59:ZMod 1009)*a^4*b^8
      rw [show (396:ZMod 1009)*5^3=59 by decide]
    · change (434:ZMod 1009)*5^3*a^6*b^6=(773:ZMod 1009)*a^6*b^6
      rw [show (434:ZMod 1009)*5^3=773 by decide]
    · change (479:ZMod 1009)*5^4*a^2*b^10=(711:ZMod 1009)*a^2*b^10
      rw [show (479:ZMod 1009)*5^4=711 by decide]
    · change (350:ZMod 1009)*5^4*a^4*b^8=(806:ZMod 1009)*a^4*b^8
      rw [show (350:ZMod 1009)*5^4=806 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
    · change (0:ZMod 1009)*5^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (8:Fin 60)∉({12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (12:Fin 60)∉({20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (20:Fin 60)∉({23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (31:Fin 60)∉({34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (34:Fin 60)∉({41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (41:Fin 60)∉({43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (43:Fin 60)∉({50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (50:Fin 60)∉({52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (52:Fin 60)∉({58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (58:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec1 a b 8=(31:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 12=(847:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 20=(603:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 23=(673:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 31=(178:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 34=(487:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 41=(59:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 43=(773:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 50=(711:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 52=(806:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 58=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec1 a b 59=(0:ZMod 1009)*a^2*b^10 from rfl]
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
      (728:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (503:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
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
      (1006:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (691:ZMod 1009)*a^10*b^2)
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
      (0:ZMod 1009))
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
      (400:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (182:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (701:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (221:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (639:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (687:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  728*a^10*b^2+503*a^12*b^0+1006*a^8*b^4+691*a^10*b^2+400*a^6*b^6+182*a^8*b^4+701*a^4*b^8+221*a^6*b^6+639*a^2*b^10+687*a^4*b^8
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({8,12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (728:ZMod 1009)*5^0*a^10*b^2=(728:ZMod 1009)*a^10*b^2
      rw [show (728:ZMod 1009)*5^0=728 by decide]
    · change (503:ZMod 1009)*5^0*a^12*b^0=(503:ZMod 1009)*a^12*b^0
      rw [show (503:ZMod 1009)*5^0=503 by decide]
    · change (403:ZMod 1009)*5^1*a^8*b^4=(1006:ZMod 1009)*a^8*b^4
      rw [show (403:ZMod 1009)*5^1=1006 by decide]
    · change (340:ZMod 1009)*5^1*a^10*b^2=(691:ZMod 1009)*a^10*b^2
      rw [show (340:ZMod 1009)*5^1=691 by decide]
    · change (16:ZMod 1009)*5^2*a^6*b^6=(400:ZMod 1009)*a^6*b^6
      rw [show (16:ZMod 1009)*5^2=400 by decide]
    · change (88:ZMod 1009)*5^2*a^8*b^4=(182:ZMod 1009)*a^8*b^4
      rw [show (88:ZMod 1009)*5^2=182 by decide]
    · change (498:ZMod 1009)*5^3*a^4*b^8=(701:ZMod 1009)*a^4*b^8
      rw [show (498:ZMod 1009)*5^3=701 by decide]
    · change (252:ZMod 1009)*5^3*a^6*b^6=(221:ZMod 1009)*a^6*b^6
      rw [show (252:ZMod 1009)*5^3=221 by decide]
    · change (290:ZMod 1009)*5^4*a^2*b^10=(639:ZMod 1009)*a^2*b^10
      rw [show (290:ZMod 1009)*5^4=639 by decide]
    · change (416:ZMod 1009)*5^4*a^4*b^8=(687:ZMod 1009)*a^4*b^8
      rw [show (416:ZMod 1009)*5^4=687 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
    · change (0:ZMod 1009)*5^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (8:Fin 60)∉({12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (12:Fin 60)∉({20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (20:Fin 60)∉({23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (31:Fin 60)∉({34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (34:Fin 60)∉({41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (41:Fin 60)∉({43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (43:Fin 60)∉({50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (50:Fin 60)∉({52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (52:Fin 60)∉({58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (58:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec2 a b 8=(728:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 12=(503:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 20=(1006:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 23=(691:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 31=(400:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 34=(182:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 41=(701:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 43=(221:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 50=(639:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 52=(687:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 58=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 59=(0:ZMod 1009)*a^2*b^10 from rfl]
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
      (376:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (827:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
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
      (132:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (11:ZMod 1009)*a^10*b^2)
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
      (0:ZMod 1009))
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
      (182:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (688:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (902:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (451:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (637:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (941:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  376*a^10*b^2+827*a^12*b^0+132*a^8*b^4+11*a^10*b^2+182*a^6*b^6+688*a^8*b^4+902*a^4*b^8+451*a^6*b^6+637*a^2*b^10+941*a^4*b^8
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({8,12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (376:ZMod 1009)*5^0*a^10*b^2=(376:ZMod 1009)*a^10*b^2
      rw [show (376:ZMod 1009)*5^0=376 by decide]
    · change (827:ZMod 1009)*5^0*a^12*b^0=(827:ZMod 1009)*a^12*b^0
      rw [show (827:ZMod 1009)*5^0=827 by decide]
    · change (430:ZMod 1009)*5^1*a^8*b^4=(132:ZMod 1009)*a^8*b^4
      rw [show (430:ZMod 1009)*5^1=132 by decide]
    · change (204:ZMod 1009)*5^1*a^10*b^2=(11:ZMod 1009)*a^10*b^2
      rw [show (204:ZMod 1009)*5^1=11 by decide]
    · change (88:ZMod 1009)*5^2*a^6*b^6=(182:ZMod 1009)*a^6*b^6
      rw [show (88:ZMod 1009)*5^2=182 by decide]
    · change (754:ZMod 1009)*5^2*a^8*b^4=(688:ZMod 1009)*a^8*b^4
      rw [show (754:ZMod 1009)*5^2=688 by decide]
    · change (992:ZMod 1009)*5^3*a^4*b^8=(902:ZMod 1009)*a^4*b^8
      rw [show (992:ZMod 1009)*5^3=902 by decide]
    · change (496:ZMod 1009)*5^3*a^6*b^6=(451:ZMod 1009)*a^6*b^6
      rw [show (496:ZMod 1009)*5^3=451 by decide]
    · change (537:ZMod 1009)*5^4*a^2*b^10=(637:ZMod 1009)*a^2*b^10
      rw [show (537:ZMod 1009)*5^4=637 by decide]
    · change (326:ZMod 1009)*5^4*a^4*b^8=(941:ZMod 1009)*a^4*b^8
      rw [show (326:ZMod 1009)*5^4=941 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
    · change (0:ZMod 1009)*5^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (8:Fin 60)∉({12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (12:Fin 60)∉({20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (20:Fin 60)∉({23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (31:Fin 60)∉({34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (34:Fin 60)∉({41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (41:Fin 60)∉({43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (43:Fin 60)∉({50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (50:Fin 60)∉({52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (52:Fin 60)∉({58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (58:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec3 a b 8=(376:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 12=(827:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 20=(132:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 23=(11:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 31=(182:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 34=(688:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 41=(902:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 43=(451:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 50=(637:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 52=(941:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 58=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec3 a b 59=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly3
    ring
end
end Conjectures.Erdos.P931.IntegerK12L3D5
