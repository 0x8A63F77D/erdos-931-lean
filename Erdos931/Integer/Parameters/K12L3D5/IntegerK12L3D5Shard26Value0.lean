module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard25System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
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

end
end Conjectures.Erdos.P931.IntegerK12L3D5
