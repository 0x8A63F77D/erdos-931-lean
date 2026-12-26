module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard27Value1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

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

end
end Conjectures.Erdos.P931.IntegerK12L3D5
