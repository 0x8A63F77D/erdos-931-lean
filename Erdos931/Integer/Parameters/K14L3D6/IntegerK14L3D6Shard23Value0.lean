module
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6Shard22System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK14L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 66 → ZMod 1009 := fun i =>
  (if i.val < 33 then
      (if i.val < 16 then
      (if i.val < 8 then
      (if i.val < 4 then
      (if i.val < 2 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 3 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 6 then
      (if i.val < 5 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 7 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 12 then
      (if i.val < 10 then
      (if i.val < 9 then
      (0:ZMod 1009)
    else
      (706:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 11 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 14 then
      (if i.val < 13 then
      (0:ZMod 1009)
    else
      (308:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 15 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 24 then
      (if i.val < 20 then
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 22 then
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 23 then
      (534:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 26 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (784:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 30 then
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 49 then
      (if i.val < 41 then
      (if i.val < 37 then
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (652:ZMod 1009)*a^6*b^6)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (493:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 47 then
      (if i.val < 46 then
      (40:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 48 then
      (871:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 53 then
      (if i.val < 51 then
      (if i.val < 50 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 52 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 56 then
      (206:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 61 then
      (if i.val < 59 then
      (if i.val < 58 then
      (316:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 60 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 63 then
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (if i.val < 65 then
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  706*a^10*b^2+308*a^12*b^0+534*a^8*b^4+784*a^10*b^2+652*a^6*b^6+493*a^8*b^4+40*a^4*b^8+871*a^6*b^6+206*a^2*b^10+316*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,13,22,25,34,37,45,47,55,57,64,65}:Finset (Fin 66)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (706:ZMod 1009)*6^0*a^10*b^2=(706:ZMod 1009)*a^10*b^2
      rw [show (706:ZMod 1009)*6^0=706 by decide]
    · change (308:ZMod 1009)*6^0*a^12*b^0=(308:ZMod 1009)*a^12*b^0
      rw [show (308:ZMod 1009)*6^0=308 by decide]
    · change (89:ZMod 1009)*6^1*a^8*b^4=(534:ZMod 1009)*a^8*b^4
      rw [show (89:ZMod 1009)*6^1=534 by decide]
    · change (467:ZMod 1009)*6^1*a^10*b^2=(784:ZMod 1009)*a^10*b^2
      rw [show (467:ZMod 1009)*6^1=784 by decide]
    · change (915:ZMod 1009)*6^2*a^6*b^6=(652:ZMod 1009)*a^6*b^6
      rw [show (915:ZMod 1009)*6^2=652 by decide]
    · change (322:ZMod 1009)*6^2*a^8*b^4=(493:ZMod 1009)*a^8*b^4
      rw [show (322:ZMod 1009)*6^2=493 by decide]
    · change (486:ZMod 1009)*6^3*a^4*b^8=(40:ZMod 1009)*a^4*b^8
      rw [show (486:ZMod 1009)*6^3=40 by decide]
    · change (644:ZMod 1009)*6^3*a^6*b^6=(871:ZMod 1009)*a^6*b^6
      rw [show (644:ZMod 1009)*6^3=871 by decide]
    · change (64:ZMod 1009)*6^4*a^2*b^10=(206:ZMod 1009)*a^2*b^10
      rw [show (64:ZMod 1009)*6^4=206 by decide]
    · change (539:ZMod 1009)*6^4*a^4*b^8=(316:ZMod 1009)*a^4*b^8
      rw [show (539:ZMod 1009)*6^4=316 by decide]
    · change (0:ZMod 1009)*6^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*6^5=0 by decide]
    · change (0:ZMod 1009)*6^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*6^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (9:Fin 66)∉({13,22,25,34,37,45,47,55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (13:Fin 66)∉({22,25,34,37,45,47,55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (22:Fin 66)∉({25,34,37,45,47,55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (25:Fin 66)∉({34,37,45,47,55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (34:Fin 66)∉({37,45,47,55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (37:Fin 66)∉({45,47,55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (45:Fin 66)∉({47,55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (47:Fin 66)∉({55,57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (55:Fin 66)∉({57,64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (57:Fin 66)∉({64,65}:Finset (Fin 66))),
    Finset.sum_insert (by decide : (64:Fin 66)∉({65}:Finset (Fin 66))),
    Finset.sum_singleton]
    rw [show termVec0 a b 9=(706:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 13=(308:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 22=(534:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 25=(784:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 34=(652:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 37=(493:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 45=(40:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 47=(871:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 55=(206:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 57=(316:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 64=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 65=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

end
end Conjectures.Erdos.P931.IntegerK14L3D6
