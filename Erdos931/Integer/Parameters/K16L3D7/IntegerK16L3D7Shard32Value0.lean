module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard31System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 84 → ZMod 1009 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 3 then
      (0:ZMod 1009)
    else
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (if i.val < 9 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      (0:ZMod 1009)
    else
      (194:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 13 then
      (0:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (238:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (160:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (210:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      (885:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 45 then
      (0:ZMod 1009)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (633:ZMod 1009)*a^8*b^4)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 50 then
      (0:ZMod 1009)
    else
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (324:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (120:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 66 then
      (0:ZMod 1009)
    else
      (if i.val < 67 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (564:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (383:ZMod 1009)*a^4*b^8))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 76 then
      (0:ZMod 1009)
    else
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      (0:ZMod 1009)
    else
      (if i.val < 80 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 82 then
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  194*a^10*b^2+238*a^12*b^0+160*a^8*b^4+210*a^10*b^2+885*a^6*b^6+633*a^8*b^4+324*a^4*b^8+120*a^6*b^6+564*a^2*b^10+383*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (194:ZMod 1009)*7^0*a^10*b^2=(194:ZMod 1009)*a^10*b^2
      rw [show (194:ZMod 1009)*7^0=194 by decide]
    · change (238:ZMod 1009)*7^0*a^12*b^0=(238:ZMod 1009)*a^12*b^0
      rw [show (238:ZMod 1009)*7^0=238 by decide]
    · change (167:ZMod 1009)*7^1*a^8*b^4=(160:ZMod 1009)*a^8*b^4
      rw [show (167:ZMod 1009)*7^1=160 by decide]
    · change (30:ZMod 1009)*7^1*a^10*b^2=(210:ZMod 1009)*a^10*b^2
      rw [show (30:ZMod 1009)*7^1=210 by decide]
    · change (677:ZMod 1009)*7^2*a^6*b^6=(885:ZMod 1009)*a^6*b^6
      rw [show (677:ZMod 1009)*7^2=885 by decide]
    · change (816:ZMod 1009)*7^2*a^8*b^4=(633:ZMod 1009)*a^8*b^4
      rw [show (816:ZMod 1009)*7^2=633 by decide]
    · change (654:ZMod 1009)*7^3*a^4*b^8=(324:ZMod 1009)*a^4*b^8
      rw [show (654:ZMod 1009)*7^3=324 by decide]
    · change (18:ZMod 1009)*7^3*a^6*b^6=(120:ZMod 1009)*a^6*b^6
      rw [show (18:ZMod 1009)*7^3=120 by decide]
    · change (531:ZMod 1009)*7^4*a^2*b^10=(564:ZMod 1009)*a^2*b^10
      rw [show (531:ZMod 1009)*7^4=564 by decide]
    · change (1:ZMod 1009)*7^4*a^4*b^8=(383:ZMod 1009)*a^4*b^8
      rw [show (1:ZMod 1009)*7^4=383 by decide]
    · change (0:ZMod 1009)*7^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*7^5=0 by decide]
    · change (0:ZMod 1009)*7^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*7^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 84)∉({16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (16:Fin 84)∉({27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (27:Fin 84)∉({31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (31:Fin 84)∉({42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (42:Fin 84)∉({46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (46:Fin 84)∉({56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (56:Fin 84)∉({59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (59:Fin 84)∉({69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (69:Fin 84)∉({72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (72:Fin 84)∉({81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (81:Fin 84)∉({83}:Finset (Fin 84))),
    Finset.sum_singleton]
    rw [show termVec0 a b 11=(194:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 16=(238:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 27=(160:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 31=(210:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 42=(885:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 46=(633:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 56=(324:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 59=(120:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 69=(564:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 72=(383:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 81=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 83=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

end
end Conjectures.Erdos.P931.IntegerK16L3D7
