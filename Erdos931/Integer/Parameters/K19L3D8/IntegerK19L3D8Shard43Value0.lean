module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard42System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 102 → ZMod 1009 := fun i =>
  (if i.val < 51 then
      (if i.val < 25 then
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
      (0:ZMod 1009))))
    else
      (if i.val < 9 then
      (if i.val < 7 then
      (0:ZMod 1009)
    else
      (if i.val < 8 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (993:ZMod 1009)*a^10*b^2))
    else
      (if i.val < 16 then
      (0:ZMod 1009)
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
      (if i.val < 23 then
      (if i.val < 22 then
      (219:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 38 then
      (if i.val < 31 then
      (if i.val < 28 then
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 34 then
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (556:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 42 then
      (628:ZMod 1009)*a^10*b^2
    else
      (if i.val < 43 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 47 then
      (if i.val < 45 then
      (0:ZMod 1009)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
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
      (0:ZMod 1009)))))))
    else
      (if i.val < 76 then
      (if i.val < 63 then
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 52 then
      (0:ZMod 1009)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 55 then
      (382:ZMod 1009)*a^6*b^6
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (759:ZMod 1009)*a^8*b^4))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 69 then
      (if i.val < 66 then
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (if i.val < 65 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 67 then
      (0:ZMod 1009)
    else
      (if i.val < 68 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 72 then
      (if i.val < 70 then
      (0:ZMod 1009)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (259:ZMod 1009)*a^4*b^8))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (922:ZMod 1009)*a^6*b^6)))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 80 then
      (0:ZMod 1009)
    else
      (if i.val < 81 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 85 then
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (if i.val < 84 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 87 then
      (if i.val < 86 then
      (0:ZMod 1009)
    else
      (360:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (0:ZMod 1009)*a^4*b^8
    else
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 98 then
      (if i.val < 96 then
      (0:ZMod 1009)
    else
      (if i.val < 97 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 100 then
      (if i.val < 99 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  993*a^10*b^2+219*a^12*b^0+556*a^8*b^4+628*a^10*b^2+382*a^6*b^6+759*a^8*b^4+259*a^4*b^8+922*a^6*b^6+360*a^2*b^10
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 8
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({14,21,35,41,54,59,71,75,86,89,99,101}:Finset (Fin 102)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (993:ZMod 1009)*8^0*a^10*b^2=(993:ZMod 1009)*a^10*b^2
      rw [show (993:ZMod 1009)*8^0=993 by decide]
    · change (219:ZMod 1009)*8^0*a^12*b^0=(219:ZMod 1009)*a^12*b^0
      rw [show (219:ZMod 1009)*8^0=219 by decide]
    · change (574:ZMod 1009)*8^1*a^8*b^4=(556:ZMod 1009)*a^8*b^4
      rw [show (574:ZMod 1009)*8^1=556 by decide]
    · change (583:ZMod 1009)*8^1*a^10*b^2=(628:ZMod 1009)*a^10*b^2
      rw [show (583:ZMod 1009)*8^1=628 by decide]
    · change (542:ZMod 1009)*8^2*a^6*b^6=(382:ZMod 1009)*a^6*b^6
      rw [show (542:ZMod 1009)*8^2=382 by decide]
    · change (406:ZMod 1009)*8^2*a^8*b^4=(759:ZMod 1009)*a^8*b^4
      rw [show (406:ZMod 1009)*8^2=759 by decide]
    · change (909:ZMod 1009)*8^3*a^4*b^8=(259:ZMod 1009)*a^4*b^8
      rw [show (909:ZMod 1009)*8^3=259 by decide]
    · change (392:ZMod 1009)*8^3*a^6*b^6=(922:ZMod 1009)*a^6*b^6
      rw [show (392:ZMod 1009)*8^3=922 by decide]
    · change (6:ZMod 1009)*8^4*a^2*b^10=(360:ZMod 1009)*a^2*b^10
      rw [show (6:ZMod 1009)*8^4=360 by decide]
    · change (0:ZMod 1009)*8^4*a^4*b^8=(0:ZMod 1009)*a^4*b^8
      rw [show (0:ZMod 1009)*8^4=0 by decide]
    · change (0:ZMod 1009)*8^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*8^5=0 by decide]
    · change (0:ZMod 1009)*8^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*8^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (14:Fin 102)∉({21,35,41,54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (21:Fin 102)∉({35,41,54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (35:Fin 102)∉({41,54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (41:Fin 102)∉({54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (54:Fin 102)∉({59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (59:Fin 102)∉({71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (71:Fin 102)∉({75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (75:Fin 102)∉({86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (86:Fin 102)∉({89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (89:Fin 102)∉({99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (99:Fin 102)∉({101}:Finset (Fin 102))),
    Finset.sum_singleton]
    rw [show termVec0 a b 14=(993:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 21=(219:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 35=(556:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 41=(628:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 54=(382:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 59=(759:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 71=(259:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 75=(922:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 86=(360:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 89=(0:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 99=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 101=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

end
end Conjectures.Erdos.P931.IntegerK19L3D8
