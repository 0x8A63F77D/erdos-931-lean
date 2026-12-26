module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard42Value1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec2 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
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
      (if i.val < 11 then
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (if i.val < 15 then
      (0:ZMod 1009)
    else
      (552:ZMod 1009)*a^10*b^2))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (988:ZMod 1009)*a^12*b^0))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (760:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (451:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (161:ZMod 1009)*a^6*b^6
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (397:ZMod 1009)*a^8*b^4))
    else
      (if i.val < 65 then
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 66 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (0:ZMod 1009)
    else
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 73 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (if i.val < 76 then
      (480:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 80 then
      (757:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 85 then
      (0:ZMod 1009)
    else
      (if i.val < 86 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (if i.val < 89 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (370:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (604:ZMod 1009)*a^4*b^8
    else
      (if i.val < 96 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      (0:ZMod 1009)
    else
      (if i.val < 103 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  552*a^10*b^2+988*a^12*b^0+760*a^8*b^4+451*a^10*b^2+161*a^6*b^6+397*a^8*b^4+480*a^4*b^8+757*a^6*b^6+370*a^2*b^10+604*a^4*b^8
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (552:ZMod 1009)*9^0*a^10*b^2=(552:ZMod 1009)*a^10*b^2
      rw [show (552:ZMod 1009)*9^0=552 by decide]
    · change (988:ZMod 1009)*9^0*a^12*b^0=(988:ZMod 1009)*a^12*b^0
      rw [show (988:ZMod 1009)*9^0=988 by decide]
    · change (645:ZMod 1009)*9^1*a^8*b^4=(760:ZMod 1009)*a^8*b^4
      rw [show (645:ZMod 1009)*9^1=760 by decide]
    · change (947:ZMod 1009)*9^1*a^10*b^2=(451:ZMod 1009)*a^10*b^2
      rw [show (947:ZMod 1009)*9^1=451 by decide]
    · change (575:ZMod 1009)*9^2*a^6*b^6=(161:ZMod 1009)*a^6*b^6
      rw [show (575:ZMod 1009)*9^2=161 by decide]
    · change (553:ZMod 1009)*9^2*a^8*b^4=(397:ZMod 1009)*a^8*b^4
      rw [show (553:ZMod 1009)*9^2=397 by decide]
    · change (719:ZMod 1009)*9^3*a^4*b^8=(480:ZMod 1009)*a^4*b^8
      rw [show (719:ZMod 1009)*9^3=480 by decide]
    · change (909:ZMod 1009)*9^3*a^6*b^6=(757:ZMod 1009)*a^6*b^6
      rw [show (909:ZMod 1009)*9^3=757 by decide]
    · change (148:ZMod 1009)*9^4*a^2*b^10=(370:ZMod 1009)*a^2*b^10
      rw [show (148:ZMod 1009)*9^4=370 by decide]
    · change (847:ZMod 1009)*9^4*a^4*b^8=(604:ZMod 1009)*a^4*b^8
      rw [show (847:ZMod 1009)*9^4=604 by decide]
    · change (0:ZMod 1009)*9^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*9^5=0 by decide]
    · change (0:ZMod 1009)*9^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*9^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (15:Fin 108)∉({22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (22:Fin 108)∉({37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (37:Fin 108)∉({43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (43:Fin 108)∉({57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (57:Fin 108)∉({62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (62:Fin 108)∉({75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (75:Fin 108)∉({79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (79:Fin 108)∉({91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (91:Fin 108)∉({94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (94:Fin 108)∉({105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (105:Fin 108)∉({107}:Finset (Fin 108))),
    Finset.sum_singleton]
    rw [show termVec2 a b 15=(552:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 22=(988:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 37=(760:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 43=(451:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 57=(161:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 62=(397:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 75=(480:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 79=(757:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 91=(370:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 94=(604:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly2
    ring

end
end Conjectures.Erdos.P931.IntegerK21L3D9
