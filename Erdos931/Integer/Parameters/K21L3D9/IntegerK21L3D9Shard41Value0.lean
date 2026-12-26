module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard40System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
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
      (413:ZMod 1009)*a^10*b^2))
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
      (179:ZMod 1009)*a^12*b^0))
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
      (193:ZMod 1009)*a^8*b^4)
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
      (669:ZMod 1009)*a^10*b^2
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
      (744:ZMod 1009)*a^6*b^6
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
      (217:ZMod 1009)*a^8*b^4))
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
      (483:ZMod 1009)*a^4*b^8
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
      (795:ZMod 1009)*a^6*b^6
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
      (929:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (716:ZMod 1009)*a^4*b^8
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
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  413*a^10*b^2+179*a^12*b^0+193*a^8*b^4+669*a^10*b^2+744*a^6*b^6+217*a^8*b^4+483*a^4*b^8+795*a^6*b^6+929*a^2*b^10+716*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (413:ZMod 1009)*9^0*a^10*b^2=(413:ZMod 1009)*a^10*b^2
      rw [show (413:ZMod 1009)*9^0=413 by decide]
    · change (179:ZMod 1009)*9^0*a^12*b^0=(179:ZMod 1009)*a^12*b^0
      rw [show (179:ZMod 1009)*9^0=179 by decide]
    · change (582:ZMod 1009)*9^1*a^8*b^4=(193:ZMod 1009)*a^8*b^4
      rw [show (582:ZMod 1009)*9^1=193 by decide]
    · change (747:ZMod 1009)*9^1*a^10*b^2=(669:ZMod 1009)*a^10*b^2
      rw [show (747:ZMod 1009)*9^1=669 by decide]
    · change (495:ZMod 1009)*9^2*a^6*b^6=(744:ZMod 1009)*a^6*b^6
      rw [show (495:ZMod 1009)*9^2=744 by decide]
    · change (775:ZMod 1009)*9^2*a^8*b^4=(217:ZMod 1009)*a^8*b^4
      rw [show (775:ZMod 1009)*9^2=217 by decide]
    · change (528:ZMod 1009)*9^3*a^4*b^8=(483:ZMod 1009)*a^4*b^8
      rw [show (528:ZMod 1009)*9^3=483 by decide]
    · change (844:ZMod 1009)*9^3*a^6*b^6=(795:ZMod 1009)*a^6*b^6
      rw [show (844:ZMod 1009)*9^3=795 by decide]
    · change (977:ZMod 1009)*9^4*a^2*b^10=(929:ZMod 1009)*a^2*b^10
      rw [show (977:ZMod 1009)*9^4=929 by decide]
    · change (690:ZMod 1009)*9^4*a^4*b^8=(716:ZMod 1009)*a^4*b^8
      rw [show (690:ZMod 1009)*9^4=716 by decide]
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
    rw [show termVec0 a b 15=(413:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 22=(179:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 37=(193:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 43=(669:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 57=(744:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 62=(217:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 75=(483:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 79=(795:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 91=(929:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 94=(716:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

end
end Conjectures.Erdos.P931.IntegerK21L3D9
