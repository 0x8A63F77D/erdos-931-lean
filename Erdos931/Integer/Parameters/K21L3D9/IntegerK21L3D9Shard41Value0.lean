module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard40System

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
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

def termVec1 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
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
      (355:ZMod 1009)*a^10*b^2))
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
      (197:ZMod 1009)*a^12*b^0))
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
      (738:ZMod 1009)*a^8*b^4)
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
      (143:ZMod 1009)*a^10*b^2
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
      (607:ZMod 1009)*a^6*b^6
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
      (443:ZMod 1009)*a^8*b^4))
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
      (412:ZMod 1009)*a^4*b^8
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
      (431:ZMod 1009)*a^6*b^6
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
      (124:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (640:ZMod 1009)*a^4*b^8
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
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  355*a^10*b^2+197*a^12*b^0+738*a^8*b^4+143*a^10*b^2+607*a^6*b^6+443*a^8*b^4+412*a^4*b^8+431*a^6*b^6+124*a^2*b^10+640*a^4*b^8
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (355:ZMod 1009)*9^0*a^10*b^2=(355:ZMod 1009)*a^10*b^2
      rw [show (355:ZMod 1009)*9^0=355 by decide]
    · change (197:ZMod 1009)*9^0*a^12*b^0=(197:ZMod 1009)*a^12*b^0
      rw [show (197:ZMod 1009)*9^0=197 by decide]
    · change (82:ZMod 1009)*9^1*a^8*b^4=(738:ZMod 1009)*a^8*b^4
      rw [show (82:ZMod 1009)*9^1=738 by decide]
    · change (128:ZMod 1009)*9^1*a^10*b^2=(143:ZMod 1009)*a^10*b^2
      rw [show (128:ZMod 1009)*9^1=143 by decide]
    · change (294:ZMod 1009)*9^2*a^6*b^6=(607:ZMod 1009)*a^6*b^6
      rw [show (294:ZMod 1009)*9^2=607 by decide]
    · change (429:ZMod 1009)*9^2*a^8*b^4=(443:ZMod 1009)*a^8*b^4
      rw [show (429:ZMod 1009)*9^2=443 by decide]
    · change (676:ZMod 1009)*9^3*a^4*b^8=(412:ZMod 1009)*a^4*b^8
      rw [show (676:ZMod 1009)*9^3=412 by decide]
    · change (139:ZMod 1009)*9^3*a^6*b^6=(431:ZMod 1009)*a^6*b^6
      rw [show (139:ZMod 1009)*9^3=431 by decide]
    · change (655:ZMod 1009)*9^4*a^2*b^10=(124:ZMod 1009)*a^2*b^10
      rw [show (655:ZMod 1009)*9^4=124 by decide]
    · change (256:ZMod 1009)*9^4*a^4*b^8=(640:ZMod 1009)*a^4*b^8
      rw [show (256:ZMod 1009)*9^4=640 by decide]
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
    rw [show termVec1 a b 15=(355:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 22=(197:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 37=(738:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 43=(143:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 57=(607:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 62=(443:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 75=(412:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 79=(431:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 91=(124:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 94=(640:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec1 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly1
    ring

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

def termVec3 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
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
      (320:ZMod 1009)*a^10*b^2))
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
      (985:ZMod 1009)*a^12*b^0))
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
      (420:ZMod 1009)*a^8*b^4)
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
      (49:ZMod 1009)*a^10*b^2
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
      (54:ZMod 1009)*a^6*b^6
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
      (227:ZMod 1009)*a^8*b^4))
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
      (772:ZMod 1009)*a^4*b^8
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
      (126:ZMod 1009)*a^6*b^6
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
      (226:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (105:ZMod 1009)*a^4*b^8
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
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  320*a^10*b^2+985*a^12*b^0+420*a^8*b^4+49*a^10*b^2+54*a^6*b^6+227*a^8*b^4+772*a^4*b^8+126*a^6*b^6+226*a^2*b^10+105*a^4*b^8
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (320:ZMod 1009)*9^0*a^10*b^2=(320:ZMod 1009)*a^10*b^2
      rw [show (320:ZMod 1009)*9^0=320 by decide]
    · change (985:ZMod 1009)*9^0*a^12*b^0=(985:ZMod 1009)*a^12*b^0
      rw [show (985:ZMod 1009)*9^0=985 by decide]
    · change (383:ZMod 1009)*9^1*a^8*b^4=(420:ZMod 1009)*a^8*b^4
      rw [show (383:ZMod 1009)*9^1=420 by decide]
    · change (566:ZMod 1009)*9^1*a^10*b^2=(49:ZMod 1009)*a^10*b^2
      rw [show (566:ZMod 1009)*9^1=49 by decide]
    · change (337:ZMod 1009)*9^2*a^6*b^6=(54:ZMod 1009)*a^6*b^6
      rw [show (337:ZMod 1009)*9^2=54 by decide]
    · change (90:ZMod 1009)*9^2*a^8*b^4=(227:ZMod 1009)*a^8*b^4
      rw [show (90:ZMod 1009)*9^2=227 by decide]
    · change (963:ZMod 1009)*9^3*a^4*b^8=(772:ZMod 1009)*a^4*b^8
      rw [show (963:ZMod 1009)*9^3=772 by decide]
    · change (50:ZMod 1009)*9^3*a^6*b^6=(126:ZMod 1009)*a^6*b^6
      rw [show (50:ZMod 1009)*9^3=126 by decide]
    · change (494:ZMod 1009)*9^4*a^2*b^10=(226:ZMod 1009)*a^2*b^10
      rw [show (494:ZMod 1009)*9^4=226 by decide]
    · change (42:ZMod 1009)*9^4*a^4*b^8=(105:ZMod 1009)*a^4*b^8
      rw [show (42:ZMod 1009)*9^4=105 by decide]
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
    rw [show termVec3 a b 15=(320:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 22=(985:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 37=(420:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 43=(49:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 57=(54:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 62=(227:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 75=(772:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 79=(126:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 91=(226:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 94=(105:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec3 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly3
    ring
end
end Conjectures.Erdos.P931.IntegerK21L3D9
