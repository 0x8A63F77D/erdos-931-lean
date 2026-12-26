module
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6Shard29Value1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec2 (a b : ZMod 1009) : Fin 78 → ZMod 1009 := fun i =>
  (if i.val < 39 then
      (if i.val < 19 then
      (if i.val < 9 then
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
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 14 then
      (if i.val < 11 then
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (230:ZMod 1009)*a^10*b^2
    else
      (if i.val < 13 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 16 then
      (if i.val < 15 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (if i.val < 18 then
      (336:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 29 then
      (if i.val < 24 then
      (if i.val < 21 then
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (598:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (366:ZMod 1009)*a^10*b^2)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 58 then
      (if i.val < 48 then
      (if i.val < 43 then
      (if i.val < 41 then
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (184:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (108:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 53 then
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (if i.val < 52 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 55 then
      (if i.val < 54 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (if i.val < 57 then
      (321:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (676:ZMod 1009)*a^6*b^6)
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (if i.val < 67 then
      (0:ZMod 1009)
    else
      (198:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (201:ZMod 1009)*a^4*b^8)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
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
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  230*a^10*b^2+336*a^12*b^0+598*a^8*b^4+366*a^10*b^2+184*a^6*b^6+108*a^8*b^4+321*a^4*b^8+676*a^6*b^6+198*a^2*b^10+201*a^4*b^8
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (230:ZMod 1009)*6^0*a^10*b^2=(230:ZMod 1009)*a^10*b^2
      rw [show (230:ZMod 1009)*6^0=230 by decide]
    · change (336:ZMod 1009)*6^0*a^12*b^0=(336:ZMod 1009)*a^12*b^0
      rw [show (336:ZMod 1009)*6^0=336 by decide]
    · change (436:ZMod 1009)*6^1*a^8*b^4=(598:ZMod 1009)*a^8*b^4
      rw [show (436:ZMod 1009)*6^1=598 by decide]
    · change (61:ZMod 1009)*6^1*a^10*b^2=(366:ZMod 1009)*a^10*b^2
      rw [show (61:ZMod 1009)*6^1=366 by decide]
    · change (902:ZMod 1009)*6^2*a^6*b^6=(184:ZMod 1009)*a^6*b^6
      rw [show (902:ZMod 1009)*6^2=184 by decide]
    · change (3:ZMod 1009)*6^2*a^8*b^4=(108:ZMod 1009)*a^8*b^4
      rw [show (3:ZMod 1009)*6^2=108 by decide]
    · change (520:ZMod 1009)*6^3*a^4*b^8=(321:ZMod 1009)*a^4*b^8
      rw [show (520:ZMod 1009)*6^3=321 by decide]
    · change (545:ZMod 1009)*6^3*a^6*b^6=(676:ZMod 1009)*a^6*b^6
      rw [show (545:ZMod 1009)*6^3=676 by decide]
    · change (855:ZMod 1009)*6^4*a^2*b^10=(198:ZMod 1009)*a^2*b^10
      rw [show (855:ZMod 1009)*6^4=198 by decide]
    · change (180:ZMod 1009)*6^4*a^4*b^8=(201:ZMod 1009)*a^4*b^8
      rw [show (180:ZMod 1009)*6^4=201 by decide]
    · change (0:ZMod 1009)*6^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*6^5=0 by decide]
    · change (0:ZMod 1009)*6^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*6^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 78)∉({17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (17:Fin 78)∉({28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (28:Fin 78)∉({33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (33:Fin 78)∉({43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (43:Fin 78)∉({47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (47:Fin 78)∉({56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (56:Fin 78)∉({59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (59:Fin 78)∉({67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (67:Fin 78)∉({69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (69:Fin 78)∉({76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (76:Fin 78)∉({77}:Finset (Fin 78))),
    Finset.sum_singleton]
    rw [show termVec2 a b 11=(230:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 17=(336:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 28=(598:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 33=(366:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 43=(184:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 47=(108:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 56=(321:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 59=(676:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 67=(198:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 69=(201:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 76=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 77=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly2
    ring

end
end Conjectures.Erdos.P931.IntegerK15L3D6
