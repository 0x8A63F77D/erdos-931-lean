module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard23Value0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec1 (a b : ZMod 1009) : Fin 63 → ZMod 1009 := fun i =>
  (if i.val < 31 then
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
      (477:ZMod 1009)*a^12*b^4
    else
      (0:ZMod 1009))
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
      (669:ZMod 1009)*a^14*b^2)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (376:ZMod 1009)*a^16*b^0))))
    else
      (if i.val < 23 then
      (if i.val < 19 then
      (if i.val < 17 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 18 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 21 then
      (if i.val < 20 then
      (0:ZMod 1009)
    else
      (443:ZMod 1009)*a^10*b^6)
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 27 then
      (if i.val < 25 then
      (if i.val < 24 then
      (395:ZMod 1009)*a^12*b^4
    else
      (0:ZMod 1009))
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 29 then
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 47 then
      (if i.val < 39 then
      (if i.val < 35 then
      (if i.val < 33 then
      (if i.val < 32 then
      (675:ZMod 1009)*a^6*b^10
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 37 then
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (410:ZMod 1009)*a^8*b^8)
    else
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (768:ZMod 1009)*a^10*b^6)))
    else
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
      (0:ZMod 1009)
    else
      (331:ZMod 1009)*a^4*b^12)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 55 then
      (if i.val < 51 then
      (if i.val < 49 then
      (if i.val < 48 then
      (824:ZMod 1009)*a^6*b^10
    else
      (0:ZMod 1009))
    else
      (if i.val < 50 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 54 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 59 then
      (if i.val < 57 then
      (if i.val < 56 then
      (0:ZMod 1009)*a^0*b^16
    else
      (0:ZMod 1009))
    else
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 61 then
      (if i.val < 60 then
      (0:ZMod 1009)
    else
      (612:ZMod 1009)*a^2*b^14)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^4*b^12))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  477*a^12*b^4+669*a^14*b^2+376*a^16*b^0+443*a^10*b^6+395*a^12*b^4+675*a^6*b^10+410*a^8*b^8+768*a^10*b^6+331*a^4*b^12+824*a^6*b^10+612*a^2*b^14
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 4 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-12) 4 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({7,12,14,20,23,31,36,38,44,47,55,60,62}:Finset (Fin 63)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (477:ZMod 1009)*3^0*a^12*b^4=(477:ZMod 1009)*a^12*b^4
      rw [show (477:ZMod 1009)*3^0=477 by decide]
    · change (669:ZMod 1009)*3^0*a^14*b^2=(669:ZMod 1009)*a^14*b^2
      rw [show (669:ZMod 1009)*3^0=669 by decide]
    · change (376:ZMod 1009)*3^0*a^16*b^0=(376:ZMod 1009)*a^16*b^0
      rw [show (376:ZMod 1009)*3^0=376 by decide]
    · change (484:ZMod 1009)*3^1*a^10*b^6=(443:ZMod 1009)*a^10*b^6
      rw [show (484:ZMod 1009)*3^1=443 by decide]
    · change (468:ZMod 1009)*3^1*a^12*b^4=(395:ZMod 1009)*a^12*b^4
      rw [show (468:ZMod 1009)*3^1=395 by decide]
    · change (75:ZMod 1009)*3^2*a^6*b^10=(675:ZMod 1009)*a^6*b^10
      rw [show (75:ZMod 1009)*3^2=675 by decide]
    · change (494:ZMod 1009)*3^2*a^8*b^8=(410:ZMod 1009)*a^8*b^8
      rw [show (494:ZMod 1009)*3^2=410 by decide]
    · change (758:ZMod 1009)*3^2*a^10*b^6=(768:ZMod 1009)*a^10*b^6
      rw [show (758:ZMod 1009)*3^2=768 by decide]
    · change (87:ZMod 1009)*3^3*a^4*b^12=(331:ZMod 1009)*a^4*b^12
      rw [show (87:ZMod 1009)*3^3=331 by decide]
    · change (180:ZMod 1009)*3^3*a^6*b^10=(824:ZMod 1009)*a^6*b^10
      rw [show (180:ZMod 1009)*3^3=824 by decide]
    · change (0:ZMod 1009)*3^4*a^0*b^16=(0:ZMod 1009)*a^0*b^16
      rw [show (0:ZMod 1009)*3^4=0 by decide]
    · change (456:ZMod 1009)*3^4*a^2*b^14=(612:ZMod 1009)*a^2*b^14
      rw [show (456:ZMod 1009)*3^4=612 by decide]
    · change (0:ZMod 1009)*3^4*a^4*b^12=(0:ZMod 1009)*a^4*b^12
      rw [show (0:ZMod 1009)*3^4=0 by decide]
  · rw [Finset.sum_insert (by decide : (7:Fin 63)∉({12,14,20,23,31,36,38,44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (12:Fin 63)∉({14,20,23,31,36,38,44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (14:Fin 63)∉({20,23,31,36,38,44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (20:Fin 63)∉({23,31,36,38,44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (23:Fin 63)∉({31,36,38,44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (31:Fin 63)∉({36,38,44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (36:Fin 63)∉({38,44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (38:Fin 63)∉({44,47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (44:Fin 63)∉({47,55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (47:Fin 63)∉({55,60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (55:Fin 63)∉({60,62}:Finset (Fin 63))),
    Finset.sum_insert (by decide : (60:Fin 63)∉({62}:Finset (Fin 63))),
    Finset.sum_singleton]
    rw [show termVec1 a b 7=(477:ZMod 1009)*a^12*b^4 from rfl,
      show termVec1 a b 12=(669:ZMod 1009)*a^14*b^2 from rfl,
      show termVec1 a b 14=(376:ZMod 1009)*a^16*b^0 from rfl,
      show termVec1 a b 20=(443:ZMod 1009)*a^10*b^6 from rfl,
      show termVec1 a b 23=(395:ZMod 1009)*a^12*b^4 from rfl,
      show termVec1 a b 31=(675:ZMod 1009)*a^6*b^10 from rfl,
      show termVec1 a b 36=(410:ZMod 1009)*a^8*b^8 from rfl,
      show termVec1 a b 38=(768:ZMod 1009)*a^10*b^6 from rfl,
      show termVec1 a b 44=(331:ZMod 1009)*a^4*b^12 from rfl,
      show termVec1 a b 47=(824:ZMod 1009)*a^6*b^10 from rfl,
      show termVec1 a b 55=(0:ZMod 1009)*a^0*b^16 from rfl,
      show termVec1 a b 60=(612:ZMod 1009)*a^2*b^14 from rfl,
      show termVec1 a b 62=(0:ZMod 1009)*a^4*b^12 from rfl]
    unfold poly1
    ring

end
end Conjectures.Erdos.P931.IntegerK10L4D3
