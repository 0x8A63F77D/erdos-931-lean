module
public import Erdos931.Integer.Parameters.K13L3D5.IntegerK13L3D5Shard26Value2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec3 (a b : ZMod 1009) : Fin 60 → ZMod 1009 := fun i =>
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
      (0:ZMod 1009))
    else
      (if i.val < 10 then
      (170:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (115:ZMod 1009)*a^12*b^0))))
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (71:ZMod 1009)*a^8*b^4)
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
      (358:ZMod 1009)*a^10*b^2)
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 36 then
      (165:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (676:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (227:ZMod 1009)*a^4*b^8
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (717:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (200:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 55 then
      (471:ZMod 1009)*a^4*b^8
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
      (0:ZMod 1009)
    else
      (98:ZMod 1009)*a^0*b^12))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  170*a^10*b^2+115*a^12*b^0+71*a^8*b^4+358*a^10*b^2+165*a^6*b^6+676*a^8*b^4+227*a^4*b^8+717*a^6*b^6+200*a^2*b^10+471*a^4*b^8+98*a^0*b^12
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (170:ZMod 1009)*5^0*a^10*b^2=(170:ZMod 1009)*a^10*b^2
      rw [show (170:ZMod 1009)*5^0=170 by decide]
    · change (115:ZMod 1009)*5^0*a^12*b^0=(115:ZMod 1009)*a^12*b^0
      rw [show (115:ZMod 1009)*5^0=115 by decide]
    · change (216:ZMod 1009)*5^1*a^8*b^4=(71:ZMod 1009)*a^8*b^4
      rw [show (216:ZMod 1009)*5^1=71 by decide]
    · change (677:ZMod 1009)*5^1*a^10*b^2=(358:ZMod 1009)*a^10*b^2
      rw [show (677:ZMod 1009)*5^1=358 by decide]
    · change (612:ZMod 1009)*5^2*a^6*b^6=(165:ZMod 1009)*a^6*b^6
      rw [show (612:ZMod 1009)*5^2=165 by decide]
    · change (471:ZMod 1009)*5^2*a^8*b^4=(676:ZMod 1009)*a^8*b^4
      rw [show (471:ZMod 1009)*5^2=676 by decide]
    · change (583:ZMod 1009)*5^3*a^4*b^8=(227:ZMod 1009)*a^4*b^8
      rw [show (583:ZMod 1009)*5^3=227 by decide]
    · change (708:ZMod 1009)*5^3*a^6*b^6=(717:ZMod 1009)*a^6*b^6
      rw [show (708:ZMod 1009)*5^3=717 by decide]
    · change (525:ZMod 1009)*5^4*a^2*b^10=(200:ZMod 1009)*a^2*b^10
      rw [show (525:ZMod 1009)*5^4=200 by decide]
    · change (858:ZMod 1009)*5^4*a^4*b^8=(471:ZMod 1009)*a^4*b^8
      rw [show (858:ZMod 1009)*5^4=471 by decide]
    · change (1:ZMod 1009)*5^5*a^0*b^12=(98:ZMod 1009)*a^0*b^12
      rw [show (1:ZMod 1009)*5^5=98 by decide]
  · rw [Finset.sum_insert (by decide : (9:Fin 60)∉({14,23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (14:Fin 60)∉({23,27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({27,35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (27:Fin 60)∉({35,38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (35:Fin 60)∉({38,45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (38:Fin 60)∉({45,47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (45:Fin 60)∉({47,53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (47:Fin 60)∉({53,54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (53:Fin 60)∉({54,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (54:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec3 a b 9=(170:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 14=(115:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 23=(71:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 27=(358:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 35=(165:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 38=(676:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 45=(227:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 47=(717:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 53=(200:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 54=(471:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 59=(98:ZMod 1009)*a^0*b^12 from rfl]
    unfold poly3
    ring

end
end Conjectures.Erdos.P931.IntegerK13L3D5
