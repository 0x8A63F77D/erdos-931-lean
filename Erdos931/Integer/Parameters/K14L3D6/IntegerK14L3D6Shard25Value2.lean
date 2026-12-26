module
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6Shard24Value1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK14L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec2 (a b : ZMod 1009) : Fin 66 → ZMod 1009 := fun i =>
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
      (978:ZMod 1009)*a^10*b^2)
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
      (360:ZMod 1009)*a^12*b^0)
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
      (419:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 28 then
      (if i.val < 26 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (112:ZMod 1009)*a^10*b^2)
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
      (26:ZMod 1009)*a^6*b^6)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (97:ZMod 1009)*a^8*b^4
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
      (797:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 48 then
      (405:ZMod 1009)*a^6*b^6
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
      (810:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 61 then
      (if i.val < 59 then
      (if i.val < 58 then
      (258:ZMod 1009)*a^4*b^8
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
      (713:ZMod 1009)*a^2*b^10)))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  978*a^10*b^2+360*a^12*b^0+419*a^8*b^4+112*a^10*b^2+26*a^6*b^6+97*a^8*b^4+797*a^4*b^8+405*a^6*b^6+810*a^2*b^10+258*a^4*b^8+713*a^2*b^10
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,13,22,25,34,37,45,47,55,57,64,65}:Finset (Fin 66)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (978:ZMod 1009)*6^0*a^10*b^2=(978:ZMod 1009)*a^10*b^2
      rw [show (978:ZMod 1009)*6^0=978 by decide]
    · change (360:ZMod 1009)*6^0*a^12*b^0=(360:ZMod 1009)*a^12*b^0
      rw [show (360:ZMod 1009)*6^0=360 by decide]
    · change (238:ZMod 1009)*6^1*a^8*b^4=(419:ZMod 1009)*a^8*b^4
      rw [show (238:ZMod 1009)*6^1=419 by decide]
    · change (355:ZMod 1009)*6^1*a^10*b^2=(112:ZMod 1009)*a^10*b^2
      rw [show (355:ZMod 1009)*6^1=112 by decide]
    · change (281:ZMod 1009)*6^2*a^6*b^6=(26:ZMod 1009)*a^6*b^6
      rw [show (281:ZMod 1009)*6^2=26 by decide]
    · change (311:ZMod 1009)*6^2*a^8*b^4=(97:ZMod 1009)*a^8*b^4
      rw [show (311:ZMod 1009)*6^2=97 by decide]
    · change (653:ZMod 1009)*6^3*a^4*b^8=(797:ZMod 1009)*a^4*b^8
      rw [show (653:ZMod 1009)*6^3=797 by decide]
    · change (128:ZMod 1009)*6^3*a^6*b^6=(405:ZMod 1009)*a^6*b^6
      rw [show (128:ZMod 1009)*6^3=405 by decide]
    · change (379:ZMod 1009)*6^4*a^2*b^10=(810:ZMod 1009)*a^2*b^10
      rw [show (379:ZMod 1009)*6^4=810 by decide]
    · change (472:ZMod 1009)*6^4*a^4*b^8=(258:ZMod 1009)*a^4*b^8
      rw [show (472:ZMod 1009)*6^4=258 by decide]
    · change (0:ZMod 1009)*6^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*6^5=0 by decide]
    · change (1:ZMod 1009)*6^5*a^2*b^10=(713:ZMod 1009)*a^2*b^10
      rw [show (1:ZMod 1009)*6^5=713 by decide]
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
    rw [show termVec2 a b 9=(978:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 13=(360:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 22=(419:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 25=(112:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 34=(26:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 37=(97:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 45=(797:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 47=(405:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 55=(810:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 57=(258:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 64=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 65=(713:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly2
    ring

end
end Conjectures.Erdos.P931.IntegerK14L3D6
