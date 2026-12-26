module
public import Erdos931.Integer.Parameters.K13L4D4.IntegerK13L4D4Shard27Value2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec3 (a b : ZMod 1009) : Fin 78 → ZMod 1009 := fun i =>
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
      (340:ZMod 1009)*a^12*b^4
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (0:ZMod 1009)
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
      (145:ZMod 1009)*a^14*b^2)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (if i.val < 18 then
      (637:ZMod 1009)*a^16*b^0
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
      (639:ZMod 1009)*a^10*b^6)
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (99:ZMod 1009)*a^12*b^4
    else
      (0:ZMod 1009))
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (133:ZMod 1009)*a^6*b^10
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
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (858:ZMod 1009)*a^8*b^8
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (286:ZMod 1009)*a^10*b^6))))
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
      (20:ZMod 1009)*a^4*b^12
    else
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (937:ZMod 1009)*a^6*b^10)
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
      (0:ZMod 1009)))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^16)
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
      (353:ZMod 1009)*a^2*b^14
    else
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (256:ZMod 1009)*a^4*b^12)))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  340*a^12*b^4+145*a^14*b^2+637*a^16*b^0+639*a^10*b^6+99*a^12*b^4+133*a^6*b^10+858*a^8*b^8+286*a^10*b^6+20*a^4*b^12+937*a^6*b^10+353*a^2*b^14+256*a^4*b^12
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 4 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-12) 4 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({9,15,17,25,29,39,45,47,55,59,69,75,77}:Finset (Fin 78)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (340:ZMod 1009)*4^0*a^12*b^4=(340:ZMod 1009)*a^12*b^4
      rw [show (340:ZMod 1009)*4^0=340 by decide]
    · change (145:ZMod 1009)*4^0*a^14*b^2=(145:ZMod 1009)*a^14*b^2
      rw [show (145:ZMod 1009)*4^0=145 by decide]
    · change (637:ZMod 1009)*4^0*a^16*b^0=(637:ZMod 1009)*a^16*b^0
      rw [show (637:ZMod 1009)*4^0=637 by decide]
    · change (412:ZMod 1009)*4^1*a^10*b^6=(639:ZMod 1009)*a^10*b^6
      rw [show (412:ZMod 1009)*4^1=639 by decide]
    · change (277:ZMod 1009)*4^1*a^12*b^4=(99:ZMod 1009)*a^12*b^4
      rw [show (277:ZMod 1009)*4^1=99 by decide]
    · change (702:ZMod 1009)*4^2*a^6*b^10=(133:ZMod 1009)*a^6*b^10
      rw [show (702:ZMod 1009)*4^2=133 by decide]
    · change (432:ZMod 1009)*4^2*a^8*b^8=(858:ZMod 1009)*a^8*b^8
      rw [show (432:ZMod 1009)*4^2=858 by decide]
    · change (144:ZMod 1009)*4^2*a^10*b^6=(286:ZMod 1009)*a^10*b^6
      rw [show (144:ZMod 1009)*4^2=286 by decide]
    · change (694:ZMod 1009)*4^3*a^4*b^12=(20:ZMod 1009)*a^4*b^12
      rw [show (694:ZMod 1009)*4^3=20 by decide]
    · change (125:ZMod 1009)*4^3*a^6*b^10=(937:ZMod 1009)*a^6*b^10
      rw [show (125:ZMod 1009)*4^3=937 by decide]
    · change (0:ZMod 1009)*4^4*a^0*b^16=(0:ZMod 1009)*a^0*b^16
      rw [show (0:ZMod 1009)*4^4=0 by decide]
    · change (565:ZMod 1009)*4^4*a^2*b^14=(353:ZMod 1009)*a^2*b^14
      rw [show (565:ZMod 1009)*4^4=353 by decide]
    · change (1:ZMod 1009)*4^4*a^4*b^12=(256:ZMod 1009)*a^4*b^12
      rw [show (1:ZMod 1009)*4^4=256 by decide]
  · rw [Finset.sum_insert (by decide : (9:Fin 78)∉({15,17,25,29,39,45,47,55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (15:Fin 78)∉({17,25,29,39,45,47,55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (17:Fin 78)∉({25,29,39,45,47,55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (25:Fin 78)∉({29,39,45,47,55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (29:Fin 78)∉({39,45,47,55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (39:Fin 78)∉({45,47,55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (45:Fin 78)∉({47,55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (47:Fin 78)∉({55,59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (55:Fin 78)∉({59,69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (59:Fin 78)∉({69,75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (69:Fin 78)∉({75,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (75:Fin 78)∉({77}:Finset (Fin 78))),
    Finset.sum_singleton]
    rw [show termVec3 a b 9=(340:ZMod 1009)*a^12*b^4 from rfl,
      show termVec3 a b 15=(145:ZMod 1009)*a^14*b^2 from rfl,
      show termVec3 a b 17=(637:ZMod 1009)*a^16*b^0 from rfl,
      show termVec3 a b 25=(639:ZMod 1009)*a^10*b^6 from rfl,
      show termVec3 a b 29=(99:ZMod 1009)*a^12*b^4 from rfl,
      show termVec3 a b 39=(133:ZMod 1009)*a^6*b^10 from rfl,
      show termVec3 a b 45=(858:ZMod 1009)*a^8*b^8 from rfl,
      show termVec3 a b 47=(286:ZMod 1009)*a^10*b^6 from rfl,
      show termVec3 a b 55=(20:ZMod 1009)*a^4*b^12 from rfl,
      show termVec3 a b 59=(937:ZMod 1009)*a^6*b^10 from rfl,
      show termVec3 a b 69=(0:ZMod 1009)*a^0*b^16 from rfl,
      show termVec3 a b 75=(353:ZMod 1009)*a^2*b^14 from rfl,
      show termVec3 a b 77=(256:ZMod 1009)*a^4*b^12 from rfl]
    unfold poly3
    ring

end
end Conjectures.Erdos.P931.IntegerK13L4D4
