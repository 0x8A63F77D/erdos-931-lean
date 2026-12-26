module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard32System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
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
      (0:ZMod 1009))
    else
      (if i.val < 13 then
      (135:ZMod 1009)*a^10*b^2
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 19 then
      (397:ZMod 1009)*a^12*b^0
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
      (0:ZMod 1009))
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (631:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (553:ZMod 1009)*a^10*b^2)))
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 45 then
      (0:ZMod 1009)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (457:ZMod 1009)*a^6*b^6)))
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
      (645:ZMod 1009)*a^8*b^4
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
      (0:ZMod 1009))))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 61 then
      (811:ZMod 1009)*a^4*b^8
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
      (755:ZMod 1009)*a^6*b^6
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
      (0:ZMod 1009))
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (539:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (681:ZMod 1009)*a^4*b^8)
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
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  135*a^10*b^2+397*a^12*b^0+631*a^8*b^4+553*a^10*b^2+457*a^6*b^6+645*a^8*b^4+811*a^4*b^8+755*a^6*b^6+539*a^2*b^10+681*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({12,18,30,35,46,50,60,63,72,74,82,83}:Finset (Fin 84)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (135:ZMod 1009)*7^0*a^10*b^2=(135:ZMod 1009)*a^10*b^2
      rw [show (135:ZMod 1009)*7^0=135 by decide]
    · change (397:ZMod 1009)*7^0*a^12*b^0=(397:ZMod 1009)*a^12*b^0
      rw [show (397:ZMod 1009)*7^0=397 by decide]
    · change (955:ZMod 1009)*7^1*a^8*b^4=(631:ZMod 1009)*a^8*b^4
      rw [show (955:ZMod 1009)*7^1=631 by decide]
    · change (79:ZMod 1009)*7^1*a^10*b^2=(553:ZMod 1009)*a^10*b^2
      rw [show (79:ZMod 1009)*7^1=553 by decide]
    · change (833:ZMod 1009)*7^2*a^6*b^6=(457:ZMod 1009)*a^6*b^6
      rw [show (833:ZMod 1009)*7^2=457 by decide]
    · change (425:ZMod 1009)*7^2*a^8*b^4=(645:ZMod 1009)*a^8*b^4
      rw [show (425:ZMod 1009)*7^2=645 by decide]
    · change (273:ZMod 1009)*7^3*a^4*b^8=(811:ZMod 1009)*a^4*b^8
      rw [show (273:ZMod 1009)*7^3=811 by decide]
    · change (870:ZMod 1009)*7^3*a^6*b^6=(755:ZMod 1009)*a^6*b^6
      rw [show (870:ZMod 1009)*7^3=755 by decide]
    · change (62:ZMod 1009)*7^4*a^2*b^10=(539:ZMod 1009)*a^2*b^10
      rw [show (62:ZMod 1009)*7^4=539 by decide]
    · change (829:ZMod 1009)*7^4*a^4*b^8=(681:ZMod 1009)*a^4*b^8
      rw [show (829:ZMod 1009)*7^4=681 by decide]
    · change (0:ZMod 1009)*7^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*7^5=0 by decide]
    · change (0:ZMod 1009)*7^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*7^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (12:Fin 84)∉({18,30,35,46,50,60,63,72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (18:Fin 84)∉({30,35,46,50,60,63,72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (30:Fin 84)∉({35,46,50,60,63,72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (35:Fin 84)∉({46,50,60,63,72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (46:Fin 84)∉({50,60,63,72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (50:Fin 84)∉({60,63,72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (60:Fin 84)∉({63,72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (63:Fin 84)∉({72,74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (72:Fin 84)∉({74,82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (74:Fin 84)∉({82,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (82:Fin 84)∉({83}:Finset (Fin 84))),
    Finset.sum_singleton]
    rw [show termVec0 a b 12=(135:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 18=(397:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 30=(631:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 35=(553:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 46=(457:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 50=(645:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 60=(811:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 63=(755:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 72=(539:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 74=(681:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 82=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 83=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

end
end Conjectures.Erdos.P931.IntegerK17L3D7
