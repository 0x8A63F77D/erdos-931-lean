module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard36System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L4D5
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
      (350:ZMod 1009)*a^12*b^4
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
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
      (0:ZMod 1009)*a^14*b^2))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (0:ZMod 1009)*a^16*b^0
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
      (555:ZMod 1009)*a^10*b^6))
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
      (0:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (0:ZMod 1009)*a^12*b^4
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 42 then
      (0:ZMod 1009)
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
      (899:ZMod 1009)*a^6*b^10
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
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
      (0:ZMod 1009)*a^8*b^8))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^10*b^6))))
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
      (0:ZMod 1009)))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (885:ZMod 1009)*a^4*b^12
    else
      (0:ZMod 1009))
    else
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (if i.val < 78 then
      (0:ZMod 1009)*a^6*b^10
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
      (0:ZMod 1009))
    else
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (0:ZMod 1009)
    else
      (if i.val < 91 then
      (0:ZMod 1009)*a^0*b^16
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
      (0:ZMod 1009)*a^2*b^14
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^4*b^12)))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  350*a^12*b^4+555*a^10*b^6+899*a^6*b^10+885*a^4*b^12
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 4 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-12) 4 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({12,20,23,33,38,51,59,62,72,77,90,98,101}:Finset (Fin 102)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (350:ZMod 1009)*5^0*a^12*b^4=(350:ZMod 1009)*a^12*b^4
      rw [show (350:ZMod 1009)*5^0=350 by decide]
    · change (0:ZMod 1009)*5^0*a^14*b^2=(0:ZMod 1009)*a^14*b^2
      rw [show (0:ZMod 1009)*5^0=0 by decide]
    · change (0:ZMod 1009)*5^0*a^16*b^0=(0:ZMod 1009)*a^16*b^0
      rw [show (0:ZMod 1009)*5^0=0 by decide]
    · change (111:ZMod 1009)*5^1*a^10*b^6=(555:ZMod 1009)*a^10*b^6
      rw [show (111:ZMod 1009)*5^1=555 by decide]
    · change (0:ZMod 1009)*5^1*a^12*b^4=(0:ZMod 1009)*a^12*b^4
      rw [show (0:ZMod 1009)*5^1=0 by decide]
    · change (601:ZMod 1009)*5^2*a^6*b^10=(899:ZMod 1009)*a^6*b^10
      rw [show (601:ZMod 1009)*5^2=899 by decide]
    · change (0:ZMod 1009)*5^2*a^8*b^8=(0:ZMod 1009)*a^8*b^8
      rw [show (0:ZMod 1009)*5^2=0 by decide]
    · change (0:ZMod 1009)*5^2*a^10*b^6=(0:ZMod 1009)*a^10*b^6
      rw [show (0:ZMod 1009)*5^2=0 by decide]
    · change (895:ZMod 1009)*5^3*a^4*b^12=(885:ZMod 1009)*a^4*b^12
      rw [show (895:ZMod 1009)*5^3=885 by decide]
    · change (0:ZMod 1009)*5^3*a^6*b^10=(0:ZMod 1009)*a^6*b^10
      rw [show (0:ZMod 1009)*5^3=0 by decide]
    · change (0:ZMod 1009)*5^4*a^0*b^16=(0:ZMod 1009)*a^0*b^16
      rw [show (0:ZMod 1009)*5^4=0 by decide]
    · change (0:ZMod 1009)*5^4*a^2*b^14=(0:ZMod 1009)*a^2*b^14
      rw [show (0:ZMod 1009)*5^4=0 by decide]
    · change (0:ZMod 1009)*5^4*a^4*b^12=(0:ZMod 1009)*a^4*b^12
      rw [show (0:ZMod 1009)*5^4=0 by decide]
  · rw [Finset.sum_insert (by decide : (12:Fin 102)∉({20,23,33,38,51,59,62,72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (20:Fin 102)∉({23,33,38,51,59,62,72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (23:Fin 102)∉({33,38,51,59,62,72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (33:Fin 102)∉({38,51,59,62,72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (38:Fin 102)∉({51,59,62,72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (51:Fin 102)∉({59,62,72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (59:Fin 102)∉({62,72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (62:Fin 102)∉({72,77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (72:Fin 102)∉({77,90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (77:Fin 102)∉({90,98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (90:Fin 102)∉({98,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (98:Fin 102)∉({101}:Finset (Fin 102))),
    Finset.sum_singleton]
    rw [show termVec0 a b 12=(350:ZMod 1009)*a^12*b^4 from rfl,
      show termVec0 a b 20=(0:ZMod 1009)*a^14*b^2 from rfl,
      show termVec0 a b 23=(0:ZMod 1009)*a^16*b^0 from rfl,
      show termVec0 a b 33=(555:ZMod 1009)*a^10*b^6 from rfl,
      show termVec0 a b 38=(0:ZMod 1009)*a^12*b^4 from rfl,
      show termVec0 a b 51=(899:ZMod 1009)*a^6*b^10 from rfl,
      show termVec0 a b 59=(0:ZMod 1009)*a^8*b^8 from rfl,
      show termVec0 a b 62=(0:ZMod 1009)*a^10*b^6 from rfl,
      show termVec0 a b 72=(885:ZMod 1009)*a^4*b^12 from rfl,
      show termVec0 a b 77=(0:ZMod 1009)*a^6*b^10 from rfl,
      show termVec0 a b 90=(0:ZMod 1009)*a^0*b^16 from rfl,
      show termVec0 a b 98=(0:ZMod 1009)*a^2*b^14 from rfl,
      show termVec0 a b 101=(0:ZMod 1009)*a^4*b^12 from rfl]
    unfold poly0
    ring

end
end Conjectures.Erdos.P931.IntegerK16L4D5
