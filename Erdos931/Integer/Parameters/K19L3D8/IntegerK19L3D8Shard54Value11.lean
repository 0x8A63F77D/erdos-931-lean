module
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8Shard53Value10

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK19L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec11 (a b : ZMod 1009) : Fin 102 → ZMod 1009 := fun i =>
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
      (0:ZMod 1009)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (815:ZMod 1009)*a^10*b^2))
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
      (0:ZMod 1009)))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (145:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)))
    else
      (if i.val < 36 then
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (62:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 44 then
      (if i.val < 41 then
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 42 then
      (650:ZMod 1009)*a^10*b^2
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
      (0:ZMod 1009)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 55 then
      (370:ZMod 1009)*a^6*b^6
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
      (983:ZMod 1009)*a^8*b^4))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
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
      (963:ZMod 1009)*a^4*b^8))
    else
      (if i.val < 74 then
      (if i.val < 73 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (927:ZMod 1009)*a^6*b^6)))))
    else
      (if i.val < 89 then
      (if i.val < 82 then
      (if i.val < 79 then
      (if i.val < 77 then
      (0:ZMod 1009)
    else
      (if i.val < 78 then
      (0:ZMod 1009)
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
      (920:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 95 then
      (if i.val < 92 then
      (if i.val < 90 then
      (0:ZMod 1009)*a^4*b^8
    else
      (if i.val < 91 then
      (0:ZMod 1009)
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
      (0:ZMod 1009)
    else
      (480:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly11 (a b : ZMod 1009) : ZMod 1009 :=
  815*a^10*b^2+145*a^12*b^0+62*a^8*b^4+650*a^10*b^2+370*a^6*b^6+983*a^8*b^4+963*a^4*b^8+927*a^6*b^6+920*a^2*b^10+480*a^0*b^12
theorem value11_formula (a b : ZMod 1009) : system.value kernel11 a b=poly11 a b := by
  change homogeneousTopLinear topColumns 3 8
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel11 (-10) 2 a b=poly11 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({14,21,35,41,54,59,71,75,86,89,99,101}:Finset (Fin 102)), termVec11 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (815:ZMod 1009)*8^0*a^10*b^2=(815:ZMod 1009)*a^10*b^2
      rw [show (815:ZMod 1009)*8^0=815 by decide]
    · change (145:ZMod 1009)*8^0*a^12*b^0=(145:ZMod 1009)*a^12*b^0
      rw [show (145:ZMod 1009)*8^0=145 by decide]
    · change (260:ZMod 1009)*8^1*a^8*b^4=(62:ZMod 1009)*a^8*b^4
      rw [show (260:ZMod 1009)*8^1=62 by decide]
    · change (838:ZMod 1009)*8^1*a^10*b^2=(650:ZMod 1009)*a^10*b^2
      rw [show (838:ZMod 1009)*8^1=650 by decide]
    · change (731:ZMod 1009)*8^2*a^6*b^6=(370:ZMod 1009)*a^6*b^6
      rw [show (731:ZMod 1009)*8^2=370 by decide]
    · change (914:ZMod 1009)*8^2*a^8*b^4=(983:ZMod 1009)*a^8*b^4
      rw [show (914:ZMod 1009)*8^2=983 by decide]
    · change (532:ZMod 1009)*8^3*a^4*b^8=(963:ZMod 1009)*a^4*b^8
      rw [show (532:ZMod 1009)*8^3=963 by decide]
    · change (729:ZMod 1009)*8^3*a^6*b^6=(927:ZMod 1009)*a^6*b^6
      rw [show (729:ZMod 1009)*8^3=927 by decide]
    · change (688:ZMod 1009)*8^4*a^2*b^10=(920:ZMod 1009)*a^2*b^10
      rw [show (688:ZMod 1009)*8^4=920 by decide]
    · change (0:ZMod 1009)*8^4*a^4*b^8=(0:ZMod 1009)*a^4*b^8
      rw [show (0:ZMod 1009)*8^4=0 by decide]
    · change (1:ZMod 1009)*8^5*a^0*b^12=(480:ZMod 1009)*a^0*b^12
      rw [show (1:ZMod 1009)*8^5=480 by decide]
    · change (0:ZMod 1009)*8^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*8^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (14:Fin 102)∉({21,35,41,54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (21:Fin 102)∉({35,41,54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (35:Fin 102)∉({41,54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (41:Fin 102)∉({54,59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (54:Fin 102)∉({59,71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (59:Fin 102)∉({71,75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (71:Fin 102)∉({75,86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (75:Fin 102)∉({86,89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (86:Fin 102)∉({89,99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (89:Fin 102)∉({99,101}:Finset (Fin 102))),
    Finset.sum_insert (by decide : (99:Fin 102)∉({101}:Finset (Fin 102))),
    Finset.sum_singleton]
    rw [show termVec11 a b 14=(815:ZMod 1009)*a^10*b^2 from rfl,
      show termVec11 a b 21=(145:ZMod 1009)*a^12*b^0 from rfl,
      show termVec11 a b 35=(62:ZMod 1009)*a^8*b^4 from rfl,
      show termVec11 a b 41=(650:ZMod 1009)*a^10*b^2 from rfl,
      show termVec11 a b 54=(370:ZMod 1009)*a^6*b^6 from rfl,
      show termVec11 a b 59=(983:ZMod 1009)*a^8*b^4 from rfl,
      show termVec11 a b 71=(963:ZMod 1009)*a^4*b^8 from rfl,
      show termVec11 a b 75=(927:ZMod 1009)*a^6*b^6 from rfl,
      show termVec11 a b 86=(920:ZMod 1009)*a^2*b^10 from rfl,
      show termVec11 a b 89=(0:ZMod 1009)*a^4*b^8 from rfl,
      show termVec11 a b 99=(480:ZMod 1009)*a^0*b^12 from rfl,
      show termVec11 a b 101=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly11
    ring

end
end Conjectures.Erdos.P931.IntegerK19L3D8
