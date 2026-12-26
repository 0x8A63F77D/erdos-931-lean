module
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8Shard36Value1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK20L3D8
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec2 (a b : ZMod 1009) : Fin 96 → ZMod 1009 := fun i =>
  (if i.val < 48 then
      (if i.val < 24 then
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
      (0:ZMod 1009)))
    else
      (if i.val < 16 then
      (185:ZMod 1009)*a^10*b^2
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
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (136:ZMod 1009)*a^12*b^0)))))
    else
      (if i.val < 36 then
      (if i.val < 30 then
      (if i.val < 27 then
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 42 then
      (if i.val < 39 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (if i.val < 38 then
      (946:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009)))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 45 then
      (if i.val < 43 then
      (0:ZMod 1009)
    else
      (if i.val < 44 then
      (339:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 72 then
      (if i.val < 60 then
      (if i.val < 54 then
      (if i.val < 51 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (if i.val < 50 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 52 then
      (0:ZMod 1009)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 57 then
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (117:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 66 then
      (if i.val < 63 then
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (42:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009)))
    else
      (if i.val < 64 then
      (0:ZMod 1009)
    else
      (if i.val < 65 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 69 then
      (if i.val < 67 then
      (0:ZMod 1009)
    else
      (if i.val < 68 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 70 then
      (0:ZMod 1009)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 84 then
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 73 then
      (828:ZMod 1009)*a^4*b^8
    else
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 76 then
      (33:ZMod 1009)*a^6*b^6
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 90 then
      (if i.val < 87 then
      (if i.val < 85 then
      (0:ZMod 1009)
    else
      (if i.val < 86 then
      (704:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009)))
    else
      (if i.val < 88 then
      (977:ZMod 1009)*a^4*b^8
    else
      (if i.val < 89 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 93 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (if i.val < 92 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 94 then
      (0:ZMod 1009)
    else
      (if i.val < 95 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12)))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  185*a^10*b^2+136*a^12*b^0+946*a^8*b^4+339*a^10*b^2+117*a^6*b^6+42*a^8*b^4+828*a^4*b^8+33*a^6*b^6+704*a^2*b^10+977*a^4*b^8
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 8
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,23,37,43,56,61,72,75,85,87,95}:Finset (Fin 96)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (185:ZMod 1009)*8^0*a^10*b^2=(185:ZMod 1009)*a^10*b^2
      rw [show (185:ZMod 1009)*8^0=185 by decide]
    · change (136:ZMod 1009)*8^0*a^12*b^0=(136:ZMod 1009)*a^12*b^0
      rw [show (136:ZMod 1009)*8^0=136 by decide]
    · change (875:ZMod 1009)*8^1*a^8*b^4=(946:ZMod 1009)*a^8*b^4
      rw [show (875:ZMod 1009)*8^1=946 by decide]
    · change (673:ZMod 1009)*8^1*a^10*b^2=(339:ZMod 1009)*a^10*b^2
      rw [show (673:ZMod 1009)*8^1=339 by decide]
    · change (932:ZMod 1009)*8^2*a^6*b^6=(117:ZMod 1009)*a^6*b^6
      rw [show (932:ZMod 1009)*8^2=117 by decide]
    · change (852:ZMod 1009)*8^2*a^8*b^4=(42:ZMod 1009)*a^8*b^4
      rw [show (852:ZMod 1009)*8^2=42 by decide]
    · change (514:ZMod 1009)*8^3*a^4*b^8=(828:ZMod 1009)*a^4*b^8
      rw [show (514:ZMod 1009)*8^3=828 by decide]
    · change (408:ZMod 1009)*8^3*a^6*b^6=(33:ZMod 1009)*a^6*b^6
      rw [show (408:ZMod 1009)*8^3=33 by decide]
    · change (79:ZMod 1009)*8^4*a^2*b^10=(704:ZMod 1009)*a^2*b^10
      rw [show (79:ZMod 1009)*8^4=704 by decide]
    · change (134:ZMod 1009)*8^4*a^4*b^8=(977:ZMod 1009)*a^4*b^8
      rw [show (134:ZMod 1009)*8^4=977 by decide]
    · change (0:ZMod 1009)*8^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*8^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (15:Fin 96)∉({23,37,43,56,61,72,75,85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (23:Fin 96)∉({37,43,56,61,72,75,85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (37:Fin 96)∉({43,56,61,72,75,85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (43:Fin 96)∉({56,61,72,75,85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (56:Fin 96)∉({61,72,75,85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (61:Fin 96)∉({72,75,85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (72:Fin 96)∉({75,85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (75:Fin 96)∉({85,87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (85:Fin 96)∉({87,95}:Finset (Fin 96))),
    Finset.sum_insert (by decide : (87:Fin 96)∉({95}:Finset (Fin 96))),
    Finset.sum_singleton]
    rw [show termVec2 a b 15=(185:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 23=(136:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 37=(946:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 43=(339:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 56=(117:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 61=(42:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 72=(828:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 75=(33:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 85=(704:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 87=(977:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 95=(0:ZMod 1009)*a^0*b^12 from rfl]
    unfold poly2
    ring

end
end Conjectures.Erdos.P931.IntegerK20L3D8
