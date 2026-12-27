module
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7Shard31System

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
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
      (194:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 13 then
      (0:ZMod 1009)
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
      (238:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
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
      (160:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (210:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (885:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 45 then
      (0:ZMod 1009)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (633:ZMod 1009)*a^8*b^4)))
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
      (0:ZMod 1009)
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
      (324:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (120:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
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
      (0:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (564:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (383:ZMod 1009)*a^4*b^8))))
    else
      (if i.val < 78 then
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  194*a^10*b^2+238*a^12*b^0+160*a^8*b^4+210*a^10*b^2+885*a^6*b^6+633*a^8*b^4+324*a^4*b^8+120*a^6*b^6+564*a^2*b^10+383*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (194:ZMod 1009)*7^0*a^10*b^2=(194:ZMod 1009)*a^10*b^2
      rw [show (194:ZMod 1009)*7^0=194 by decide]
    · change (238:ZMod 1009)*7^0*a^12*b^0=(238:ZMod 1009)*a^12*b^0
      rw [show (238:ZMod 1009)*7^0=238 by decide]
    · change (167:ZMod 1009)*7^1*a^8*b^4=(160:ZMod 1009)*a^8*b^4
      rw [show (167:ZMod 1009)*7^1=160 by decide]
    · change (30:ZMod 1009)*7^1*a^10*b^2=(210:ZMod 1009)*a^10*b^2
      rw [show (30:ZMod 1009)*7^1=210 by decide]
    · change (677:ZMod 1009)*7^2*a^6*b^6=(885:ZMod 1009)*a^6*b^6
      rw [show (677:ZMod 1009)*7^2=885 by decide]
    · change (816:ZMod 1009)*7^2*a^8*b^4=(633:ZMod 1009)*a^8*b^4
      rw [show (816:ZMod 1009)*7^2=633 by decide]
    · change (654:ZMod 1009)*7^3*a^4*b^8=(324:ZMod 1009)*a^4*b^8
      rw [show (654:ZMod 1009)*7^3=324 by decide]
    · change (18:ZMod 1009)*7^3*a^6*b^6=(120:ZMod 1009)*a^6*b^6
      rw [show (18:ZMod 1009)*7^3=120 by decide]
    · change (531:ZMod 1009)*7^4*a^2*b^10=(564:ZMod 1009)*a^2*b^10
      rw [show (531:ZMod 1009)*7^4=564 by decide]
    · change (1:ZMod 1009)*7^4*a^4*b^8=(383:ZMod 1009)*a^4*b^8
      rw [show (1:ZMod 1009)*7^4=383 by decide]
    · change (0:ZMod 1009)*7^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*7^5=0 by decide]
    · change (0:ZMod 1009)*7^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*7^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 84)∉({16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (16:Fin 84)∉({27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (27:Fin 84)∉({31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (31:Fin 84)∉({42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (42:Fin 84)∉({46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (46:Fin 84)∉({56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (56:Fin 84)∉({59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (59:Fin 84)∉({69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (69:Fin 84)∉({72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (72:Fin 84)∉({81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (81:Fin 84)∉({83}:Finset (Fin 84))),
    Finset.sum_singleton]
    rw [show termVec0 a b 11=(194:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 16=(238:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 27=(160:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 31=(210:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 42=(885:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 46=(633:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 56=(324:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 59=(120:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 69=(564:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 72=(383:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 81=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 83=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

def termVec1 (a b : ZMod 1009) : Fin 84 → ZMod 1009 := fun i =>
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
      (711:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 13 then
      (0:ZMod 1009)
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
      (717:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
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
      (969:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (133:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (211:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 45 then
      (0:ZMod 1009)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (585:ZMod 1009)*a^8*b^4)))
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
      (0:ZMod 1009)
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
      (537:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (11:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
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
      (0:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (28:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^4*b^8))))
    else
      (if i.val < 78 then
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  711*a^10*b^2+717*a^12*b^0+969*a^8*b^4+133*a^10*b^2+211*a^6*b^6+585*a^8*b^4+537*a^4*b^8+11*a^6*b^6+28*a^2*b^10
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (711:ZMod 1009)*7^0*a^10*b^2=(711:ZMod 1009)*a^10*b^2
      rw [show (711:ZMod 1009)*7^0=711 by decide]
    · change (717:ZMod 1009)*7^0*a^12*b^0=(717:ZMod 1009)*a^12*b^0
      rw [show (717:ZMod 1009)*7^0=717 by decide]
    · change (715:ZMod 1009)*7^1*a^8*b^4=(969:ZMod 1009)*a^8*b^4
      rw [show (715:ZMod 1009)*7^1=969 by decide]
    · change (19:ZMod 1009)*7^1*a^10*b^2=(133:ZMod 1009)*a^10*b^2
      rw [show (19:ZMod 1009)*7^1=133 by decide]
    · change (272:ZMod 1009)*7^2*a^6*b^6=(211:ZMod 1009)*a^6*b^6
      rw [show (272:ZMod 1009)*7^2=211 by decide]
    · change (362:ZMod 1009)*7^2*a^8*b^4=(585:ZMod 1009)*a^8*b^4
      rw [show (362:ZMod 1009)*7^2=585 by decide]
    · change (131:ZMod 1009)*7^3*a^4*b^8=(537:ZMod 1009)*a^4*b^8
      rw [show (131:ZMod 1009)*7^3=537 by decide]
    · change (153:ZMod 1009)*7^3*a^6*b^6=(11:ZMod 1009)*a^6*b^6
      rw [show (153:ZMod 1009)*7^3=11 by decide]
    · change (606:ZMod 1009)*7^4*a^2*b^10=(28:ZMod 1009)*a^2*b^10
      rw [show (606:ZMod 1009)*7^4=28 by decide]
    · change (0:ZMod 1009)*7^4*a^4*b^8=(0:ZMod 1009)*a^4*b^8
      rw [show (0:ZMod 1009)*7^4=0 by decide]
    · change (0:ZMod 1009)*7^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*7^5=0 by decide]
    · change (0:ZMod 1009)*7^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*7^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 84)∉({16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (16:Fin 84)∉({27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (27:Fin 84)∉({31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (31:Fin 84)∉({42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (42:Fin 84)∉({46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (46:Fin 84)∉({56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (56:Fin 84)∉({59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (59:Fin 84)∉({69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (69:Fin 84)∉({72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (72:Fin 84)∉({81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (81:Fin 84)∉({83}:Finset (Fin 84))),
    Finset.sum_singleton]
    rw [show termVec1 a b 11=(711:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 16=(717:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 27=(969:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 31=(133:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 42=(211:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 46=(585:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 56=(537:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 59=(11:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 69=(28:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 72=(0:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 81=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec1 a b 83=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly1
    ring

def termVec2 (a b : ZMod 1009) : Fin 84 → ZMod 1009 := fun i =>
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
      (211:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 13 then
      (0:ZMod 1009)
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
      (979:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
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
      (650:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (311:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (280:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 45 then
      (0:ZMod 1009)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (904:ZMod 1009)*a^8*b^4)))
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
      (0:ZMod 1009)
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
      (920:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (643:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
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
      (0:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (209:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^4*b^8))))
    else
      (if i.val < 78 then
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  211*a^10*b^2+979*a^12*b^0+650*a^8*b^4+311*a^10*b^2+280*a^6*b^6+904*a^8*b^4+920*a^4*b^8+643*a^6*b^6+209*a^2*b^10
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (211:ZMod 1009)*7^0*a^10*b^2=(211:ZMod 1009)*a^10*b^2
      rw [show (211:ZMod 1009)*7^0=211 by decide]
    · change (979:ZMod 1009)*7^0*a^12*b^0=(979:ZMod 1009)*a^12*b^0
      rw [show (979:ZMod 1009)*7^0=979 by decide]
    · change (237:ZMod 1009)*7^1*a^8*b^4=(650:ZMod 1009)*a^8*b^4
      rw [show (237:ZMod 1009)*7^1=650 by decide]
    · change (621:ZMod 1009)*7^1*a^10*b^2=(311:ZMod 1009)*a^10*b^2
      rw [show (621:ZMod 1009)*7^1=311 by decide]
    · change (294:ZMod 1009)*7^2*a^6*b^6=(280:ZMod 1009)*a^6*b^6
      rw [show (294:ZMod 1009)*7^2=280 by decide]
    · change (142:ZMod 1009)*7^2*a^8*b^4=(904:ZMod 1009)*a^8*b^4
      rw [show (142:ZMod 1009)*7^2=904 by decide]
    · change (138:ZMod 1009)*7^3*a^4*b^8=(920:ZMod 1009)*a^4*b^8
      rw [show (138:ZMod 1009)*7^3=920 by decide]
    · change (46:ZMod 1009)*7^3*a^6*b^6=(643:ZMod 1009)*a^6*b^6
      rw [show (46:ZMod 1009)*7^3=643 by decide]
    · change (127:ZMod 1009)*7^4*a^2*b^10=(209:ZMod 1009)*a^2*b^10
      rw [show (127:ZMod 1009)*7^4=209 by decide]
    · change (0:ZMod 1009)*7^4*a^4*b^8=(0:ZMod 1009)*a^4*b^8
      rw [show (0:ZMod 1009)*7^4=0 by decide]
    · change (0:ZMod 1009)*7^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*7^5=0 by decide]
    · change (0:ZMod 1009)*7^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*7^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 84)∉({16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (16:Fin 84)∉({27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (27:Fin 84)∉({31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (31:Fin 84)∉({42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (42:Fin 84)∉({46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (46:Fin 84)∉({56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (56:Fin 84)∉({59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (59:Fin 84)∉({69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (69:Fin 84)∉({72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (72:Fin 84)∉({81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (81:Fin 84)∉({83}:Finset (Fin 84))),
    Finset.sum_singleton]
    rw [show termVec2 a b 11=(211:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 16=(979:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 27=(650:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 31=(311:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 42=(280:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 46=(904:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 56=(920:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 59=(643:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 69=(209:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 72=(0:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 81=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 83=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly2
    ring

def termVec3 (a b : ZMod 1009) : Fin 84 → ZMod 1009 := fun i =>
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
      (567:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 13 then
      (0:ZMod 1009)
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
      (790:ZMod 1009)*a^12*b^0
    else
      (0:ZMod 1009)))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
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
      (556:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      (811:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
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
      (379:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 45 then
      (0:ZMod 1009)
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (706:ZMod 1009)*a^8*b^4)))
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
      (0:ZMod 1009)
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
      (867:ZMod 1009)*a^4*b^8)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      (0:ZMod 1009)
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (304:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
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
      (0:ZMod 1009))))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (882:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (if i.val < 72 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^4*b^8))))
    else
      (if i.val < 78 then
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
      (0:ZMod 1009)*a^0*b^12
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  567*a^10*b^2+790*a^12*b^0+556*a^8*b^4+811*a^10*b^2+379*a^6*b^6+706*a^8*b^4+867*a^4*b^8+304*a^6*b^6+882*a^2*b^10
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (567:ZMod 1009)*7^0*a^10*b^2=(567:ZMod 1009)*a^10*b^2
      rw [show (567:ZMod 1009)*7^0=567 by decide]
    · change (790:ZMod 1009)*7^0*a^12*b^0=(790:ZMod 1009)*a^12*b^0
      rw [show (790:ZMod 1009)*7^0=790 by decide]
    · change (656:ZMod 1009)*7^1*a^8*b^4=(556:ZMod 1009)*a^8*b^4
      rw [show (656:ZMod 1009)*7^1=556 by decide]
    · change (260:ZMod 1009)*7^1*a^10*b^2=(811:ZMod 1009)*a^10*b^2
      rw [show (260:ZMod 1009)*7^1=811 by decide]
    · change (852:ZMod 1009)*7^2*a^6*b^6=(379:ZMod 1009)*a^6*b^6
      rw [show (852:ZMod 1009)*7^2=379 by decide]
    · change (35:ZMod 1009)*7^2*a^8*b^4=(706:ZMod 1009)*a^8*b^4
      rw [show (35:ZMod 1009)*7^2=706 by decide]
    · change (685:ZMod 1009)*7^3*a^4*b^8=(867:ZMod 1009)*a^4*b^8
      rw [show (685:ZMod 1009)*7^3=867 by decide]
    · change (651:ZMod 1009)*7^3*a^6*b^6=(304:ZMod 1009)*a^6*b^6
      rw [show (651:ZMod 1009)*7^3=304 by decide]
    · change (927:ZMod 1009)*7^4*a^2*b^10=(882:ZMod 1009)*a^2*b^10
      rw [show (927:ZMod 1009)*7^4=882 by decide]
    · change (0:ZMod 1009)*7^4*a^4*b^8=(0:ZMod 1009)*a^4*b^8
      rw [show (0:ZMod 1009)*7^4=0 by decide]
    · change (0:ZMod 1009)*7^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*7^5=0 by decide]
    · change (0:ZMod 1009)*7^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*7^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 84)∉({16,27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (16:Fin 84)∉({27,31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (27:Fin 84)∉({31,42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (31:Fin 84)∉({42,46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (42:Fin 84)∉({46,56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (46:Fin 84)∉({56,59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (56:Fin 84)∉({59,69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (59:Fin 84)∉({69,72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (69:Fin 84)∉({72,81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (72:Fin 84)∉({81,83}:Finset (Fin 84))),
    Finset.sum_insert (by decide : (81:Fin 84)∉({83}:Finset (Fin 84))),
    Finset.sum_singleton]
    rw [show termVec3 a b 11=(567:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 16=(790:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 27=(556:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 31=(811:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 42=(379:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 46=(706:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 56=(867:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 59=(304:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 69=(882:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 72=(0:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 81=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec3 a b 83=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly3
    ring
end
end Conjectures.Erdos.P931.IntegerK16L3D7
