module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard37Value0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec4 (a b : ZMod 1009) : Fin 102 → ZMod 1009 := fun i =>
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
      (565:ZMod 1009)*a^12*b^4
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
      (917:ZMod 1009)*a^14*b^2))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (986:ZMod 1009)*a^16*b^0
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
      (119:ZMod 1009)*a^10*b^6))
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
      (951:ZMod 1009)*a^12*b^4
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
      (814:ZMod 1009)*a^6*b^10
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
      (185:ZMod 1009)*a^8*b^8))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (911:ZMod 1009)*a^10*b^6))))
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
      (240:ZMod 1009)*a^4*b^12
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
      (797:ZMod 1009)*a^6*b^10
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
      (625:ZMod 1009)*a^2*b^14
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^4*b^12)))))))
def poly4 (a b : ZMod 1009) : ZMod 1009 :=
  565*a^12*b^4+917*a^14*b^2+986*a^16*b^0+119*a^10*b^6+951*a^12*b^4+814*a^6*b^10+185*a^8*b^8+911*a^10*b^6+240*a^4*b^12+797*a^6*b^10+625*a^2*b^14
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b=poly4 a b := by
  change homogeneousTopLinear topColumns 4 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel4 (-12) 4 a b=poly4 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({12,20,23,33,38,51,59,62,72,77,90,98,101}:Finset (Fin 102)), termVec4 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (565:ZMod 1009)*5^0*a^12*b^4=(565:ZMod 1009)*a^12*b^4
      rw [show (565:ZMod 1009)*5^0=565 by decide]
    · change (917:ZMod 1009)*5^0*a^14*b^2=(917:ZMod 1009)*a^14*b^2
      rw [show (917:ZMod 1009)*5^0=917 by decide]
    · change (986:ZMod 1009)*5^0*a^16*b^0=(986:ZMod 1009)*a^16*b^0
      rw [show (986:ZMod 1009)*5^0=986 by decide]
    · change (831:ZMod 1009)*5^1*a^10*b^6=(119:ZMod 1009)*a^10*b^6
      rw [show (831:ZMod 1009)*5^1=119 by decide]
    · change (392:ZMod 1009)*5^1*a^12*b^4=(951:ZMod 1009)*a^12*b^4
      rw [show (392:ZMod 1009)*5^1=951 by decide]
    · change (194:ZMod 1009)*5^2*a^6*b^10=(814:ZMod 1009)*a^6*b^10
      rw [show (194:ZMod 1009)*5^2=814 by decide]
    · change (411:ZMod 1009)*5^2*a^8*b^8=(185:ZMod 1009)*a^8*b^8
      rw [show (411:ZMod 1009)*5^2=185 by decide]
    · change (884:ZMod 1009)*5^2*a^10*b^6=(911:ZMod 1009)*a^10*b^6
      rw [show (884:ZMod 1009)*5^2=911 by decide]
    · change (123:ZMod 1009)*5^3*a^4*b^12=(240:ZMod 1009)*a^4*b^12
      rw [show (123:ZMod 1009)*5^3=240 by decide]
    · change (749:ZMod 1009)*5^3*a^6*b^10=(797:ZMod 1009)*a^6*b^10
      rw [show (749:ZMod 1009)*5^3=797 by decide]
    · change (0:ZMod 1009)*5^4*a^0*b^16=(0:ZMod 1009)*a^0*b^16
      rw [show (0:ZMod 1009)*5^4=0 by decide]
    · change (1:ZMod 1009)*5^4*a^2*b^14=(625:ZMod 1009)*a^2*b^14
      rw [show (1:ZMod 1009)*5^4=625 by decide]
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
    rw [show termVec4 a b 12=(565:ZMod 1009)*a^12*b^4 from rfl,
      show termVec4 a b 20=(917:ZMod 1009)*a^14*b^2 from rfl,
      show termVec4 a b 23=(986:ZMod 1009)*a^16*b^0 from rfl,
      show termVec4 a b 33=(119:ZMod 1009)*a^10*b^6 from rfl,
      show termVec4 a b 38=(951:ZMod 1009)*a^12*b^4 from rfl,
      show termVec4 a b 51=(814:ZMod 1009)*a^6*b^10 from rfl,
      show termVec4 a b 59=(185:ZMod 1009)*a^8*b^8 from rfl,
      show termVec4 a b 62=(911:ZMod 1009)*a^10*b^6 from rfl,
      show termVec4 a b 72=(240:ZMod 1009)*a^4*b^12 from rfl,
      show termVec4 a b 77=(797:ZMod 1009)*a^6*b^10 from rfl,
      show termVec4 a b 90=(0:ZMod 1009)*a^0*b^16 from rfl,
      show termVec4 a b 98=(625:ZMod 1009)*a^2*b^14 from rfl,
      show termVec4 a b 101=(0:ZMod 1009)*a^4*b^12 from rfl]
    unfold poly4
    ring

def termVec5 (a b : ZMod 1009) : Fin 102 → ZMod 1009 := fun i =>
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
      (329:ZMod 1009)*a^12*b^4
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
      (957:ZMod 1009)*a^14*b^2))
    else
      (if i.val < 23 then
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 24 then
      (913:ZMod 1009)*a^16*b^0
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
      (795:ZMod 1009)*a^10*b^6))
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
      (854:ZMod 1009)*a^12*b^4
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
      (332:ZMod 1009)*a^6*b^10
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
      (503:ZMod 1009)*a^8*b^8))
    else
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (295:ZMod 1009)*a^10*b^6))))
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
      (34:ZMod 1009)*a^4*b^12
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
      (166:ZMod 1009)*a^6*b^10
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
      (302:ZMod 1009)*a^2*b^14
    else
      (0:ZMod 1009))
    else
      (if i.val < 101 then
      (0:ZMod 1009)
    else
      (625:ZMod 1009)*a^4*b^12)))))))
def poly5 (a b : ZMod 1009) : ZMod 1009 :=
  329*a^12*b^4+957*a^14*b^2+913*a^16*b^0+795*a^10*b^6+854*a^12*b^4+332*a^6*b^10+503*a^8*b^8+295*a^10*b^6+34*a^4*b^12+166*a^6*b^10+302*a^2*b^14+625*a^4*b^12
theorem value5_formula (a b : ZMod 1009) : system.value kernel5 a b=poly5 a b := by
  change homogeneousTopLinear topColumns 4 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel5 (-12) 4 a b=poly5 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({12,20,23,33,38,51,59,62,72,77,90,98,101}:Finset (Fin 102)), termVec5 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (329:ZMod 1009)*5^0*a^12*b^4=(329:ZMod 1009)*a^12*b^4
      rw [show (329:ZMod 1009)*5^0=329 by decide]
    · change (957:ZMod 1009)*5^0*a^14*b^2=(957:ZMod 1009)*a^14*b^2
      rw [show (957:ZMod 1009)*5^0=957 by decide]
    · change (913:ZMod 1009)*5^0*a^16*b^0=(913:ZMod 1009)*a^16*b^0
      rw [show (913:ZMod 1009)*5^0=913 by decide]
    · change (159:ZMod 1009)*5^1*a^10*b^6=(795:ZMod 1009)*a^10*b^6
      rw [show (159:ZMod 1009)*5^1=795 by decide]
    · change (978:ZMod 1009)*5^1*a^12*b^4=(854:ZMod 1009)*a^12*b^4
      rw [show (978:ZMod 1009)*5^1=854 by decide]
    · change (94:ZMod 1009)*5^2*a^6*b^10=(332:ZMod 1009)*a^6*b^10
      rw [show (94:ZMod 1009)*5^2=332 by decide]
    · change (343:ZMod 1009)*5^2*a^8*b^8=(503:ZMod 1009)*a^8*b^8
      rw [show (343:ZMod 1009)*5^2=503 by decide]
    · change (819:ZMod 1009)*5^2*a^10*b^6=(295:ZMod 1009)*a^10*b^6
      rw [show (819:ZMod 1009)*5^2=295 by decide]
    · change (194:ZMod 1009)*5^3*a^4*b^12=(34:ZMod 1009)*a^4*b^12
      rw [show (194:ZMod 1009)*5^3=34 by decide]
    · change (413:ZMod 1009)*5^3*a^6*b^10=(166:ZMod 1009)*a^6*b^10
      rw [show (413:ZMod 1009)*5^3=166 by decide]
    · change (0:ZMod 1009)*5^4*a^0*b^16=(0:ZMod 1009)*a^0*b^16
      rw [show (0:ZMod 1009)*5^4=0 by decide]
    · change (36:ZMod 1009)*5^4*a^2*b^14=(302:ZMod 1009)*a^2*b^14
      rw [show (36:ZMod 1009)*5^4=302 by decide]
    · change (1:ZMod 1009)*5^4*a^4*b^12=(625:ZMod 1009)*a^4*b^12
      rw [show (1:ZMod 1009)*5^4=625 by decide]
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
    rw [show termVec5 a b 12=(329:ZMod 1009)*a^12*b^4 from rfl,
      show termVec5 a b 20=(957:ZMod 1009)*a^14*b^2 from rfl,
      show termVec5 a b 23=(913:ZMod 1009)*a^16*b^0 from rfl,
      show termVec5 a b 33=(795:ZMod 1009)*a^10*b^6 from rfl,
      show termVec5 a b 38=(854:ZMod 1009)*a^12*b^4 from rfl,
      show termVec5 a b 51=(332:ZMod 1009)*a^6*b^10 from rfl,
      show termVec5 a b 59=(503:ZMod 1009)*a^8*b^8 from rfl,
      show termVec5 a b 62=(295:ZMod 1009)*a^10*b^6 from rfl,
      show termVec5 a b 72=(34:ZMod 1009)*a^4*b^12 from rfl,
      show termVec5 a b 77=(166:ZMod 1009)*a^6*b^10 from rfl,
      show termVec5 a b 90=(0:ZMod 1009)*a^0*b^16 from rfl,
      show termVec5 a b 98=(302:ZMod 1009)*a^2*b^14 from rfl,
      show termVec5 a b 101=(625:ZMod 1009)*a^4*b^12 from rfl]
    unfold poly5
    ring
end
end Conjectures.Erdos.P931.IntegerK16L4D5
