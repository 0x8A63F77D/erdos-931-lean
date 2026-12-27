module
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6Shard27System

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 78 → ZMod 1009 := fun i =>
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (952:ZMod 1009)*a^10*b^2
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
      (0:ZMod 1009))
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (if i.val < 18 then
      (355:ZMod 1009)*a^12*b^0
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
      (0:ZMod 1009))
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (481:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (517:ZMod 1009)*a^10*b^2)))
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
      (771:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (210:ZMod 1009)*a^8*b^4))))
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
      (0:ZMod 1009)
    else
      (if i.val < 57 then
      (178:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (967:ZMod 1009)*a^6*b^6)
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
      (996:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (228:ZMod 1009)*a^4*b^8)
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
      (0:ZMod 1009)
    else
      (if i.val < 77 then
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  952*a^10*b^2+355*a^12*b^0+481*a^8*b^4+517*a^10*b^2+771*a^6*b^6+210*a^8*b^4+178*a^4*b^8+967*a^6*b^6+996*a^2*b^10+228*a^4*b^8
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (952:ZMod 1009)*6^0*a^10*b^2=(952:ZMod 1009)*a^10*b^2
      rw [show (952:ZMod 1009)*6^0=952 by decide]
    · change (355:ZMod 1009)*6^0*a^12*b^0=(355:ZMod 1009)*a^12*b^0
      rw [show (355:ZMod 1009)*6^0=355 by decide]
    · change (921:ZMod 1009)*6^1*a^8*b^4=(481:ZMod 1009)*a^8*b^4
      rw [show (921:ZMod 1009)*6^1=481 by decide]
    · change (927:ZMod 1009)*6^1*a^10*b^2=(517:ZMod 1009)*a^10*b^2
      rw [show (927:ZMod 1009)*6^1=517 by decide]
    · change (610:ZMod 1009)*6^2*a^6*b^6=(771:ZMod 1009)*a^6*b^6
      rw [show (610:ZMod 1009)*6^2=771 by decide]
    · change (174:ZMod 1009)*6^2*a^8*b^4=(210:ZMod 1009)*a^8*b^4
      rw [show (174:ZMod 1009)*6^2=210 by decide]
    · change (851:ZMod 1009)*6^3*a^4*b^8=(178:ZMod 1009)*a^4*b^8
      rw [show (851:ZMod 1009)*6^3=178 by decide]
    · change (196:ZMod 1009)*6^3*a^6*b^6=(967:ZMod 1009)*a^6*b^6
      rw [show (196:ZMod 1009)*6^3=967 by decide]
    · change (907:ZMod 1009)*6^4*a^2*b^10=(996:ZMod 1009)*a^2*b^10
      rw [show (907:ZMod 1009)*6^4=996 by decide]
    · change (159:ZMod 1009)*6^4*a^4*b^8=(228:ZMod 1009)*a^4*b^8
      rw [show (159:ZMod 1009)*6^4=228 by decide]
    · change (0:ZMod 1009)*6^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*6^5=0 by decide]
    · change (0:ZMod 1009)*6^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*6^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 78)∉({17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (17:Fin 78)∉({28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (28:Fin 78)∉({33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (33:Fin 78)∉({43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (43:Fin 78)∉({47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (47:Fin 78)∉({56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (56:Fin 78)∉({59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (59:Fin 78)∉({67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (67:Fin 78)∉({69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (69:Fin 78)∉({76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (76:Fin 78)∉({77}:Finset (Fin 78))),
    Finset.sum_singleton]
    rw [show termVec0 a b 11=(952:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 17=(355:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 28=(481:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 33=(517:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 43=(771:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 47=(210:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 56=(178:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 59=(967:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 67=(996:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 69=(228:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 76=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 77=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

def termVec1 (a b : ZMod 1009) : Fin 78 → ZMod 1009 := fun i =>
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (579:ZMod 1009)*a^10*b^2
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
      (0:ZMod 1009))
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (if i.val < 18 then
      (927:ZMod 1009)*a^12*b^0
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
      (0:ZMod 1009))
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (228:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (196:ZMod 1009)*a^10*b^2)))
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
      (632:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (443:ZMod 1009)*a^8*b^4))))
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
      (0:ZMod 1009)
    else
      (if i.val < 57 then
      (546:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (1006:ZMod 1009)*a^6*b^6)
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
      (145:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (485:ZMod 1009)*a^4*b^8)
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
      (0:ZMod 1009)
    else
      (if i.val < 77 then
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  579*a^10*b^2+927*a^12*b^0+228*a^8*b^4+196*a^10*b^2+632*a^6*b^6+443*a^8*b^4+546*a^4*b^8+1006*a^6*b^6+145*a^2*b^10+485*a^4*b^8
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (579:ZMod 1009)*6^0*a^10*b^2=(579:ZMod 1009)*a^10*b^2
      rw [show (579:ZMod 1009)*6^0=579 by decide]
    · change (927:ZMod 1009)*6^0*a^12*b^0=(927:ZMod 1009)*a^12*b^0
      rw [show (927:ZMod 1009)*6^0=927 by decide]
    · change (38:ZMod 1009)*6^1*a^8*b^4=(228:ZMod 1009)*a^8*b^4
      rw [show (38:ZMod 1009)*6^1=228 by decide]
    · change (369:ZMod 1009)*6^1*a^10*b^2=(196:ZMod 1009)*a^10*b^2
      rw [show (369:ZMod 1009)*6^1=196 by decide]
    · change (466:ZMod 1009)*6^2*a^6*b^6=(632:ZMod 1009)*a^6*b^6
      rw [show (466:ZMod 1009)*6^2=632 by decide]
    · change (713:ZMod 1009)*6^2*a^8*b^4=(443:ZMod 1009)*a^8*b^4
      rw [show (713:ZMod 1009)*6^2=443 by decide]
    · change (479:ZMod 1009)*6^3*a^4*b^8=(546:ZMod 1009)*a^4*b^8
      rw [show (479:ZMod 1009)*6^3=546 by decide]
    · change (14:ZMod 1009)*6^3*a^6*b^6=(1006:ZMod 1009)*a^6*b^6
      rw [show (14:ZMod 1009)*6^3=1006 by decide]
    · change (672:ZMod 1009)*6^4*a^2*b^10=(145:ZMod 1009)*a^2*b^10
      rw [show (672:ZMod 1009)*6^4=145 by decide]
    · change (856:ZMod 1009)*6^4*a^4*b^8=(485:ZMod 1009)*a^4*b^8
      rw [show (856:ZMod 1009)*6^4=485 by decide]
    · change (0:ZMod 1009)*6^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*6^5=0 by decide]
    · change (0:ZMod 1009)*6^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*6^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 78)∉({17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (17:Fin 78)∉({28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (28:Fin 78)∉({33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (33:Fin 78)∉({43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (43:Fin 78)∉({47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (47:Fin 78)∉({56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (56:Fin 78)∉({59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (59:Fin 78)∉({67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (67:Fin 78)∉({69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (69:Fin 78)∉({76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (76:Fin 78)∉({77}:Finset (Fin 78))),
    Finset.sum_singleton]
    rw [show termVec1 a b 11=(579:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 17=(927:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 28=(228:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 33=(196:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 43=(632:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 47=(443:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 56=(546:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 59=(1006:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 67=(145:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 69=(485:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 76=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec1 a b 77=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly1
    ring

def termVec2 (a b : ZMod 1009) : Fin 78 → ZMod 1009 := fun i =>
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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (230:ZMod 1009)*a^10*b^2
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
      (0:ZMod 1009))
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (if i.val < 18 then
      (336:ZMod 1009)*a^12*b^0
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
      (0:ZMod 1009))
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (598:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (366:ZMod 1009)*a^10*b^2)))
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
      (184:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (108:ZMod 1009)*a^8*b^4))))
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
      (0:ZMod 1009)
    else
      (if i.val < 57 then
      (321:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (676:ZMod 1009)*a^6*b^6)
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
      (198:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (201:ZMod 1009)*a^4*b^8)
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
      (0:ZMod 1009)
    else
      (if i.val < 77 then
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  230*a^10*b^2+336*a^12*b^0+598*a^8*b^4+366*a^10*b^2+184*a^6*b^6+108*a^8*b^4+321*a^4*b^8+676*a^6*b^6+198*a^2*b^10+201*a^4*b^8
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (230:ZMod 1009)*6^0*a^10*b^2=(230:ZMod 1009)*a^10*b^2
      rw [show (230:ZMod 1009)*6^0=230 by decide]
    · change (336:ZMod 1009)*6^0*a^12*b^0=(336:ZMod 1009)*a^12*b^0
      rw [show (336:ZMod 1009)*6^0=336 by decide]
    · change (436:ZMod 1009)*6^1*a^8*b^4=(598:ZMod 1009)*a^8*b^4
      rw [show (436:ZMod 1009)*6^1=598 by decide]
    · change (61:ZMod 1009)*6^1*a^10*b^2=(366:ZMod 1009)*a^10*b^2
      rw [show (61:ZMod 1009)*6^1=366 by decide]
    · change (902:ZMod 1009)*6^2*a^6*b^6=(184:ZMod 1009)*a^6*b^6
      rw [show (902:ZMod 1009)*6^2=184 by decide]
    · change (3:ZMod 1009)*6^2*a^8*b^4=(108:ZMod 1009)*a^8*b^4
      rw [show (3:ZMod 1009)*6^2=108 by decide]
    · change (520:ZMod 1009)*6^3*a^4*b^8=(321:ZMod 1009)*a^4*b^8
      rw [show (520:ZMod 1009)*6^3=321 by decide]
    · change (545:ZMod 1009)*6^3*a^6*b^6=(676:ZMod 1009)*a^6*b^6
      rw [show (545:ZMod 1009)*6^3=676 by decide]
    · change (855:ZMod 1009)*6^4*a^2*b^10=(198:ZMod 1009)*a^2*b^10
      rw [show (855:ZMod 1009)*6^4=198 by decide]
    · change (180:ZMod 1009)*6^4*a^4*b^8=(201:ZMod 1009)*a^4*b^8
      rw [show (180:ZMod 1009)*6^4=201 by decide]
    · change (0:ZMod 1009)*6^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*6^5=0 by decide]
    · change (0:ZMod 1009)*6^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*6^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 78)∉({17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (17:Fin 78)∉({28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (28:Fin 78)∉({33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (33:Fin 78)∉({43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (43:Fin 78)∉({47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (47:Fin 78)∉({56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (56:Fin 78)∉({59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (59:Fin 78)∉({67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (67:Fin 78)∉({69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (69:Fin 78)∉({76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (76:Fin 78)∉({77}:Finset (Fin 78))),
    Finset.sum_singleton]
    rw [show termVec2 a b 11=(230:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 17=(336:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 28=(598:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 33=(366:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 43=(184:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 47=(108:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 56=(321:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 59=(676:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 67=(198:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 69=(201:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 76=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec2 a b 77=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly2
    ring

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
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (727:ZMod 1009)*a^10*b^2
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
      (0:ZMod 1009))
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (if i.val < 18 then
      (864:ZMod 1009)*a^12*b^0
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
      (0:ZMod 1009))
    else
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (495:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 34 then
      (if i.val < 31 then
      (if i.val < 30 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (603:ZMod 1009)*a^10*b^2)))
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
      (495:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (138:ZMod 1009)*a^8*b^4))))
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
      (0:ZMod 1009)
    else
      (if i.val < 57 then
      (882:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 68 then
      (if i.val < 63 then
      (if i.val < 60 then
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (470:ZMod 1009)*a^6*b^6)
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
      (810:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 73 then
      (if i.val < 70 then
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (786:ZMod 1009)*a^4*b^8)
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
      (0:ZMod 1009)
    else
      (if i.val < 77 then
      (0:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  727*a^10*b^2+864*a^12*b^0+495*a^8*b^4+603*a^10*b^2+495*a^6*b^6+138*a^8*b^4+882*a^4*b^8+470*a^6*b^6+810*a^2*b^10+786*a^4*b^8
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 6
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({11,17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (727:ZMod 1009)*6^0*a^10*b^2=(727:ZMod 1009)*a^10*b^2
      rw [show (727:ZMod 1009)*6^0=727 by decide]
    · change (864:ZMod 1009)*6^0*a^12*b^0=(864:ZMod 1009)*a^12*b^0
      rw [show (864:ZMod 1009)*6^0=864 by decide]
    · change (587:ZMod 1009)*6^1*a^8*b^4=(495:ZMod 1009)*a^8*b^4
      rw [show (587:ZMod 1009)*6^1=495 by decide]
    · change (605:ZMod 1009)*6^1*a^10*b^2=(603:ZMod 1009)*a^10*b^2
      rw [show (605:ZMod 1009)*6^1=603 by decide]
    · change (266:ZMod 1009)*6^2*a^6*b^6=(495:ZMod 1009)*a^6*b^6
      rw [show (266:ZMod 1009)*6^2=495 by decide]
    · change (172:ZMod 1009)*6^2*a^8*b^4=(138:ZMod 1009)*a^8*b^4
      rw [show (172:ZMod 1009)*6^2=138 by decide]
    · change (929:ZMod 1009)*6^3*a^4*b^8=(882:ZMod 1009)*a^4*b^8
      rw [show (929:ZMod 1009)*6^3=882 by decide]
    · change (161:ZMod 1009)*6^3*a^6*b^6=(470:ZMod 1009)*a^6*b^6
      rw [show (161:ZMod 1009)*6^3=470 by decide]
    · change (379:ZMod 1009)*6^4*a^2*b^10=(810:ZMod 1009)*a^2*b^10
      rw [show (379:ZMod 1009)*6^4=810 by decide]
    · change (734:ZMod 1009)*6^4*a^4*b^8=(786:ZMod 1009)*a^4*b^8
      rw [show (734:ZMod 1009)*6^4=786 by decide]
    · change (0:ZMod 1009)*6^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*6^5=0 by decide]
    · change (0:ZMod 1009)*6^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*6^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (11:Fin 78)∉({17,28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (17:Fin 78)∉({28,33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (28:Fin 78)∉({33,43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (33:Fin 78)∉({43,47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (43:Fin 78)∉({47,56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (47:Fin 78)∉({56,59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (56:Fin 78)∉({59,67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (59:Fin 78)∉({67,69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (67:Fin 78)∉({69,76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (69:Fin 78)∉({76,77}:Finset (Fin 78))),
    Finset.sum_insert (by decide : (76:Fin 78)∉({77}:Finset (Fin 78))),
    Finset.sum_singleton]
    rw [show termVec3 a b 11=(727:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 17=(864:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 28=(495:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 33=(603:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 43=(495:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 47=(138:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 56=(882:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 59=(470:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 67=(810:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 69=(786:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 76=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec3 a b 77=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly3
    ring
end
end Conjectures.Erdos.P931.IntegerK15L3D6
