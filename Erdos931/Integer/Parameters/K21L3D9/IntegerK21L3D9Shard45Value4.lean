module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard41Value0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec4 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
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
      (if i.val < 11 then
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (if i.val < 15 then
      (0:ZMod 1009)
    else
      (889:ZMod 1009)*a^10*b^2))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (632:ZMod 1009)*a^12*b^0))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (452:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (968:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (530:ZMod 1009)*a^6*b^6
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (892:ZMod 1009)*a^8*b^4))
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
      (0:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (0:ZMod 1009)
    else
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 73 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (if i.val < 76 then
      (834:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 80 then
      (780:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 85 then
      (0:ZMod 1009)
    else
      (if i.val < 86 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (if i.val < 89 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (346:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (69:ZMod 1009)*a^4*b^8
    else
      (if i.val < 96 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      (0:ZMod 1009)
    else
      (if i.val < 103 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly4 (a b : ZMod 1009) : ZMod 1009 :=
  889*a^10*b^2+632*a^12*b^0+452*a^8*b^4+968*a^10*b^2+530*a^6*b^6+892*a^8*b^4+834*a^4*b^8+780*a^6*b^6+346*a^2*b^10+69*a^4*b^8
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b=poly4 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel4 (-10) 2 a b=poly4 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec4 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (889:ZMod 1009)*9^0*a^10*b^2=(889:ZMod 1009)*a^10*b^2
      rw [show (889:ZMod 1009)*9^0=889 by decide]
    · change (632:ZMod 1009)*9^0*a^12*b^0=(632:ZMod 1009)*a^12*b^0
      rw [show (632:ZMod 1009)*9^0=632 by decide]
    · change (835:ZMod 1009)*9^1*a^8*b^4=(452:ZMod 1009)*a^8*b^4
      rw [show (835:ZMod 1009)*9^1=452 by decide]
    · change (556:ZMod 1009)*9^1*a^10*b^2=(968:ZMod 1009)*a^10*b^2
      rw [show (556:ZMod 1009)*9^1=968 by decide]
    · change (19:ZMod 1009)*9^2*a^6*b^6=(530:ZMod 1009)*a^6*b^6
      rw [show (19:ZMod 1009)*9^2=530 by decide]
    · change (447:ZMod 1009)*9^2*a^8*b^4=(892:ZMod 1009)*a^8*b^4
      rw [show (447:ZMod 1009)*9^2=892 by decide]
    · change (379:ZMod 1009)*9^3*a^4*b^8=(834:ZMod 1009)*a^4*b^8
      rw [show (379:ZMod 1009)*9^3=834 by decide]
    · change (790:ZMod 1009)*9^3*a^6*b^6=(780:ZMod 1009)*a^6*b^6
      rw [show (790:ZMod 1009)*9^3=780 by decide]
    · change (542:ZMod 1009)*9^4*a^2*b^10=(346:ZMod 1009)*a^2*b^10
      rw [show (542:ZMod 1009)*9^4=346 by decide]
    · change (633:ZMod 1009)*9^4*a^4*b^8=(69:ZMod 1009)*a^4*b^8
      rw [show (633:ZMod 1009)*9^4=69 by decide]
    · change (0:ZMod 1009)*9^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*9^5=0 by decide]
    · change (0:ZMod 1009)*9^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*9^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (15:Fin 108)∉({22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (22:Fin 108)∉({37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (37:Fin 108)∉({43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (43:Fin 108)∉({57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (57:Fin 108)∉({62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (62:Fin 108)∉({75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (75:Fin 108)∉({79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (79:Fin 108)∉({91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (91:Fin 108)∉({94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (94:Fin 108)∉({105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (105:Fin 108)∉({107}:Finset (Fin 108))),
    Finset.sum_singleton]
    rw [show termVec4 a b 15=(889:ZMod 1009)*a^10*b^2 from rfl,
      show termVec4 a b 22=(632:ZMod 1009)*a^12*b^0 from rfl,
      show termVec4 a b 37=(452:ZMod 1009)*a^8*b^4 from rfl,
      show termVec4 a b 43=(968:ZMod 1009)*a^10*b^2 from rfl,
      show termVec4 a b 57=(530:ZMod 1009)*a^6*b^6 from rfl,
      show termVec4 a b 62=(892:ZMod 1009)*a^8*b^4 from rfl,
      show termVec4 a b 75=(834:ZMod 1009)*a^4*b^8 from rfl,
      show termVec4 a b 79=(780:ZMod 1009)*a^6*b^6 from rfl,
      show termVec4 a b 91=(346:ZMod 1009)*a^2*b^10 from rfl,
      show termVec4 a b 94=(69:ZMod 1009)*a^4*b^8 from rfl,
      show termVec4 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec4 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly4
    ring

def termVec5 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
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
      (if i.val < 11 then
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (if i.val < 15 then
      (0:ZMod 1009)
    else
      (4:ZMod 1009)*a^10*b^2))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (502:ZMod 1009)*a^12*b^0))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (88:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (427:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (733:ZMod 1009)*a^6*b^6
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (643:ZMod 1009)*a^8*b^4))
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
      (0:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (0:ZMod 1009)
    else
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 73 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (if i.val < 76 then
      (1002:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 80 then
      (629:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 85 then
      (0:ZMod 1009)
    else
      (if i.val < 86 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (if i.val < 89 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (508:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (775:ZMod 1009)*a^4*b^8
    else
      (if i.val < 96 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      (0:ZMod 1009)
    else
      (if i.val < 103 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly5 (a b : ZMod 1009) : ZMod 1009 :=
  4*a^10*b^2+502*a^12*b^0+88*a^8*b^4+427*a^10*b^2+733*a^6*b^6+643*a^8*b^4+1002*a^4*b^8+629*a^6*b^6+508*a^2*b^10+775*a^4*b^8
theorem value5_formula (a b : ZMod 1009) : system.value kernel5 a b=poly5 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel5 (-10) 2 a b=poly5 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec5 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (4:ZMod 1009)*9^0*a^10*b^2=(4:ZMod 1009)*a^10*b^2
      rw [show (4:ZMod 1009)*9^0=4 by decide]
    · change (502:ZMod 1009)*9^0*a^12*b^0=(502:ZMod 1009)*a^12*b^0
      rw [show (502:ZMod 1009)*9^0=502 by decide]
    · change (234:ZMod 1009)*9^1*a^8*b^4=(88:ZMod 1009)*a^8*b^4
      rw [show (234:ZMod 1009)*9^1=88 by decide]
    · change (608:ZMod 1009)*9^1*a^10*b^2=(427:ZMod 1009)*a^10*b^2
      rw [show (608:ZMod 1009)*9^1=427 by decide]
    · change (744:ZMod 1009)*9^2*a^6*b^6=(733:ZMod 1009)*a^6*b^6
      rw [show (744:ZMod 1009)*9^2=733 by decide]
    · change (855:ZMod 1009)*9^2*a^8*b^4=(643:ZMod 1009)*a^8*b^4
      rw [show (855:ZMod 1009)*9^2=643 by decide]
    · change (782:ZMod 1009)*9^3*a^4*b^8=(1002:ZMod 1009)*a^4*b^8
      rw [show (782:ZMod 1009)*9^3=1002 by decide]
    · change (650:ZMod 1009)*9^3*a^6*b^6=(629:ZMod 1009)*a^6*b^6
      rw [show (650:ZMod 1009)*9^3=629 by decide]
    · change (405:ZMod 1009)*9^4*a^2*b^10=(508:ZMod 1009)*a^2*b^10
      rw [show (405:ZMod 1009)*9^4=508 by decide]
    · change (310:ZMod 1009)*9^4*a^4*b^8=(775:ZMod 1009)*a^4*b^8
      rw [show (310:ZMod 1009)*9^4=775 by decide]
    · change (0:ZMod 1009)*9^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*9^5=0 by decide]
    · change (0:ZMod 1009)*9^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*9^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (15:Fin 108)∉({22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (22:Fin 108)∉({37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (37:Fin 108)∉({43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (43:Fin 108)∉({57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (57:Fin 108)∉({62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (62:Fin 108)∉({75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (75:Fin 108)∉({79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (79:Fin 108)∉({91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (91:Fin 108)∉({94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (94:Fin 108)∉({105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (105:Fin 108)∉({107}:Finset (Fin 108))),
    Finset.sum_singleton]
    rw [show termVec5 a b 15=(4:ZMod 1009)*a^10*b^2 from rfl,
      show termVec5 a b 22=(502:ZMod 1009)*a^12*b^0 from rfl,
      show termVec5 a b 37=(88:ZMod 1009)*a^8*b^4 from rfl,
      show termVec5 a b 43=(427:ZMod 1009)*a^10*b^2 from rfl,
      show termVec5 a b 57=(733:ZMod 1009)*a^6*b^6 from rfl,
      show termVec5 a b 62=(643:ZMod 1009)*a^8*b^4 from rfl,
      show termVec5 a b 75=(1002:ZMod 1009)*a^4*b^8 from rfl,
      show termVec5 a b 79=(629:ZMod 1009)*a^6*b^6 from rfl,
      show termVec5 a b 91=(508:ZMod 1009)*a^2*b^10 from rfl,
      show termVec5 a b 94=(775:ZMod 1009)*a^4*b^8 from rfl,
      show termVec5 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec5 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly5
    ring

def termVec6 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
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
      (if i.val < 11 then
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (if i.val < 15 then
      (0:ZMod 1009)
    else
      (464:ZMod 1009)*a^10*b^2))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (507:ZMod 1009)*a^12*b^0))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (13:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (574:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (731:ZMod 1009)*a^6*b^6
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (797:ZMod 1009)*a^8*b^4))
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
      (0:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (0:ZMod 1009)
    else
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 73 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (if i.val < 76 then
      (758:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 80 then
      (864:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 85 then
      (0:ZMod 1009)
    else
      (if i.val < 86 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (if i.val < 89 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (580:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (450:ZMod 1009)*a^4*b^8
    else
      (if i.val < 96 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      (0:ZMod 1009)
    else
      (if i.val < 103 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly6 (a b : ZMod 1009) : ZMod 1009 :=
  464*a^10*b^2+507*a^12*b^0+13*a^8*b^4+574*a^10*b^2+731*a^6*b^6+797*a^8*b^4+758*a^4*b^8+864*a^6*b^6+580*a^2*b^10+450*a^4*b^8
theorem value6_formula (a b : ZMod 1009) : system.value kernel6 a b=poly6 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel6 (-10) 2 a b=poly6 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec6 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (464:ZMod 1009)*9^0*a^10*b^2=(464:ZMod 1009)*a^10*b^2
      rw [show (464:ZMod 1009)*9^0=464 by decide]
    · change (507:ZMod 1009)*9^0*a^12*b^0=(507:ZMod 1009)*a^12*b^0
      rw [show (507:ZMod 1009)*9^0=507 by decide]
    · change (562:ZMod 1009)*9^1*a^8*b^4=(13:ZMod 1009)*a^8*b^4
      rw [show (562:ZMod 1009)*9^1=13 by decide]
    · change (288:ZMod 1009)*9^1*a^10*b^2=(574:ZMod 1009)*a^10*b^2
      rw [show (288:ZMod 1009)*9^1=574 by decide]
    · change (881:ZMod 1009)*9^2*a^6*b^6=(731:ZMod 1009)*a^6*b^6
      rw [show (881:ZMod 1009)*9^2=731 by decide]
    · change (396:ZMod 1009)*9^2*a^8*b^4=(797:ZMod 1009)*a^8*b^4
      rw [show (396:ZMod 1009)*9^2=797 by decide]
    · change (509:ZMod 1009)*9^3*a^4*b^8=(758:ZMod 1009)*a^4*b^8
      rw [show (509:ZMod 1009)*9^3=758 by decide]
    · change (487:ZMod 1009)*9^3*a^6*b^6=(864:ZMod 1009)*a^6*b^6
      rw [show (487:ZMod 1009)*9^3=864 by decide]
    · change (232:ZMod 1009)*9^4*a^2*b^10=(580:ZMod 1009)*a^2*b^10
      rw [show (232:ZMod 1009)*9^4=580 by decide]
    · change (180:ZMod 1009)*9^4*a^4*b^8=(450:ZMod 1009)*a^4*b^8
      rw [show (180:ZMod 1009)*9^4=450 by decide]
    · change (0:ZMod 1009)*9^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*9^5=0 by decide]
    · change (0:ZMod 1009)*9^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*9^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (15:Fin 108)∉({22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (22:Fin 108)∉({37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (37:Fin 108)∉({43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (43:Fin 108)∉({57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (57:Fin 108)∉({62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (62:Fin 108)∉({75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (75:Fin 108)∉({79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (79:Fin 108)∉({91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (91:Fin 108)∉({94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (94:Fin 108)∉({105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (105:Fin 108)∉({107}:Finset (Fin 108))),
    Finset.sum_singleton]
    rw [show termVec6 a b 15=(464:ZMod 1009)*a^10*b^2 from rfl,
      show termVec6 a b 22=(507:ZMod 1009)*a^12*b^0 from rfl,
      show termVec6 a b 37=(13:ZMod 1009)*a^8*b^4 from rfl,
      show termVec6 a b 43=(574:ZMod 1009)*a^10*b^2 from rfl,
      show termVec6 a b 57=(731:ZMod 1009)*a^6*b^6 from rfl,
      show termVec6 a b 62=(797:ZMod 1009)*a^8*b^4 from rfl,
      show termVec6 a b 75=(758:ZMod 1009)*a^4*b^8 from rfl,
      show termVec6 a b 79=(864:ZMod 1009)*a^6*b^6 from rfl,
      show termVec6 a b 91=(580:ZMod 1009)*a^2*b^10 from rfl,
      show termVec6 a b 94=(450:ZMod 1009)*a^4*b^8 from rfl,
      show termVec6 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec6 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly6
    ring

def termVec7 (a b : ZMod 1009) : Fin 108 → ZMod 1009 := fun i =>
  (if i.val < 54 then
      (if i.val < 27 then
      (if i.val < 13 then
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
      (if i.val < 11 then
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 20 then
      (if i.val < 16 then
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (if i.val < 15 then
      (0:ZMod 1009)
    else
      (708:ZMod 1009)*a^10*b^2))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 23 then
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (if i.val < 22 then
      (0:ZMod 1009)
    else
      (930:ZMod 1009)*a^12*b^0))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 40 then
      (if i.val < 33 then
      (if i.val < 30 then
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 36 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (592:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 39 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 47 then
      (if i.val < 43 then
      (if i.val < 41 then
      (0:ZMod 1009)
    else
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (158:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009))
    else
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 50 then
      (if i.val < 48 then
      (0:ZMod 1009)
    else
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 52 then
      (if i.val < 51 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))))
    else
      (if i.val < 81 then
      (if i.val < 67 then
      (if i.val < 60 then
      (if i.val < 57 then
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (if i.val < 56 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (234:ZMod 1009)*a^6*b^6
    else
      (if i.val < 59 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 63 then
      (if i.val < 61 then
      (0:ZMod 1009)
    else
      (if i.val < 62 then
      (0:ZMod 1009)
    else
      (763:ZMod 1009)*a^8*b^4))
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
      (0:ZMod 1009)))))
    else
      (if i.val < 74 then
      (if i.val < 70 then
      (if i.val < 68 then
      (0:ZMod 1009)
    else
      (if i.val < 69 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 72 then
      (if i.val < 71 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 73 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 77 then
      (if i.val < 75 then
      (0:ZMod 1009)
    else
      (if i.val < 76 then
      (989:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 79 then
      (if i.val < 78 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 80 then
      (168:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009))))))
    else
      (if i.val < 94 then
      (if i.val < 87 then
      (if i.val < 84 then
      (if i.val < 82 then
      (0:ZMod 1009)
    else
      (if i.val < 83 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 85 then
      (0:ZMod 1009)
    else
      (if i.val < 86 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 90 then
      (if i.val < 88 then
      (0:ZMod 1009)
    else
      (if i.val < 89 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 92 then
      (if i.val < 91 then
      (0:ZMod 1009)
    else
      (124:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 93 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 101 then
      (if i.val < 97 then
      (if i.val < 95 then
      (468:ZMod 1009)*a^4*b^8
    else
      (if i.val < 96 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 99 then
      (if i.val < 98 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 100 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 104 then
      (if i.val < 102 then
      (0:ZMod 1009)
    else
      (if i.val < 103 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 106 then
      (if i.val < 105 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 107 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly7 (a b : ZMod 1009) : ZMod 1009 :=
  708*a^10*b^2+930*a^12*b^0+592*a^8*b^4+158*a^10*b^2+234*a^6*b^6+763*a^8*b^4+989*a^4*b^8+168*a^6*b^6+124*a^2*b^10+468*a^4*b^8
theorem value7_formula (a b : ZMod 1009) : system.value kernel7 a b=poly7 a b := by
  change homogeneousTopLinear topColumns 3 9
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel7 (-10) 2 a b=poly7 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({15,22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108)), termVec7 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (708:ZMod 1009)*9^0*a^10*b^2=(708:ZMod 1009)*a^10*b^2
      rw [show (708:ZMod 1009)*9^0=708 by decide]
    · change (930:ZMod 1009)*9^0*a^12*b^0=(930:ZMod 1009)*a^12*b^0
      rw [show (930:ZMod 1009)*9^0=930 by decide]
    · change (290:ZMod 1009)*9^1*a^8*b^4=(592:ZMod 1009)*a^8*b^4
      rw [show (290:ZMod 1009)*9^1=592 by decide]
    · change (466:ZMod 1009)*9^1*a^10*b^2=(158:ZMod 1009)*a^10*b^2
      rw [show (466:ZMod 1009)*9^1=158 by decide]
    · change (115:ZMod 1009)*9^2*a^6*b^6=(234:ZMod 1009)*a^6*b^6
      rw [show (115:ZMod 1009)*9^2=234 by decide]
    · change (707:ZMod 1009)*9^2*a^8*b^4=(763:ZMod 1009)*a^8*b^4
      rw [show (707:ZMod 1009)*9^2=763 by decide]
    · change (937:ZMod 1009)*9^3*a^4*b^8=(989:ZMod 1009)*a^4*b^8
      rw [show (937:ZMod 1009)*9^3=989 by decide]
    · change (403:ZMod 1009)*9^3*a^6*b^6=(168:ZMod 1009)*a^6*b^6
      rw [show (403:ZMod 1009)*9^3=168 by decide]
    · change (655:ZMod 1009)*9^4*a^2*b^10=(124:ZMod 1009)*a^2*b^10
      rw [show (655:ZMod 1009)*9^4=124 by decide]
    · change (389:ZMod 1009)*9^4*a^4*b^8=(468:ZMod 1009)*a^4*b^8
      rw [show (389:ZMod 1009)*9^4=468 by decide]
    · change (0:ZMod 1009)*9^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*9^5=0 by decide]
    · change (0:ZMod 1009)*9^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*9^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (15:Fin 108)∉({22,37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (22:Fin 108)∉({37,43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (37:Fin 108)∉({43,57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (43:Fin 108)∉({57,62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (57:Fin 108)∉({62,75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (62:Fin 108)∉({75,79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (75:Fin 108)∉({79,91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (79:Fin 108)∉({91,94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (91:Fin 108)∉({94,105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (94:Fin 108)∉({105,107}:Finset (Fin 108))),
    Finset.sum_insert (by decide : (105:Fin 108)∉({107}:Finset (Fin 108))),
    Finset.sum_singleton]
    rw [show termVec7 a b 15=(708:ZMod 1009)*a^10*b^2 from rfl,
      show termVec7 a b 22=(930:ZMod 1009)*a^12*b^0 from rfl,
      show termVec7 a b 37=(592:ZMod 1009)*a^8*b^4 from rfl,
      show termVec7 a b 43=(158:ZMod 1009)*a^10*b^2 from rfl,
      show termVec7 a b 57=(234:ZMod 1009)*a^6*b^6 from rfl,
      show termVec7 a b 62=(763:ZMod 1009)*a^8*b^4 from rfl,
      show termVec7 a b 75=(989:ZMod 1009)*a^4*b^8 from rfl,
      show termVec7 a b 79=(168:ZMod 1009)*a^6*b^6 from rfl,
      show termVec7 a b 91=(124:ZMod 1009)*a^2*b^10 from rfl,
      show termVec7 a b 94=(468:ZMod 1009)*a^4*b^8 from rfl,
      show termVec7 a b 105=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec7 a b 107=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly7
    ring
end
end Conjectures.Erdos.P931.IntegerK21L3D9
