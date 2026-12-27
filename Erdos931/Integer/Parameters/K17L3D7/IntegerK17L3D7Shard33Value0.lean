module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard32System

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK17L3D7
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
      (0:ZMod 1009))
    else
      (if i.val < 13 then
      (524:ZMod 1009)*a^10*b^2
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
      (147:ZMod 1009)*a^12*b^0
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
      (539:ZMod 1009)*a^8*b^4))))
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
      (541:ZMod 1009)*a^10*b^2)))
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
      (408:ZMod 1009)*a^6*b^6)))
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
      (830:ZMod 1009)*a^8*b^4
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
      (976:ZMod 1009)*a^4*b^8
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
      (916:ZMod 1009)*a^6*b^6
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
      (938:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (101:ZMod 1009)*a^4*b^8)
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
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  524*a^10*b^2+147*a^12*b^0+539*a^8*b^4+541*a^10*b^2+408*a^6*b^6+830*a^8*b^4+976*a^4*b^8+916*a^6*b^6+938*a^2*b^10+101*a^4*b^8
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({12,18,30,35,46,50,60,63,72,74,82,83}:Finset (Fin 84)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (524:ZMod 1009)*7^0*a^10*b^2=(524:ZMod 1009)*a^10*b^2
      rw [show (524:ZMod 1009)*7^0=524 by decide]
    · change (147:ZMod 1009)*7^0*a^12*b^0=(147:ZMod 1009)*a^12*b^0
      rw [show (147:ZMod 1009)*7^0=147 by decide]
    · change (77:ZMod 1009)*7^1*a^8*b^4=(539:ZMod 1009)*a^8*b^4
      rw [show (77:ZMod 1009)*7^1=539 by decide]
    · change (798:ZMod 1009)*7^1*a^10*b^2=(541:ZMod 1009)*a^10*b^2
      rw [show (798:ZMod 1009)*7^1=541 by decide]
    · change (832:ZMod 1009)*7^2*a^6*b^6=(408:ZMod 1009)*a^6*b^6
      rw [show (832:ZMod 1009)*7^2=408 by decide]
    · change (367:ZMod 1009)*7^2*a^8*b^4=(830:ZMod 1009)*a^8*b^4
      rw [show (367:ZMod 1009)*7^2=830 by decide]
    · change (550:ZMod 1009)*7^3*a^4*b^8=(976:ZMod 1009)*a^4*b^8
      rw [show (550:ZMod 1009)*7^3=976 by decide]
    · change (541:ZMod 1009)*7^3*a^6*b^6=(916:ZMod 1009)*a^6*b^6
      rw [show (541:ZMod 1009)*7^3=916 by decide]
    · change (121:ZMod 1009)*7^4*a^2*b^10=(938:ZMod 1009)*a^2*b^10
      rw [show (121:ZMod 1009)*7^4=938 by decide]
    · change (240:ZMod 1009)*7^4*a^4*b^8=(101:ZMod 1009)*a^4*b^8
      rw [show (240:ZMod 1009)*7^4=101 by decide]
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
    rw [show termVec1 a b 12=(524:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 18=(147:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 30=(539:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 35=(541:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 46=(408:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 50=(830:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 60=(976:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 63=(916:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 72=(938:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 74=(101:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 82=(0:ZMod 1009)*a^0*b^12 from rfl,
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
      (0:ZMod 1009))
    else
      (if i.val < 13 then
      (320:ZMod 1009)*a^10*b^2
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
      (231:ZMod 1009)*a^12*b^0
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
      (295:ZMod 1009)*a^8*b^4))))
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
      (839:ZMod 1009)*a^10*b^2)))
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
      (111:ZMod 1009)*a^6*b^6)))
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
      (174:ZMod 1009)*a^8*b^4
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
      (967:ZMod 1009)*a^4*b^8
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
      (140:ZMod 1009)*a^6*b^6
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
      (783:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (916:ZMod 1009)*a^4*b^8)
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
def poly2 (a b : ZMod 1009) : ZMod 1009 :=
  320*a^10*b^2+231*a^12*b^0+295*a^8*b^4+839*a^10*b^2+111*a^6*b^6+174*a^8*b^4+967*a^4*b^8+140*a^6*b^6+783*a^2*b^10+916*a^4*b^8
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b=poly2 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel2 (-10) 2 a b=poly2 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({12,18,30,35,46,50,60,63,72,74,82,83}:Finset (Fin 84)), termVec2 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (320:ZMod 1009)*7^0*a^10*b^2=(320:ZMod 1009)*a^10*b^2
      rw [show (320:ZMod 1009)*7^0=320 by decide]
    · change (231:ZMod 1009)*7^0*a^12*b^0=(231:ZMod 1009)*a^12*b^0
      rw [show (231:ZMod 1009)*7^0=231 by decide]
    · change (907:ZMod 1009)*7^1*a^8*b^4=(295:ZMod 1009)*a^8*b^4
      rw [show (907:ZMod 1009)*7^1=295 by decide]
    · change (264:ZMod 1009)*7^1*a^10*b^2=(839:ZMod 1009)*a^10*b^2
      rw [show (264:ZMod 1009)*7^1=839 by decide]
    · change (167:ZMod 1009)*7^2*a^6*b^6=(111:ZMod 1009)*a^6*b^6
      rw [show (167:ZMod 1009)*7^2=111 by decide]
    · change (889:ZMod 1009)*7^2*a^8*b^4=(174:ZMod 1009)*a^8*b^4
      rw [show (889:ZMod 1009)*7^2=174 by decide]
    · change (700:ZMod 1009)*7^3*a^4*b^8=(967:ZMod 1009)*a^4*b^8
      rw [show (700:ZMod 1009)*7^3=967 by decide]
    · change (21:ZMod 1009)*7^3*a^6*b^6=(140:ZMod 1009)*a^6*b^6
      rw [show (21:ZMod 1009)*7^3=140 by decide]
    · change (442:ZMod 1009)*7^4*a^2*b^10=(783:ZMod 1009)*a^2*b^10
      rw [show (442:ZMod 1009)*7^4=783 by decide]
    · change (798:ZMod 1009)*7^4*a^4*b^8=(916:ZMod 1009)*a^4*b^8
      rw [show (798:ZMod 1009)*7^4=916 by decide]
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
    rw [show termVec2 a b 12=(320:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 18=(231:ZMod 1009)*a^12*b^0 from rfl,
      show termVec2 a b 30=(295:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 35=(839:ZMod 1009)*a^10*b^2 from rfl,
      show termVec2 a b 46=(111:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 50=(174:ZMod 1009)*a^8*b^4 from rfl,
      show termVec2 a b 60=(967:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 63=(140:ZMod 1009)*a^6*b^6 from rfl,
      show termVec2 a b 72=(783:ZMod 1009)*a^2*b^10 from rfl,
      show termVec2 a b 74=(916:ZMod 1009)*a^4*b^8 from rfl,
      show termVec2 a b 82=(0:ZMod 1009)*a^0*b^12 from rfl,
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
      (0:ZMod 1009))
    else
      (if i.val < 13 then
      (995:ZMod 1009)*a^10*b^2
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
      (120:ZMod 1009)*a^12*b^0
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
      (669:ZMod 1009)*a^8*b^4))))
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
      (328:ZMod 1009)*a^10*b^2)))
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
      (289:ZMod 1009)*a^6*b^6)))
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
      (953:ZMod 1009)*a^8*b^4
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
      (720:ZMod 1009)*a^4*b^8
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
      (751:ZMod 1009)*a^6*b^6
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
      (1000:ZMod 1009)*a^2*b^10))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      (0:ZMod 1009)
    else
      (603:ZMod 1009)*a^4*b^8)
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
      (663:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10)))))))
def poly3 (a b : ZMod 1009) : ZMod 1009 :=
  995*a^10*b^2+120*a^12*b^0+669*a^8*b^4+328*a^10*b^2+289*a^6*b^6+953*a^8*b^4+720*a^4*b^8+751*a^6*b^6+1000*a^2*b^10+603*a^4*b^8+663*a^0*b^12
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b=poly3 a b := by
  change homogeneousTopLinear topColumns 3 7
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel3 (-10) 2 a b=poly3 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({12,18,30,35,46,50,60,63,72,74,82,83}:Finset (Fin 84)), termVec3 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (995:ZMod 1009)*7^0*a^10*b^2=(995:ZMod 1009)*a^10*b^2
      rw [show (995:ZMod 1009)*7^0=995 by decide]
    · change (120:ZMod 1009)*7^0*a^12*b^0=(120:ZMod 1009)*a^12*b^0
      rw [show (120:ZMod 1009)*7^0=120 by decide]
    · change (528:ZMod 1009)*7^1*a^8*b^4=(669:ZMod 1009)*a^8*b^4
      rw [show (528:ZMod 1009)*7^1=669 by decide]
    · change (191:ZMod 1009)*7^1*a^10*b^2=(328:ZMod 1009)*a^10*b^2
      rw [show (191:ZMod 1009)*7^1=328 by decide]
    · change (253:ZMod 1009)*7^2*a^6*b^6=(289:ZMod 1009)*a^6*b^6
      rw [show (253:ZMod 1009)*7^2=289 by decide]
    · change (143:ZMod 1009)*7^2*a^8*b^4=(953:ZMod 1009)*a^8*b^4
      rw [show (143:ZMod 1009)*7^2=953 by decide]
    · change (108:ZMod 1009)*7^3*a^4*b^8=(720:ZMod 1009)*a^4*b^8
      rw [show (108:ZMod 1009)*7^3=720 by decide]
    · change (264:ZMod 1009)*7^3*a^6*b^6=(751:ZMod 1009)*a^6*b^6
      rw [show (264:ZMod 1009)*7^3=751 by decide]
    · change (598:ZMod 1009)*7^4*a^2*b^10=(1000:ZMod 1009)*a^2*b^10
      rw [show (598:ZMod 1009)*7^4=1000 by decide]
    · change (294:ZMod 1009)*7^4*a^4*b^8=(603:ZMod 1009)*a^4*b^8
      rw [show (294:ZMod 1009)*7^4=603 by decide]
    · change (1:ZMod 1009)*7^5*a^0*b^12=(663:ZMod 1009)*a^0*b^12
      rw [show (1:ZMod 1009)*7^5=663 by decide]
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
    rw [show termVec3 a b 12=(995:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 18=(120:ZMod 1009)*a^12*b^0 from rfl,
      show termVec3 a b 30=(669:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 35=(328:ZMod 1009)*a^10*b^2 from rfl,
      show termVec3 a b 46=(289:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 50=(953:ZMod 1009)*a^8*b^4 from rfl,
      show termVec3 a b 60=(720:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 63=(751:ZMod 1009)*a^6*b^6 from rfl,
      show termVec3 a b 72=(1000:ZMod 1009)*a^2*b^10 from rfl,
      show termVec3 a b 74=(603:ZMod 1009)*a^4*b^8 from rfl,
      show termVec3 a b 82=(663:ZMod 1009)*a^0*b^12 from rfl,
      show termVec3 a b 83=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly3
    ring
end
end Conjectures.Erdos.P931.IntegerK17L3D7
