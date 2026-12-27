module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard26Value0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec4 (a b : ZMod 1009) : Fin 60 → ZMod 1009 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (553:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (693:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 21 then
      (45:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (400:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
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
      (0:ZMod 1009))))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (62:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (771:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (22:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (346:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (493:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (6:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 59 then
      (98:ZMod 1009)*a^0*b^12
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly4 (a b : ZMod 1009) : ZMod 1009 :=
  553*a^10*b^2+693*a^12*b^0+45*a^8*b^4+400*a^10*b^2+62*a^6*b^6+771*a^8*b^4+22*a^4*b^8+346*a^6*b^6+493*a^2*b^10+6*a^4*b^8+98*a^0*b^12
theorem value4_formula (a b : ZMod 1009) : system.value kernel4 a b=poly4 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel4 (-10) 2 a b=poly4 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({8,12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60)), termVec4 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (553:ZMod 1009)*5^0*a^10*b^2=(553:ZMod 1009)*a^10*b^2
      rw [show (553:ZMod 1009)*5^0=553 by decide]
    · change (693:ZMod 1009)*5^0*a^12*b^0=(693:ZMod 1009)*a^12*b^0
      rw [show (693:ZMod 1009)*5^0=693 by decide]
    · change (9:ZMod 1009)*5^1*a^8*b^4=(45:ZMod 1009)*a^8*b^4
      rw [show (9:ZMod 1009)*5^1=45 by decide]
    · change (80:ZMod 1009)*5^1*a^10*b^2=(400:ZMod 1009)*a^10*b^2
      rw [show (80:ZMod 1009)*5^1=400 by decide]
    · change (285:ZMod 1009)*5^2*a^6*b^6=(62:ZMod 1009)*a^6*b^6
      rw [show (285:ZMod 1009)*5^2=62 by decide]
    · change (273:ZMod 1009)*5^2*a^8*b^4=(771:ZMod 1009)*a^8*b^4
      rw [show (273:ZMod 1009)*5^2=771 by decide]
    · change (541:ZMod 1009)*5^3*a^4*b^8=(22:ZMod 1009)*a^4*b^8
      rw [show (541:ZMod 1009)*5^3=22 by decide]
    · change (253:ZMod 1009)*5^3*a^6*b^6=(346:ZMod 1009)*a^6*b^6
      rw [show (253:ZMod 1009)*5^3=346 by decide]
    · change (159:ZMod 1009)*5^4*a^2*b^10=(493:ZMod 1009)*a^2*b^10
      rw [show (159:ZMod 1009)*5^4=493 by decide]
    · change (268:ZMod 1009)*5^4*a^4*b^8=(6:ZMod 1009)*a^4*b^8
      rw [show (268:ZMod 1009)*5^4=6 by decide]
    · change (1:ZMod 1009)*5^5*a^0*b^12=(98:ZMod 1009)*a^0*b^12
      rw [show (1:ZMod 1009)*5^5=98 by decide]
    · change (0:ZMod 1009)*5^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (8:Fin 60)∉({12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (12:Fin 60)∉({20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (20:Fin 60)∉({23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (31:Fin 60)∉({34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (34:Fin 60)∉({41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (41:Fin 60)∉({43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (43:Fin 60)∉({50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (50:Fin 60)∉({52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (52:Fin 60)∉({58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (58:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec4 a b 8=(553:ZMod 1009)*a^10*b^2 from rfl,
      show termVec4 a b 12=(693:ZMod 1009)*a^12*b^0 from rfl,
      show termVec4 a b 20=(45:ZMod 1009)*a^8*b^4 from rfl,
      show termVec4 a b 23=(400:ZMod 1009)*a^10*b^2 from rfl,
      show termVec4 a b 31=(62:ZMod 1009)*a^6*b^6 from rfl,
      show termVec4 a b 34=(771:ZMod 1009)*a^8*b^4 from rfl,
      show termVec4 a b 41=(22:ZMod 1009)*a^4*b^8 from rfl,
      show termVec4 a b 43=(346:ZMod 1009)*a^6*b^6 from rfl,
      show termVec4 a b 50=(493:ZMod 1009)*a^2*b^10 from rfl,
      show termVec4 a b 52=(6:ZMod 1009)*a^4*b^8 from rfl,
      show termVec4 a b 58=(98:ZMod 1009)*a^0*b^12 from rfl,
      show termVec4 a b 59=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly4
    ring

def termVec5 (a b : ZMod 1009) : Fin 60 → ZMod 1009 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (783:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 10 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (682:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 14 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 21 then
      (280:ZMod 1009)*a^8*b^4
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (437:ZMod 1009)*a^10*b^2)
    else
      (if i.val < 25 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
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
      (0:ZMod 1009))))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (if i.val < 32 then
      (538:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      (0:ZMod 1009)
    else
      (526:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      (961:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 44 then
      (734:ZMod 1009)*a^6*b^6
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      (0:ZMod 1009)
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 51 then
      (518:ZMod 1009)*a^2*b^10
    else
      (0:ZMod 1009))))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      (279:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 55 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 59 then
      (0:ZMod 1009)*a^0*b^12
    else
      (98:ZMod 1009)*a^2*b^10))))))
def poly5 (a b : ZMod 1009) : ZMod 1009 :=
  783*a^10*b^2+682*a^12*b^0+280*a^8*b^4+437*a^10*b^2+538*a^6*b^6+526*a^8*b^4+961*a^4*b^8+734*a^6*b^6+518*a^2*b^10+279*a^4*b^8+98*a^2*b^10
theorem value5_formula (a b : ZMod 1009) : system.value kernel5 a b=poly5 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel5 (-10) 2 a b=poly5 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({8,12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60)), termVec5 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (783:ZMod 1009)*5^0*a^10*b^2=(783:ZMod 1009)*a^10*b^2
      rw [show (783:ZMod 1009)*5^0=783 by decide]
    · change (682:ZMod 1009)*5^0*a^12*b^0=(682:ZMod 1009)*a^12*b^0
      rw [show (682:ZMod 1009)*5^0=682 by decide]
    · change (56:ZMod 1009)*5^1*a^8*b^4=(280:ZMod 1009)*a^8*b^4
      rw [show (56:ZMod 1009)*5^1=280 by decide]
    · change (491:ZMod 1009)*5^1*a^10*b^2=(437:ZMod 1009)*a^10*b^2
      rw [show (491:ZMod 1009)*5^1=437 by decide]
    · change (748:ZMod 1009)*5^2*a^6*b^6=(538:ZMod 1009)*a^6*b^6
      rw [show (748:ZMod 1009)*5^2=538 by decide]
    · change (465:ZMod 1009)*5^2*a^8*b^4=(526:ZMod 1009)*a^8*b^4
      rw [show (465:ZMod 1009)*5^2=526 by decide]
    · change (379:ZMod 1009)*5^3*a^4*b^8=(961:ZMod 1009)*a^4*b^8
      rw [show (379:ZMod 1009)*5^3=961 by decide]
    · change (805:ZMod 1009)*5^3*a^6*b^6=(734:ZMod 1009)*a^6*b^6
      rw [show (805:ZMod 1009)*5^3=734 by decide]
    · change (603:ZMod 1009)*5^4*a^2*b^10=(518:ZMod 1009)*a^2*b^10
      rw [show (603:ZMod 1009)*5^4=518 by decide]
    · change (354:ZMod 1009)*5^4*a^4*b^8=(279:ZMod 1009)*a^4*b^8
      rw [show (354:ZMod 1009)*5^4=279 by decide]
    · change (0:ZMod 1009)*5^5*a^0*b^12=(0:ZMod 1009)*a^0*b^12
      rw [show (0:ZMod 1009)*5^5=0 by decide]
    · change (1:ZMod 1009)*5^5*a^2*b^10=(98:ZMod 1009)*a^2*b^10
      rw [show (1:ZMod 1009)*5^5=98 by decide]
  · rw [Finset.sum_insert (by decide : (8:Fin 60)∉({12,20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (12:Fin 60)∉({20,23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (20:Fin 60)∉({23,31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (23:Fin 60)∉({31,34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (31:Fin 60)∉({34,41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (34:Fin 60)∉({41,43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (41:Fin 60)∉({43,50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (43:Fin 60)∉({50,52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (50:Fin 60)∉({52,58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (52:Fin 60)∉({58,59}:Finset (Fin 60))),
    Finset.sum_insert (by decide : (58:Fin 60)∉({59}:Finset (Fin 60))),
    Finset.sum_singleton]
    rw [show termVec5 a b 8=(783:ZMod 1009)*a^10*b^2 from rfl,
      show termVec5 a b 12=(682:ZMod 1009)*a^12*b^0 from rfl,
      show termVec5 a b 20=(280:ZMod 1009)*a^8*b^4 from rfl,
      show termVec5 a b 23=(437:ZMod 1009)*a^10*b^2 from rfl,
      show termVec5 a b 31=(538:ZMod 1009)*a^6*b^6 from rfl,
      show termVec5 a b 34=(526:ZMod 1009)*a^8*b^4 from rfl,
      show termVec5 a b 41=(961:ZMod 1009)*a^4*b^8 from rfl,
      show termVec5 a b 43=(734:ZMod 1009)*a^6*b^6 from rfl,
      show termVec5 a b 50=(518:ZMod 1009)*a^2*b^10 from rfl,
      show termVec5 a b 52=(279:ZMod 1009)*a^4*b^8 from rfl,
      show termVec5 a b 58=(0:ZMod 1009)*a^0*b^12 from rfl,
      show termVec5 a b 59=(98:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly5
    ring
end
end Conjectures.Erdos.P931.IntegerK12L3D5
