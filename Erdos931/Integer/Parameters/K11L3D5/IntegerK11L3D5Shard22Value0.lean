module
public import Erdos931.Integer.Parameters.K11L3D5.IntegerK11L3D5Shard21System

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK11L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 54 → ZMod 1009 := fun i =>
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
      (874:ZMod 1009)*a^10*b^2
    else
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (605:ZMod 1009)*a^12*b^0))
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
      (454:ZMod 1009)*a^8*b^4))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (988:ZMod 1009)*a^10*b^2)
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
      (0:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (411:ZMod 1009)*a^6*b^6)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (573:ZMod 1009)*a^8*b^4)))))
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
      (964:ZMod 1009)*a^4*b^8
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (445:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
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
      (814:ZMod 1009)*a^2*b^10))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (118:ZMod 1009)*a^4*b^8)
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
      (34:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^2*b^10))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  874*a^10*b^2+605*a^12*b^0+454*a^8*b^4+988*a^10*b^2+411*a^6*b^6+573*a^8*b^4+964*a^4*b^8+445*a^6*b^6+814*a^2*b^10+118*a^4*b^8+34*a^0*b^12
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({6,8,15,17,24,26,33,35,42,44,51,53}:Finset (Fin 54)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (874:ZMod 1009)*5^0*a^10*b^2=(874:ZMod 1009)*a^10*b^2
      rw [show (874:ZMod 1009)*5^0=874 by decide]
    · change (605:ZMod 1009)*5^0*a^12*b^0=(605:ZMod 1009)*a^12*b^0
      rw [show (605:ZMod 1009)*5^0=605 by decide]
    · change (898:ZMod 1009)*5^1*a^8*b^4=(454:ZMod 1009)*a^8*b^4
      rw [show (898:ZMod 1009)*5^1=454 by decide]
    · change (803:ZMod 1009)*5^1*a^10*b^2=(988:ZMod 1009)*a^10*b^2
      rw [show (803:ZMod 1009)*5^1=988 by decide]
    · change (864:ZMod 1009)*5^2*a^6*b^6=(411:ZMod 1009)*a^6*b^6
      rw [show (864:ZMod 1009)*5^2=411 by decide]
    · change (144:ZMod 1009)*5^2*a^8*b^4=(573:ZMod 1009)*a^8*b^4
      rw [show (144:ZMod 1009)*5^2=573 by decide]
    · change (40:ZMod 1009)*5^3*a^4*b^8=(964:ZMod 1009)*a^4*b^8
      rw [show (40:ZMod 1009)*5^3=964 by decide]
    · change (165:ZMod 1009)*5^3*a^6*b^6=(445:ZMod 1009)*a^6*b^6
      rw [show (165:ZMod 1009)*5^3=445 by decide]
    · change (371:ZMod 1009)*5^4*a^2*b^10=(814:ZMod 1009)*a^2*b^10
      rw [show (371:ZMod 1009)*5^4=814 by decide]
    · change (562:ZMod 1009)*5^4*a^4*b^8=(118:ZMod 1009)*a^4*b^8
      rw [show (562:ZMod 1009)*5^4=118 by decide]
    · change (371:ZMod 1009)*5^5*a^0*b^12=(34:ZMod 1009)*a^0*b^12
      rw [show (371:ZMod 1009)*5^5=34 by decide]
    · change (0:ZMod 1009)*5^5*a^2*b^10=(0:ZMod 1009)*a^2*b^10
      rw [show (0:ZMod 1009)*5^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (6:Fin 54)∉({8,15,17,24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (8:Fin 54)∉({15,17,24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (15:Fin 54)∉({17,24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (17:Fin 54)∉({24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (24:Fin 54)∉({26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (26:Fin 54)∉({33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (33:Fin 54)∉({35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (35:Fin 54)∉({42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (42:Fin 54)∉({44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (44:Fin 54)∉({51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (51:Fin 54)∉({53}:Finset (Fin 54))),
    Finset.sum_singleton]
    rw [show termVec0 a b 6=(874:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 8=(605:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 15=(454:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 17=(988:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 24=(411:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 26=(573:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 33=(964:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 35=(445:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 42=(814:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 44=(118:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 51=(34:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 53=(0:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

def termVec1 (a b : ZMod 1009) : Fin 54 → ZMod 1009 := fun i =>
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
      (974:ZMod 1009)*a^10*b^2
    else
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (43:ZMod 1009)*a^12*b^0))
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
      (360:ZMod 1009)*a^8*b^4))
    else
      (if i.val < 18 then
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (126:ZMod 1009)*a^10*b^2)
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
      (0:ZMod 1009)))
    else
      (if i.val < 25 then
      (if i.val < 24 then
      (0:ZMod 1009)
    else
      (850:ZMod 1009)*a^6*b^6)
    else
      (if i.val < 26 then
      (0:ZMod 1009)
    else
      (307:ZMod 1009)*a^8*b^4)))))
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
      (384:ZMod 1009)*a^4*b^8
    else
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (182:ZMod 1009)*a^6*b^6))
    else
      (if i.val < 38 then
      (if i.val < 37 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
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
      (841:ZMod 1009)*a^2*b^10))
    else
      (if i.val < 45 then
      (if i.val < 44 then
      (0:ZMod 1009)
    else
      (602:ZMod 1009)*a^4*b^8)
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
      (467:ZMod 1009)*a^0*b^12)
    else
      (if i.val < 53 then
      (0:ZMod 1009)
    else
      (98:ZMod 1009)*a^2*b^10))))))
def poly1 (a b : ZMod 1009) : ZMod 1009 :=
  974*a^10*b^2+43*a^12*b^0+360*a^8*b^4+126*a^10*b^2+850*a^6*b^6+307*a^8*b^4+384*a^4*b^8+182*a^6*b^6+841*a^2*b^10+602*a^4*b^8+467*a^0*b^12+98*a^2*b^10
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b=poly1 a b := by
  change homogeneousTopLinear topColumns 3 5
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel1 (-10) 2 a b=poly1 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({6,8,15,17,24,26,33,35,42,44,51,53}:Finset (Fin 54)), termVec1 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (974:ZMod 1009)*5^0*a^10*b^2=(974:ZMod 1009)*a^10*b^2
      rw [show (974:ZMod 1009)*5^0=974 by decide]
    · change (43:ZMod 1009)*5^0*a^12*b^0=(43:ZMod 1009)*a^12*b^0
      rw [show (43:ZMod 1009)*5^0=43 by decide]
    · change (72:ZMod 1009)*5^1*a^8*b^4=(360:ZMod 1009)*a^8*b^4
      rw [show (72:ZMod 1009)*5^1=360 by decide]
    · change (227:ZMod 1009)*5^1*a^10*b^2=(126:ZMod 1009)*a^10*b^2
      rw [show (227:ZMod 1009)*5^1=126 by decide]
    · change (34:ZMod 1009)*5^2*a^6*b^6=(850:ZMod 1009)*a^6*b^6
      rw [show (34:ZMod 1009)*5^2=850 by decide]
    · change (93:ZMod 1009)*5^2*a^8*b^4=(307:ZMod 1009)*a^8*b^4
      rw [show (93:ZMod 1009)*5^2=307 by decide]
    · change (1004:ZMod 1009)*5^3*a^4*b^8=(384:ZMod 1009)*a^4*b^8
      rw [show (1004:ZMod 1009)*5^3=384 by decide]
    · change (623:ZMod 1009)*5^3*a^6*b^6=(182:ZMod 1009)*a^6*b^6
      rw [show (623:ZMod 1009)*5^3=182 by decide]
    · change (568:ZMod 1009)*5^4*a^2*b^10=(841:ZMod 1009)*a^2*b^10
      rw [show (568:ZMod 1009)*5^4=841 by decide]
    · change (319:ZMod 1009)*5^4*a^4*b^8=(602:ZMod 1009)*a^4*b^8
      rw [show (319:ZMod 1009)*5^4=602 by decide]
    · change (674:ZMod 1009)*5^5*a^0*b^12=(467:ZMod 1009)*a^0*b^12
      rw [show (674:ZMod 1009)*5^5=467 by decide]
    · change (1:ZMod 1009)*5^5*a^2*b^10=(98:ZMod 1009)*a^2*b^10
      rw [show (1:ZMod 1009)*5^5=98 by decide]
  · rw [Finset.sum_insert (by decide : (6:Fin 54)∉({8,15,17,24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (8:Fin 54)∉({15,17,24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (15:Fin 54)∉({17,24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (17:Fin 54)∉({24,26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (24:Fin 54)∉({26,33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (26:Fin 54)∉({33,35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (33:Fin 54)∉({35,42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (35:Fin 54)∉({42,44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (42:Fin 54)∉({44,51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (44:Fin 54)∉({51,53}:Finset (Fin 54))),
    Finset.sum_insert (by decide : (51:Fin 54)∉({53}:Finset (Fin 54))),
    Finset.sum_singleton]
    rw [show termVec1 a b 6=(974:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 8=(43:ZMod 1009)*a^12*b^0 from rfl,
      show termVec1 a b 15=(360:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 17=(126:ZMod 1009)*a^10*b^2 from rfl,
      show termVec1 a b 24=(850:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 26=(307:ZMod 1009)*a^8*b^4 from rfl,
      show termVec1 a b 33=(384:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 35=(182:ZMod 1009)*a^6*b^6 from rfl,
      show termVec1 a b 42=(841:ZMod 1009)*a^2*b^10 from rfl,
      show termVec1 a b 44=(602:ZMod 1009)*a^4*b^8 from rfl,
      show termVec1 a b 51=(467:ZMod 1009)*a^0*b^12 from rfl,
      show termVec1 a b 53=(98:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly1
    ring
end
end Conjectures.Erdos.P931.IntegerK11L3D5
