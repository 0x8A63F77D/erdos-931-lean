module
public import Erdos931.Integer.Parameters.K11L3D4.IntegerK11L3D4Shard22System

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

def termVec0 (a b : ZMod 1009) : Fin 55 → ZMod 1009 := fun i =>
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
      (81:ZMod 1009)*a^10*b^4))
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
      (73:ZMod 1009)*a^12*b^2
    else
      (if i.val < 15 then
      (445:ZMod 1009)*a^14*b^0
    else
      (0:ZMod 1009)))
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
      (698:ZMod 1009)*a^8*b^6))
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
      (529:ZMod 1009)*a^10*b^4)))))
    else
      (if i.val < 41 then
      (if i.val < 34 then
      (if i.val < 30 then
      (if i.val < 28 then
      (0:ZMod 1009)
    else
      (if i.val < 29 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 32 then
      (if i.val < 31 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 33 then
      (0:ZMod 1009)
    else
      (931:ZMod 1009)*a^6*b^8)))
    else
      (if i.val < 37 then
      (if i.val < 35 then
      (0:ZMod 1009)
    else
      (if i.val < 36 then
      (0:ZMod 1009)
    else
      (743:ZMod 1009)*a^8*b^6))
    else
      (if i.val < 39 then
      (if i.val < 38 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 40 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))))
    else
      (if i.val < 48 then
      (if i.val < 44 then
      (if i.val < 42 then
      (0:ZMod 1009)
    else
      (if i.val < 43 then
      (21:ZMod 1009)*a^4*b^10
    else
      (0:ZMod 1009)))
    else
      (if i.val < 46 then
      (if i.val < 45 then
      (503:ZMod 1009)*a^6*b^8
    else
      (0:ZMod 1009))
    else
      (if i.val < 47 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 51 then
      (if i.val < 49 then
      (0:ZMod 1009)
    else
      (if i.val < 50 then
      (258:ZMod 1009)*a^2*b^12
    else
      (296:ZMod 1009)*a^4*b^10))
    else
      (if i.val < 53 then
      (if i.val < 52 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 54 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)*a^0*b^14))))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  81*a^10*b^4+73*a^12*b^2+445*a^14*b^0+698*a^8*b^6+529*a^10*b^4+931*a^6*b^8+743*a^8*b^6+21*a^4*b^10+503*a^6*b^8+258*a^2*b^12+296*a^4*b^10
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 4
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 4 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({8,13,14,22,26,33,36,42,44,49,50,54}:Finset (Fin 55)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (81:ZMod 1009)*4^0*a^10*b^4=(81:ZMod 1009)*a^10*b^4
      rw [show (81:ZMod 1009)*4^0=81 by decide]
    · change (73:ZMod 1009)*4^0*a^12*b^2=(73:ZMod 1009)*a^12*b^2
      rw [show (73:ZMod 1009)*4^0=73 by decide]
    · change (445:ZMod 1009)*4^0*a^14*b^0=(445:ZMod 1009)*a^14*b^0
      rw [show (445:ZMod 1009)*4^0=445 by decide]
    · change (679:ZMod 1009)*4^1*a^8*b^6=(698:ZMod 1009)*a^8*b^6
      rw [show (679:ZMod 1009)*4^1=698 by decide]
    · change (889:ZMod 1009)*4^1*a^10*b^4=(529:ZMod 1009)*a^10*b^4
      rw [show (889:ZMod 1009)*4^1=529 by decide]
    · change (878:ZMod 1009)*4^2*a^6*b^8=(931:ZMod 1009)*a^6*b^8
      rw [show (878:ZMod 1009)*4^2=931 by decide]
    · change (614:ZMod 1009)*4^2*a^8*b^6=(743:ZMod 1009)*a^8*b^6
      rw [show (614:ZMod 1009)*4^2=743 by decide]
    · change (426:ZMod 1009)*4^3*a^4*b^10=(21:ZMod 1009)*a^4*b^10
      rw [show (426:ZMod 1009)*4^3=21 by decide]
    · change (402:ZMod 1009)*4^3*a^6*b^8=(503:ZMod 1009)*a^6*b^8
      rw [show (402:ZMod 1009)*4^3=503 by decide]
    · change (876:ZMod 1009)*4^4*a^2*b^12=(258:ZMod 1009)*a^2*b^12
      rw [show (876:ZMod 1009)*4^4=258 by decide]
    · change (348:ZMod 1009)*4^4*a^4*b^10=(296:ZMod 1009)*a^4*b^10
      rw [show (348:ZMod 1009)*4^4=296 by decide]
    · change (0:ZMod 1009)*4^5*a^0*b^14=(0:ZMod 1009)*a^0*b^14
      rw [show (0:ZMod 1009)*4^5=0 by decide]
  · rw [Finset.sum_insert (by decide : (8:Fin 55)∉({13,14,22,26,33,36,42,44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (13:Fin 55)∉({14,22,26,33,36,42,44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (14:Fin 55)∉({22,26,33,36,42,44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (22:Fin 55)∉({26,33,36,42,44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (26:Fin 55)∉({33,36,42,44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (33:Fin 55)∉({36,42,44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (36:Fin 55)∉({42,44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (42:Fin 55)∉({44,49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (44:Fin 55)∉({49,50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (49:Fin 55)∉({50,54}:Finset (Fin 55))),
    Finset.sum_insert (by decide : (50:Fin 55)∉({54}:Finset (Fin 55))),
    Finset.sum_singleton]
    rw [show termVec0 a b 8=(81:ZMod 1009)*a^10*b^4 from rfl,
      show termVec0 a b 13=(73:ZMod 1009)*a^12*b^2 from rfl,
      show termVec0 a b 14=(445:ZMod 1009)*a^14*b^0 from rfl,
      show termVec0 a b 22=(698:ZMod 1009)*a^8*b^6 from rfl,
      show termVec0 a b 26=(529:ZMod 1009)*a^10*b^4 from rfl,
      show termVec0 a b 33=(931:ZMod 1009)*a^6*b^8 from rfl,
      show termVec0 a b 36=(743:ZMod 1009)*a^8*b^6 from rfl,
      show termVec0 a b 42=(21:ZMod 1009)*a^4*b^10 from rfl,
      show termVec0 a b 44=(503:ZMod 1009)*a^6*b^8 from rfl,
      show termVec0 a b 49=(258:ZMod 1009)*a^2*b^12 from rfl,
      show termVec0 a b 50=(296:ZMod 1009)*a^4*b^10 from rfl,
      show termVec0 a b 54=(0:ZMod 1009)*a^0*b^14 from rfl]
    unfold poly0
    ring

end
end Conjectures.Erdos.P931.IntegerK11L3D4
