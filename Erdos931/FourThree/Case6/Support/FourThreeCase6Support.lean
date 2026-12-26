module
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportCheck
public import Erdos931.FourThree.FourThreeSupportSlope
public import Erdos931.FourThree.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case6Admissible (m d : ℤ) (mp : 0 < m) (hd : 2*d = 3*m) :
    admissible m d 6 3 (Finset.univ : Finset (Fin case6LowList.length)) case6LowCol case6Top := by
  constructor
  · norm_num [weight, case6Top]
    omega
  intro k _
  have h := case6ColumnOK k
  unfold Case6ColumnOK at h
  rcases h.2.2.2 with hlt | ⟨he, ht⟩
  · left
    exact columnStrictAtRatio (case6LowCol k) case6Top (a:=3) (b:=2)
      (m:=m) (d:=d) (by norm_num) mp hd hlt
  · right
    refine ⟨?_, hd, ht⟩
    exact columnEqAtRatio (case6LowCol k) case6Top (a:=3) (b:=2)
      (m:=m) (d:=d) (by norm_num) hd he

#print axioms case6Admissible
end Conjectures.Erdos.P931.FourThree
