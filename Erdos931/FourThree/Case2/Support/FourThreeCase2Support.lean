module
public import Erdos931.FourThree.Case2.Support.FourThreeCase2SupportCheck
public import Erdos931.FourThree.FourThreeSupportSlope
public import Erdos931.FourThree.FourThreeZeta

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Admissible (m d : ℤ) (mp : 0 < m) (hd : 5*d = 6*m) :
    admissible m d 3 4 (Finset.univ : Finset (Fin case2LowList.length)) case2LowCol case2Top := by
  constructor
  · norm_num [weight, case2Top]
    omega
  intro k _
  left
  have h := case2ColumnOK k
  unfold Case2ColumnOK at h
  exact columnStrictAtRatio (case2LowCol k) case2Top (a:=6) (b:=5)
    (m:=m) (d:=d) (by norm_num) mp hd h.2.2.2

#print axioms case2Admissible
end Conjectures.Erdos.P931.FourThree
